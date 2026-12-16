module

public import Boltzmann.Molecule.Definition73BackwardPrefixRestriction
public import Boltzmann.Molecule.Definition73BackwardPrefixReadback

/-!
# Reconstruct every original spectator in a restricted backward history

Restriction retains every event's ordered output pair and signed clock, but
omits bottom coordinates outside the retained line injection. Restore those
coordinates from the SAME supplied original top. All visited owners lie in
the injection by the explicit finite owner correspondence. Consequently the
actual growing live reader equals the bottom phase at every omitted line.
The existing EVERY-input backward live readback proves the required original
spectator equality almost everywhere under each actual source fiber.

The resulting inverse on the source fiber, together with the independently
proved restriction identity, proves the full original measure equals the
independent target measure mapped by the explicit extension. No inverse,
support, marginal or measure equality is assumed. No positivity, fullness,
probability normalization or nonzero-mass premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.BackwardSpectatorReconstruction

open Classical MeasureTheory ProbabilityTheory
open LiveLineRestriction BackwardPrefixRestriction
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixJoint BackwardPrefixReadback
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M N : RawIncidence} {d : ℕ}

/-- Retained lines use their unique original preimage; an omitted line
reads the supplied original top, not a default phase. -/
def lineExtend (e : N.Line ↪ M.Line)
    (top : Definition73LinePhaseConfiguration d M)
    (small : Definition73LinePhaseConfiguration d N) :
    Definition73LinePhaseConfiguration d M := fun line =>
  if present : line ∈ Set.range e then small present.choose else top line

theorem lineExtend_retained (e : N.Line ↪ M.Line)
    (top : Definition73LinePhaseConfiguration d M)
    (small : Definition73LinePhaseConfiguration d N) (line : N.Line) :
    lineExtend e top small (e line) = small line := by
  have present : e line ∈ Set.range e := ⟨line, rfl⟩
  rw [lineExtend, dite_eq_left present]
  exact congrArg small (e.injective present.choose_spec)

theorem lineExtend_omitted (e : N.Line ↪ M.Line)
    (top : Definition73LinePhaseConfiguration d M)
    (small : Definition73LinePhaseConfiguration d N) (line : M.Line)
    (omitted : line ∉ Set.range e) :
    lineExtend e top small line = top line := by
  rw [lineExtend, dite_eq_right omitted]

theorem measurable_lineExtend (e : N.Line ↪ M.Line) :
    Measurable (fun pair : Definition73LinePhaseConfiguration d M ×
      Definition73LinePhaseConfiguration d N => lineExtend e pair.1 pair.2) := by
  apply Measurable.of_eval
  intro line
  by_cases present : line ∈ Set.range e
  · simp only [lineExtend, dite_eq_left present]
    exact (measurable_pi_apply present.choose).comp measurable_snd
  · simp only [lineExtend, dite_eq_right present]
    exact (measurable_pi_apply line).comp measurable_fst

theorem lineRestrict_lineExtend (e : N.Line ↪ M.Line)
    (top : Definition73LinePhaseConfiguration d M)
    (small : Definition73LinePhaseConfiguration d N) :
    lineRestrict e (lineExtend e top small) = small := by
  funext line
  exact lineExtend_retained e top small line

theorem lineExtend_lineRestrict (e : N.Line ↪ M.Line)
    (top live : Definition73LinePhaseConfiguration d M)
    (spectators : ∀ line : M.Line, line ∉ Set.range e → live line = top line) :
    lineExtend e top (lineRestrict e live) = live := by
  funext line
  by_cases present : line ∈ Set.range e
  · obtain ⟨small, rfl⟩ := present
    exact lineExtend_retained e top (lineRestrict e live) small
  · rw [lineExtend_omitted e top (lineRestrict e live) line present]
    exact (spectators line present).symm

/-- Restore bottom phases through the two EXISTING literal bottom/line
equivalences. This does not substitute current top for any retained bottom. -/
def bottomExtend (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (top : Definition73LinePhaseConfiguration d M)
    (bottom : Definition73BottomEndPhaseConfiguration d N) :
    Definition73BottomEndPhaseConfiguration d M :=
  (definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d).symm
    (lineExtend e top
      (definition73BottomEndToLinePhaseMeasurableEquiv targetPath.lineEnds d bottom))

theorem measurable_bottomExtend (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed) :
    Measurable (fun pair : Definition73LinePhaseConfiguration d M ×
      Definition73BottomEndPhaseConfiguration d N =>
        bottomExtend e sourcePath targetPath pair.1 pair.2) :=
  (definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d).symm.measurable.comp
    ((measurable_lineExtend e).comp
      (measurable_fst.prodMk
        ((definition73BottomEndToLinePhaseMeasurableEquiv targetPath.lineEnds d).measurable.comp
          measurable_snd)))

/-- Keep the entire target event tuple, at each original prefix index,
and restore only the omitted original bottom spectators. -/
def historyExtend (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (count : ℕ) (top : Definition73LinePhaseConfiguration d M)
    (history : Definition73GrowingHistoryPrefix d N count) :
    Definition73GrowingHistoryPrefix d M count :=
  (bottomExtend e sourcePath targetPath top history.1, history.2)

theorem measurable_historyExtend_joint (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed) (count : ℕ) :
    Measurable (fun pair : Definition73LinePhaseConfiguration d M ×
      Definition73GrowingHistoryPrefix d N count =>
        historyExtend e sourcePath targetPath count pair.1 pair.2) :=
  ((measurable_bottomExtend e sourcePath targetPath).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)

theorem measurable_historyExtend (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (count : ℕ) (top : Definition73LinePhaseConfiguration d M) :
    Measurable (historyExtend e sourcePath targetPath count top) :=
  (measurable_historyExtend_joint e sourcePath targetPath count).comp measurable_prodMk_left

theorem historyExtend_entry (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (count : ℕ) (top : Definition73LinePhaseConfiguration d M)
    (history : Definition73GrowingHistoryPrefix d N count) (index : Fin count) :
    (historyExtend e sourcePath targetPath count top history).2 index = history.2 index := rfl

theorem historyExtend_historyRestrict (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (count : ℕ) (top : Definition73LinePhaseConfiguration d M)
    (history : Definition73GrowingHistoryPrefix d M count)
    (spectators : ∀ line : M.Line, line ∉ Set.range e →
      definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d history.1 line =
        top line) :
    historyExtend e sourcePath targetPath count top
      (historyRestrict e sourcePath targetPath count history) = history := by
  apply Prod.ext
  · change (definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d).symm
      (lineExtend e top
        (definition73BottomEndToLinePhaseMeasurableEquiv targetPath.lineEnds d
          ((definition73BottomEndToLinePhaseMeasurableEquiv targetPath.lineEnds d).symm
            (lineRestrict e
              (definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d history.1))))) =
        history.1
    rw [(definition73BottomEndToLinePhaseMeasurableEquiv targetPath.lineEnds d).apply_symm_apply,
      lineExtend_lineRestrict e top _ spectators,
      (definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d).symm_apply_apply]
  · rfl

/-- At a line never written by the visited atoms, the actual live phase is
its original bottom phase, for EVERY growing history, not merely on support. -/
theorem growingLive_eq_bottom_of_unvisited
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (bound : count ≤ M.atomCount) (line : M.Line)
    (unvisited : ∀ index : Fin count,
      line ≠ (actualBottomOwnerPair schedule presentations
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩).1 ∧
      line ≠ (actualBottomOwnerPair schedule presentations
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩).2)
    (history : Definition73GrowingHistoryPrefix d M count) :
    schedule.definition73GrowingLivePhaseReader hpath presentations count bound history line =
      definition73BottomEndToLinePhaseMeasurableEquiv hpath.lineEnds d history.1 line := by
  revert history
  revert bound
  induction count with
  | zero =>
      intro bound unvisited history
      exact congrFun (actualZeroLive_eq_reindex schedule hpath presentations bound history) line
  | succ count ih =>
      intro bound unvisited history
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      have first : line ≠ (actualBottomOwnerPair schedule presentations index).1 :=
        (unvisited (Fin.last count)).1
      have second : line ≠ (actualBottomOwnerPair schedule presentations index).2 :=
        (unvisited (Fin.last count)).2
      change Function.update
          (Function.update
            (schedule.definition73GrowingLivePhaseReader hpath presentations count
              (Nat.le_trans (Nat.le_succ count) bound) (history.1, Fin.init history.2))
            (actualBottomOwnerPair schedule presentations index).1
            (history.2 (Fin.last count)).1.1)
          (actualBottomOwnerPair schedule presentations index).2
          (history.2 (Fin.last count)).1.2 line = _
      rw [Function.update_of_ne second, Function.update_of_ne first]
      exact ih (Nat.le_trans (Nat.le_succ count) bound)
        (fun earlier => unvisited earlier.castSucc) (history.1, Fin.init history.2)

/-- All actual source spectators recover the supplied source top on EACH
backward fiber, derived from owner inclusion and actual live readback. -/
theorem backwardPrefixKernel_ae_extend_restrict (e : N.Line ↪ M.Line)
    (sourceSchedule : M.Definition73AtomLinearization) (sourcePath : M.LinePathWellFormed)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (targetSchedule : N.Definition73AtomLinearization) (targetPath : N.LinePathWellFormed)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (count : ℕ) (sourceBound : count ≤ M.atomCount)
    (targetBound : count ≤ N.atomCount)
    (owners : ∀ index : Fin count,
      (e (actualBottomOwnerPair targetSchedule targetPresentations
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt targetBound⟩).1,
        e (actualBottomOwnerPair targetSchedule targetPresentations
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt targetBound⟩).2) =
      actualBottomOwnerPair sourceSchedule sourcePresentations
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt sourceBound⟩)
    (top : Definition73LinePhaseConfiguration d M) :
    ∀ᵐ history ∂backwardPrefixKernel sourceSchedule sourcePath sourcePresentations epsilon
        count sourceBound top,
      historyExtend e sourcePath targetPath count top
        (historyRestrict e sourcePath targetPath count history) = history := by
  filter_upwards [backwardPrefixKernel_ae_live_readback sourceSchedule sourcePath
    sourcePresentations epsilon count sourceBound top] with history live
  apply historyExtend_historyRestrict e sourcePath targetPath count top history
  intro line omitted
  have unvisited : ∀ index : Fin count,
      line ≠ (actualBottomOwnerPair sourceSchedule sourcePresentations
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt sourceBound⟩).1 ∧
      line ≠ (actualBottomOwnerPair sourceSchedule sourcePresentations
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt sourceBound⟩).2 := by
    intro index
    constructor
    · intro same
      apply omitted
      exact ⟨(actualBottomOwnerPair targetSchedule targetPresentations
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt targetBound⟩).1,
        (congrArg Prod.fst (owners index)).trans same.symm⟩
    · intro same
      apply omitted
      exact ⟨(actualBottomOwnerPair targetSchedule targetPresentations
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt targetBound⟩).2,
        (congrArg Prod.snd (owners index)).trans same.symm⟩
  exact (growingLive_eq_bottom_of_unvisited sourceSchedule sourcePath sourcePresentations
    count sourceBound line unvisited history).symm.trans (congrFun live line)

/-- FULL reconstruction of the original independent backward history law.
The target law is the existing independently constructed backward prefix;
extension restores omitted bottoms and keeps every event pair/time exactly. -/
theorem backwardPrefixKernel_eq_map_extend (e : N.Line ↪ M.Line)
    (sourceSchedule : M.Definition73AtomLinearization) (sourcePath : M.LinePathWellFormed)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (targetSchedule : N.Definition73AtomLinearization) (targetPath : N.LinePathWellFormed)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (count : ℕ) (sourceBound : count ≤ M.atomCount)
    (targetBound : count ≤ N.atomCount)
    (owners : ∀ index : Fin count,
      (e (actualBottomOwnerPair targetSchedule targetPresentations
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt targetBound⟩).1,
        e (actualBottomOwnerPair targetSchedule targetPresentations
          ⟨index.val, Nat.lt_of_lt_of_le index.isLt targetBound⟩).2) =
      actualBottomOwnerPair sourceSchedule sourcePresentations
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt sourceBound⟩)
    (kinds : ∀ index : Fin count,
      M.atomKind (sourceSchedule.atomAt
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt sourceBound⟩) =
      N.atomKind (targetSchedule.atomAt
        ⟨index.val, Nat.lt_of_lt_of_le index.isLt targetBound⟩))
    (top : Definition73LinePhaseConfiguration d M) :
    backwardPrefixKernel sourceSchedule sourcePath sourcePresentations epsilon
        count sourceBound top =
      (backwardPrefixKernel targetSchedule targetPath targetPresentations epsilon
        count targetBound (lineRestrict e top)).map
          (historyExtend e sourcePath targetPath count top) := by
  have inverse := backwardPrefixKernel_ae_extend_restrict e sourceSchedule sourcePath
    sourcePresentations targetSchedule targetPath targetPresentations epsilon count
    sourceBound targetBound owners top
  calc
    _ = (backwardPrefixKernel sourceSchedule sourcePath sourcePresentations epsilon
        count sourceBound top).map
          (historyExtend e sourcePath targetPath count top ∘
            historyRestrict e sourcePath targetPath count) := by
      exact ((Measure.map_congr inverse).trans Measure.map_id).symm
    _ = ((backwardPrefixKernel sourceSchedule sourcePath sourcePresentations epsilon
        count sourceBound top).map (historyRestrict e sourcePath targetPath count)).map
          (historyExtend e sourcePath targetPath count top) :=
      (Measure.map_map (measurable_historyExtend e sourcePath targetPath count top)
        (measurable_historyRestrict e sourcePath targetPath count)).symm
    _ = _ := by
      rw [backwardPrefixKernel_map_restrict e sourceSchedule sourcePath sourcePresentations
        targetSchedule targetPath targetPresentations epsilon count sourceBound targetBound
        owners kinds top]

end
end Boltzmann.Molecule.BackwardSpectatorReconstruction
