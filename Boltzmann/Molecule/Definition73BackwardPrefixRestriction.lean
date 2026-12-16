module

public import Boltzmann.Molecule.Definition73LiveLineRestriction
public import Boltzmann.Molecule.Definition73BackwardPrefixJoint

/-!
# Exact restriction of independently constructed backward prefix laws

Locked source: Definition 7.3, equations (7.3)--(7.4), and Remark 7.7,
printed pages 64--67. Every retained atom uses its actual ordered owners
and original kind. The bottom reader is the canonical original bottom/line
equivalence, literal line restriction, and the target inverse equivalence.
Every visited ordered output pair and signed time is retained verbatim.

The main equality compares the two EXISTING independent backward recursions.
It is proved by induction through their genuine local kernels, not supplied
as a source, marginal, or disintegration hypothesis. Spectator lines can be
discarded only along the stated injection containing all visited owners.
No positivity, fullness, probability, nonzero-fiber, or dimension premise is
used. Instantiating the finite alignment at an actual cut is separate work.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.BackwardPrefixRestriction

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixJoint
open LiveLineRestriction
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M N : RawIncidence} {d : ℕ}

/-- Canonical original-bottom restriction through the two actual
bottom/line equivalences, rather than a chosen bottom enumeration. -/
def bottomRestrict (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Definition73BottomEndPhaseConfiguration d N :=
  (definition73BottomEndToLinePhaseMeasurableEquiv targetPath.lineEnds d).symm
    (lineRestrict e
      (definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d bottom))

theorem measurable_bottomRestrict (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed) :
    Measurable (bottomRestrict (d := d) e sourcePath targetPath) :=
  (definition73BottomEndToLinePhaseMeasurableEquiv targetPath.lineEnds d).symm.measurable.comp
    ((measurable_lineRestrict e).comp
      (definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d).measurable)

/-- Restrict only the bottom block. The complete output/time tuple at
every one of the same prefix indices is retained literally. -/
def historyRestrict (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (count : ℕ) (history : Definition73GrowingHistoryPrefix d M count) :
    Definition73GrowingHistoryPrefix d N count :=
  (bottomRestrict e sourcePath targetPath history.1, history.2)

theorem measurable_historyRestrict (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (count : ℕ) :
    Measurable (historyRestrict (d := d) e sourcePath targetPath count) :=
  ((measurable_bottomRestrict e sourcePath targetPath).comp measurable_fst).prodMk
    measurable_snd

theorem historyRestrict_entry (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (count : ℕ) (history : Definition73GrowingHistoryPrefix d M count)
    (index : Fin count) :
    (historyRestrict e sourcePath targetPath count history).2 index = history.2 index := rfl

theorem historyRestrict_append (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (count : ℕ) (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) :
    historyRestrict e sourcePath targetPath (count + 1)
        (definition73GrowingHistoryAppend count (history, output)) =
      definition73GrowingHistoryAppend count
        (historyRestrict e sourcePath targetPath count history, output) := rfl

/-- At zero the canonical bottom restriction commutes exactly with the
independently constructed deterministic reverse seed. -/
theorem historyRestrict_backwardZeroHistory (e : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (top : Definition73LinePhaseConfiguration d M) :
    historyRestrict e sourcePath targetPath 0 (backwardZeroHistory sourcePath top) =
      backwardZeroHistory targetPath (lineRestrict e top) := by
  unfold historyRestrict bottomRestrict backwardZeroHistory zeroHistorySeed
  rw [(definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d).apply_symm_apply]

/-- Actual ordered output readers agree at the same retained line pair.
No equality of their contact measures is used for this pointwise fact. -/
theorem actualTopOutputPair_lineRestrict (e : N.Line ↪ M.Line)
    (sourceSchedule : M.Definition73AtomLinearization)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (sourceIndex : Fin M.atomCount)
    (targetSchedule : N.Definition73AtomLinearization)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (targetIndex : Fin N.atomCount)
    (owners :
      (e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).1,
        e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).2) =
      actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex)
    (top : Definition73LinePhaseConfiguration d M) :
    actualTopOutputPair targetSchedule targetPresentations targetIndex (lineRestrict e top) =
      actualTopOutputPair sourceSchedule sourcePresentations sourceIndex top := by
  have firstEq : e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).1 =
      (actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex).1 :=
    congrArg Prod.fst owners
  have secondEq : e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).2 =
      (actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex).2 :=
    congrArg Prod.snd owners
  change
    (top (e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).1),
      top (e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).2)) =
    (top (actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex).1,
      top (actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex).2)
  rw [firstEq, secondEq]

/-- Exact restriction of the ORIGINAL independent backward prefix law.
The premises are only the literal ordered-owner and kind correspondences
at the same visited schedule positions, never a kernel or marginal identity. -/
theorem backwardPrefixKernel_map_restrict (e : N.Line ↪ M.Line)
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
    (backwardPrefixKernel sourceSchedule sourcePath sourcePresentations epsilon
        count sourceBound top).map (historyRestrict e sourcePath targetPath count) =
      backwardPrefixKernel targetSchedule targetPath targetPresentations epsilon
        count targetBound (lineRestrict e top) := by
  revert top
  revert sourceBound targetBound
  induction count with
  | zero =>
    intro sourceBound targetBound owners kinds top
    rw [backwardPrefixKernel_zero, backwardPrefixKernel_zero,
      backwardPrefixZero, backwardPrefixZero, Kernel.deterministic_apply,
      Kernel.deterministic_apply,
      Measure.map_dirac' (measurable_historyRestrict e sourcePath targetPath 0),
      historyRestrict_backwardZeroHistory]
  | succ count ih =>
    intro sourceBound targetBound owners kinds top
    let sourceIndex : Fin M.atomCount :=
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) sourceBound⟩
    let targetIndex : Fin N.atomCount :=
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) targetBound⟩
    let sourcePrevious := backwardPrefixKernel (d := d)
      sourceSchedule sourcePath sourcePresentations epsilon count
        (Nat.le_trans (Nat.le_succ count) sourceBound)
    let targetPrevious := backwardPrefixKernel (d := d)
      targetSchedule targetPath targetPresentations epsilon count
        (Nat.le_trans (Nat.le_succ count) targetBound)
    letI : IsSFiniteKernel sourcePrevious :=
      isSFiniteKernel_backwardPrefixKernel sourceSchedule sourcePath sourcePresentations
        epsilon count _
    letI : IsSFiniteKernel targetPrevious :=
      isSFiniteKernel_backwardPrefixKernel targetSchedule targetPath targetPresentations
        epsilon count _
    have previousMap (past : Definition73LinePhaseConfiguration d M) :
        (sourcePrevious past).map (historyRestrict e sourcePath targetPath count) =
          targetPrevious (lineRestrict e past) :=
      ih (Nat.le_trans (Nat.le_succ count) sourceBound)
        (Nat.le_trans (Nat.le_succ count) targetBound)
        (fun index => owners index.castSucc) (fun index => kinds index.castSucc) past
    have currentOwners :
        (e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).1,
          e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).2) =
        actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex :=
      owners (Fin.last count)
    have currentKind : M.atomKind (sourceSchedule.atomAt sourceIndex) =
        N.atomKind (targetSchedule.atomAt targetIndex) := kinds (Fin.last count)
    have pairEq := actualTopOutputPair_lineRestrict e
      sourceSchedule sourcePresentations sourceIndex targetSchedule targetPresentations
        targetIndex currentOwners top
    rw [backwardPrefixKernel_succ, backwardPrefixKernel_succ]
    apply Measure.ext_of_lintegral _
    intro Q hQ
    have sourceQ : Measurable (fun point : Definition73LinePhaseConfiguration d M ×
        Definition73GrowingHistoryPrefix d M (count + 1) =>
          Q (historyRestrict e sourcePath targetPath (count + 1) point.2)) :=
      hQ.comp ((measurable_historyRestrict e sourcePath targetPath (count + 1)).comp
        measurable_snd)
    have targetQ : Measurable (fun point : Definition73LinePhaseConfiguration d N ×
        Definition73GrowingHistoryPrefix d N (count + 1) => Q point.2) :=
      hQ.comp measurable_snd
    rw [lintegral_map hQ (measurable_historyRestrict e sourcePath targetPath (count + 1))]
    rw [lintegral_backwardPrefixSuccessor sourceSchedule sourcePath sourcePresentations
      sourceIndex epsilon sourcePrevious top sourceQ,
      lintegral_backwardPrefixSuccessor targetSchedule targetPath targetPresentations
        targetIndex epsilon targetPrevious (lineRestrict e top) targetQ]
    let Phi : (ℝ × Definition73LinePhaseConfiguration d N) ×
        Definition73GrowingHistoryPrefix d N count → ℝ≥0∞ := fun point =>
      Q (definition73GrowingHistoryAppend count
        (point.2, (actualTopOutputPair targetSchedule targetPresentations targetIndex
          (lineRestrict e top), point.1.1)))
    have hPhi : Measurable Phi :=
      hQ.comp ((measurable_definition73GrowingHistoryAppend count).comp
        (measurable_snd.prodMk (measurable_const.prodMk
          (measurable_fst.comp measurable_fst))))
    let historyKernel : Kernel (ℝ × Definition73LinePhaseConfiguration d N)
        (Definition73GrowingHistoryPrefix d N count) :=
      targetPrevious.comap Prod.snd measurable_snd
    let H : (ℝ × Definition73LinePhaseConfiguration d N) → ℝ≥0∞ := fun step =>
      ∫⁻ past, Phi (step, past) ∂historyKernel step
    have hH : Measurable H := hPhi.lintegral_kernel_prod_right' (κ := historyKernel)
    calc
      _ = ∫⁻ step, H (stepRestrict e step)
          ∂actualReverseLiveKernel sourceSchedule sourcePath sourcePresentations
            sourceIndex epsilon top := by
        apply lintegral_congr
        intro step
        have htest : Measurable (fun past : Definition73GrowingHistoryPrefix d N count =>
            Q (definition73GrowingHistoryAppend count
              (past, (actualTopOutputPair targetSchedule targetPresentations targetIndex
                (lineRestrict e top), step.1)))) :=
          hQ.comp ((measurable_definition73GrowingHistoryAppend count).comp
            (measurable_id.prodMk measurable_const))
        simp only [← pairEq]
        change (∫⁻ past, (fun past : Definition73GrowingHistoryPrefix d N count =>
            Q (definition73GrowingHistoryAppend count
              (past, (actualTopOutputPair targetSchedule targetPresentations targetIndex
                (lineRestrict e top), step.1))))
            (historyRestrict e sourcePath targetPath count past) ∂sourcePrevious step.2) = _
        rw [← lintegral_map htest (measurable_historyRestrict e sourcePath targetPath count),
          previousMap]
        rfl
      _ = ∫⁻ step, H step
          ∂actualReverseLiveKernel targetSchedule targetPath targetPresentations
            targetIndex epsilon (lineRestrict e top) := by
        rw [← lintegral_map hH (measurable_stepRestrict e),
          actualReverseLiveKernel_map_restrict e sourceSchedule sourcePath sourcePresentations
            sourceIndex targetSchedule targetPath targetPresentations targetIndex
              currentOwners currentKind epsilon top]
      _ = _ := rfl

end

end Boltzmann.Molecule.BackwardPrefixRestriction
