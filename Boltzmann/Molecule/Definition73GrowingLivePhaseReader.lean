module

public import Boltzmann.Molecule.Definition73ScheduledFrontierInput
public import Boltzmann.Molecule.Definition73GrowingHistoryStepKernel

/-!
# Actual live virtual phases of growing atom-output histories

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5 and
7.3, with Remark 7.4(1), printed pages 26--27 and 64--65. The
growing carrier retains every actual bottom phase and every visited
ordered output pair WITH its time. This separate reader keeps one
zero-time virtual phase per ORIGINAL particle line, including empty lines.

The literal recursion starts with original bottom phases and replaces
the two actual branch-owner coordinates when a full output is appended.
Its equality to the actual inverse-history phase at the original frontier
edge is proved for every full history. The genuine next-bottom-edge
result then identifies the existing causal incoming pair with these two
live coordinates. An arbitrary growing prefix has an extension only in
the proof; no future default is used by the live reader or its recursion.

No real-time free transport, contact, regularity, event-time order,
injectivity, aligned phase copy or input-distribution hypothesis is used.
This is an exact measurable reader, not a live marginal nonsingularity,
normalization, physical-indicator or Delta-product assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Read the current zero-time phase on every original line from precisely
the stored prefix, retaining the full phase/time data in its domain. -/
def definition73GrowingLivePhaseReader
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    (count : ℕ) → count ≤ M.atomCount →
      Definition73GrowingHistoryPrefix d M count → Definition73LinePhaseConfiguration d M
  | 0, _, earlierData => fun line ↦ earlierData.1 (hpath.lineEnds.bottomEndOf line)
  | count + 1, hcount, earlierData =>
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le hcount⟩
      let presentation := presentations (schedule.atomAt index)
      let output := earlierData.2 (Fin.last count)
      Function.update
        (Function.update
          (definition73GrowingLivePhaseReader schedule hpath presentations count
            (Nat.le_trans (Nat.le_succ count) hcount) (earlierData.1, Fin.init earlierData.2))
          (M.lineOfEdge (M.portEdge presentation.bottomFirst)) output.1.1)
        (M.lineOfEdge (M.portEdge presentation.bottomSecond)) output.1.2

/-- The live reader is measurable on the actual growing history carrier. -/
theorem measurable_definition73GrowingLivePhaseReader
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (hcount : count ≤ M.atomCount) :
    Measurable (schedule.definition73GrowingLivePhaseReader (d := d)
      hpath presentations count hcount) := by
  revert hcount
  induction count with
  | zero =>
      intro hcount
      change Measurable (fun earlierData : Definition73GrowingHistoryPrefix d M 0 ↦
        fun line ↦ earlierData.1 (hpath.lineEnds.bottomEndOf line))
      fun_prop
  | succ count ih =>
      intro hcount
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le hcount⟩
      let presentation := presentations (schedule.atomAt index)
      have previousMeasurable : Measurable
          (fun earlierData : Definition73GrowingHistoryPrefix d M (count + 1) ↦
            schedule.definition73GrowingLivePhaseReader hpath presentations count
              (Nat.le_trans (Nat.le_succ count) hcount)
              (earlierData.1, Fin.init earlierData.2)) :=
        (ih _).comp (by unfold Fin.init; fun_prop)
      change Measurable (fun earlierData : Definition73GrowingHistoryPrefix d M (count + 1) ↦
        Function.update
          (Function.update
            (schedule.definition73GrowingLivePhaseReader hpath presentations count
              (Nat.le_trans (Nat.le_succ count) hcount)
              (earlierData.1, Fin.init earlierData.2))
            (M.lineOfEdge (M.portEdge presentation.bottomFirst))
            (earlierData.2 (Fin.last count)).1.1)
          (M.lineOfEdge (M.portEdge presentation.bottomSecond))
          (earlierData.2 (Fin.last count)).1.2)
      apply Measurable.of_eval
      intro line
      by_cases second : line = M.lineOfEdge (M.portEdge presentation.bottomSecond)
      · subst line
        simp only [Function.update_self]
        fun_prop
      · simp only [Function.update_of_ne second]
        by_cases first : line = M.lineOfEdge (M.portEdge presentation.bottomFirst)
        · subst line
          simp only [Function.update_self]
          fun_prop
        · simp only [Function.update_of_ne first]
          exact (measurable_pi_apply line).comp previousMeasurable

/-- Initially all original bottom ends, including empty
lines, are read through their actual line-to-bottom bijection. -/
theorem definition73GrowingLivePhaseReader_zero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hzero : 0 ≤ M.atomCount) (earlierData : Definition73GrowingHistoryPrefix d M 0) :
    schedule.definition73GrowingLivePhaseReader hpath presentations 0 hzero earlierData =
      fun line ↦ earlierData.1 (hpath.lineEnds.bottomEndOf line) := rfl

/-- Appending an arbitrary full local output replaces precisely the two
actual ordered owner phases; its stored time is not used by this marginal reader. -/
theorem definition73GrowingLivePhaseReader_append
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (earlierData : Definition73GrowingHistoryPrefix d M index.val)
    (output : Definition73LocalPhaseTimeOutput d) :
    let presentation := presentations (schedule.atomAt index)
    schedule.definition73GrowingLivePhaseReader hpath presentations (index.val + 1)
        (Nat.succ_le_of_lt index.isLt)
        (definition73GrowingHistoryAppend index.val (earlierData, output)) =
      Function.update
        (Function.update
          (schedule.definition73GrowingLivePhaseReader hpath presentations index.val
            (Nat.le_of_lt index.isLt) earlierData)
          (M.lineOfEdge (M.portEdge presentation.bottomFirst)) output.1.1)
        (M.lineOfEdge (M.portEdge presentation.bottomSecond)) output.1.2 := by
  simp only [definition73GrowingLivePhaseReader, definition73GrowingHistoryAppend,
    Fin.init_snoc, Fin.snoc_last]

/-- The recursive live reader is the ACTUAL inverse-history phase at the
proved original-line frontier edge, for every supplied complete history. -/
theorem definition73GrowingLivePhaseReader_prefixProjection
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (count : ℕ) (hcount : count ≤ M.atomCount)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    schedule.definition73GrowingLivePhaseReader hpath presentations count hcount
        (schedule.definition73GrowingHistoryPrefixProjection hcount history) =
      fun line ↦ ((definition73AtomOutputHistoryMeasurableEquiv
        hpath presentations).symm history).1
          (schedule.definition73ScheduledFrontierEdges hpath presentations count hcount line) := by
  have coordinates := definition73AtomOutputHistoryMeasurableEquiv_symm_coordinates
    hpath presentations history
  revert hcount
  induction count with
  | zero =>
      intro hcount
      funext line
      exact (congrArg (fun pair ↦ pair.1 (hpath.lineEnds.bottomEndOf line)) coordinates).symm
  | succ count ih =>
      intro hcount
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le hcount⟩
      let presentation := presentations (schedule.atomAt index)
      change Function.update
          (Function.update
            (schedule.definition73GrowingLivePhaseReader hpath presentations count
              (Nat.le_trans (Nat.le_succ count) hcount)
              (schedule.definition73GrowingHistoryPrefixProjection
                (Nat.le_trans (Nat.le_succ count) hcount) history))
            (M.lineOfEdge (M.portEdge presentation.bottomFirst))
            (history.2 (schedule.atomAt index)).1.1)
          (M.lineOfEdge (M.portEdge presentation.bottomSecond))
          (history.2 (schedule.atomAt index)).1.2 = _
      rw [ih, definition73ScheduledFrontierEdges_succ]
      change _ = fun line ↦
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1
          (Function.update
            (Function.update
              (schedule.definition73ScheduledFrontierEdges hpath presentations count
                (Nat.le_trans (Nat.le_succ count) hcount))
              (M.lineOfEdge (M.portEdge presentation.bottomFirst))
              (M.portEdge presentation.topFirst))
            (M.lineOfEdge (M.portEdge presentation.bottomSecond))
            (M.portEdge presentation.topSecond) line)
      funext line
      by_cases second : line = M.lineOfEdge (M.portEdge presentation.bottomSecond)
      · subst line
        simp only [Function.update_self]
        exact (congrArg (fun pair ↦ (pair.2 (schedule.atomAt index)).1.2) coordinates).symm
      · simp only [Function.update_of_ne second]
        by_cases first : line = M.lineOfEdge (M.portEdge presentation.bottomFirst)
        · subst line
          simp only [Function.update_self]
          exact (congrArg (fun pair ↦ (pair.2 (schedule.atomAt index)).1.1) coordinates).symm
        · simp only [Function.update_of_ne first]

private theorem exists_fullHistory_of_growingPrefix
    (schedule : M.Definition73AtomLinearization) {count : ℕ}
    (hcount : count ≤ M.atomCount) (earlierData : Definition73GrowingHistoryPrefix d M count) :
    ∃ history, schedule.definition73GrowingHistoryPrefixProjection hcount history = earlierData := by
  let outputs : M.Atom → Definition73LocalPhaseTimeOutput d := fun atom ↦
    if before : (schedule.indexOf atom).val < count then
      earlierData.2 ⟨(schedule.indexOf atom).val, before⟩ else 0
  refine ⟨(earlierData.1, outputs), ?_⟩
  apply Prod.ext
  · rfl
  · funext earlier
    simp only [definition73GrowingHistoryPrefixProjection, outputs,
      indexOf_atomAt, dite_eq_left earlier.isLt]

/-- The existing causal incoming reader is exactly the ordered pair of
current live phases at the actual bottom-port owners. No input alignment
or compatible-history hypothesis is supplied. -/
theorem definition73CausalHistoryIncomingPhasePair_eq_growingLive
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (earlierData : Definition73GrowingHistoryPrefix d M index.val) :
    let presentation := presentations (schedule.atomAt index)
    let live := schedule.definition73GrowingLivePhaseReader hpath presentations index.val
      (Nat.le_of_lt index.isLt) earlierData
    schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
        (definition73GrowingHistoryPhaseProjection index.val earlierData) =
      (live (M.lineOfEdge (M.portEdge presentation.bottomFirst)),
        live (M.lineOfEdge (M.portEdge presentation.bottomSecond))) := by
  obtain ⟨history, rfl⟩ := exists_fullHistory_of_growingPrefix schedule
    (Nat.le_of_lt index.isLt) earlierData
  change schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
      (schedule.definition73CausalHistoryPrefixProjection index history) = _
  rw [← schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix
    hpath presentations index history]
  simp only [definition73GrowingLivePhaseReader_prefixProjection]
  apply Prod.ext
  · exact congrArg
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1
      (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
        (presentations (schedule.atomAt index)).bottomFirst
        (presentations (schedule.atomAt index)).bottomFirst_mem).symm
  · exact congrArg
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1
      (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
        (presentations (schedule.atomAt index)).bottomSecond
        (presentations (schedule.atomAt index)).bottomSecond_mem).symm

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
