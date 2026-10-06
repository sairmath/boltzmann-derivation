module

public import Boltzmann.Molecule.Definition73SelectedClockPiTransport
public import Boltzmann.Molecule.Definition73HistoricalClockProduct

/-!
# Full selected-clock observable at an actual appended history

At an unselected next original index, only the old selected clock product
is reindexed by literal castSucc. At a selected next index, the native
product additionally contains precisely ONE original clock law, evaluated
at the TRUE incoming pair before append. The exact complete-history test
is restored under those products; an arbitrary appended pair/time is allowed.

Every factor retains its actual zero mass. No factor is discarded as a
normalized marginal. All finite/sigma-finite hypotheses below are derived
from the existing original clock law. These pointwise observable formulas
do not assume or claim the later original/reduced prefix source equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ClockBlockAppendObservable

open Classical MeasureTheory ProbabilityTheory
open OverlapClockKernel SelectedClockRestoration SelectedClockPrefix
open SelectedClockPiTransport HistoricalClockProduct
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d count : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

private theorem appendedOldFactor (selection : Finset (Fin count)) (epsilon : ℝ)
    (bound : count + 1 ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) (position : selectedSucc selection) :
    overlapClockKernel d (epsilon,
        pastIncoming schedule hpath presentations bound position.val
          (definition73GrowingHistoryAppend count (history, output))) =
      overlapClockKernel d (epsilon,
        pastIncoming schedule hpath presentations
          (Nat.le_trans (Nat.le_succ count) bound)
          ((selectedSuccEquiv selection).symm position).val history) := by
  have hposition := congrArg Subtype.val ((selectedSuccEquiv selection).apply_symm_apply position)
  change ((selectedSuccEquiv selection).symm position).val.castSucc = position.val at hposition
  rw [← hposition, pastIncoming_append_castSucc]

/-- Unselected append preserves its entire given output, integrating only
the actual old selected clock block under the SAME complete-history test. -/
theorem clockBlockObservable_append_of_not_mem
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (bound : count + 1 ≤ M.atomCount)
    (nextNotSelected : (⟨count, by omega⟩ : Fin M.atomCount) ∉ selected)
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d)
    {Q : Definition73GrowingHistoryPrefix d M (count + 1) → ℝ≥0∞} (hQ : Measurable Q) :
    clockBlockObservable schedule hpath presentations selected epsilon (count + 1) bound Q
        (definition73GrowingHistoryAppend count (history, output)) =
      ∫⁻ clocks,
        Q (definition73GrowingHistoryAppend count
          (restoreClocks (selectedBefore selected count
            (Nat.le_trans (Nat.le_succ count) bound)) clocks history, output))
        ∂clockBlockKernel schedule hpath presentations selected epsilon count
          (Nat.le_trans (Nat.le_succ count) bound) history := by
  let selection := selectedBefore selected count (Nat.le_trans (Nat.le_succ count) bound)
  let mu : selection → Measure ℝ := fun position =>
    overlapClockKernel d (epsilon, pastIncoming schedule hpath presentations
      (Nat.le_trans (Nat.le_succ count) bound) position.val history)
  let appended := definition73GrowingHistoryAppend count (history, output)
  letI : ∀ position : selection, IsFiniteMeasure (mu position) := fun position =>
    isFiniteMeasure_overlapClockKernel epsilon (pastIncoming schedule hpath presentations
      (Nat.le_trans (Nat.le_succ count) bound) position.val history)
  have selectionEq : selectedBefore selected (count + 1) bound = selectedSucc selection := by
    rw [selectedBefore_succ, ite_eq_right nextNotSelected]
  have familyEq :
      (fun position : selectedSucc selection => overlapClockKernel d (epsilon,
        pastIncoming schedule hpath presentations bound position.val appended)) =
      (fun position => mu ((selectedSuccEquiv selection).symm position)) := by
    funext position
    exact appendedOldFactor schedule hpath presentations selection epsilon bound history output
      position
  have htest : Measurable (fun clocks : selectedSucc selection → ℝ =>
      Q (restoreClocks (selectedSucc selection) clocks appended)) :=
    hQ.comp ((measurable_restoreClocks_joint (selectedSucc selection)).comp
      (measurable_id.prodMk measurable_const))
  unfold clockBlockObservable
  simp only [clockBlockKernel_apply]
  rw [selectionEq]
  change (∫⁻ clocks, Q (restoreClocks (selectedSucc selection) clocks appended)
    ∂Measure.pi (fun position : selectedSucc selection => overlapClockKernel d (epsilon,
      pastIncoming schedule hpath presentations bound position.val appended))) = _
  rw [familyEq, lintegral_pi_succClocks selection mu htest]
  apply lintegral_congr
  intro clocks
  exact congrArg Q (restoreClocks_append selection clocks history output)

/-- Selected append restores exactly its new signed time from the original
incoming clock law, AFTER the old selected clocks. The arbitrary full Q,
original ordered output pair and every true factor mass are retained. -/
theorem clockBlockObservable_append_of_mem
    (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (bound : count + 1 ≤ M.atomCount)
    (nextSelected : (⟨count, by omega⟩ : Fin M.atomCount) ∈ selected)
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d)
    {Q : Definition73GrowingHistoryPrefix d M (count + 1) → ℝ≥0∞} (hQ : Measurable Q) :
    clockBlockObservable schedule hpath presentations selected epsilon (count + 1) bound Q
        (definition73GrowingHistoryAppend count (history, output)) =
      ∫⁻ clocks, ∫⁻ time,
        Q (definition73GrowingHistoryAppend count
          (restoreClocks (selectedBefore selected count
            (Nat.le_trans (Nat.le_succ count) bound)) clocks history, (output.1, time)))
        ∂overlapClockKernel d (epsilon,
          schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
            (⟨count, by omega⟩ : Fin M.atomCount)
            (definition73GrowingHistoryPhaseProjection count history))
        ∂clockBlockKernel schedule hpath presentations selected epsilon count
          (Nat.le_trans (Nat.le_succ count) bound) history := by
  let selection := selectedBefore selected count (Nat.le_trans (Nat.le_succ count) bound)
  let mu : selection → Measure ℝ := fun position =>
    overlapClockKernel d (epsilon, pastIncoming schedule hpath presentations
      (Nat.le_trans (Nat.le_succ count) bound) position.val history)
  let lifted : selectedSucc selection → Measure ℝ :=
    fun position => mu ((selectedSuccEquiv selection).symm position)
  let incoming := schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
    (⟨count, by omega⟩ : Fin M.atomCount)
    (definition73GrowingHistoryPhaseProjection count history)
  let nu := overlapClockKernel d (epsilon, incoming)
  let appended := definition73GrowingHistoryAppend count (history, output)
  letI : ∀ position : selection, IsFiniteMeasure (mu position) := fun position =>
    isFiniteMeasure_overlapClockKernel epsilon (pastIncoming schedule hpath presentations
      (Nat.le_trans (Nat.le_succ count) bound) position.val history)
  letI : ∀ position : selectedSucc selection, IsFiniteMeasure (lifted position) :=
    fun position => inferInstanceAs (IsFiniteMeasure (mu ((selectedSuccEquiv selection).symm position)))
  letI : IsFiniteMeasure nu := isFiniteMeasure_overlapClockKernel epsilon incoming
  have selectionEq : selectedBefore selected (count + 1) bound =
      insert (Fin.last count) (selectedSucc selection) := by
    rw [selectedBefore_succ, ite_eq_left nextSelected]
  have familyEq :
      (fun position : ↥(insert (Fin.last count) (selectedSucc selection)) =>
        overlapClockKernel d (epsilon,
          pastIncoming schedule hpath presentations bound position.val appended)) =
      insertClockMeasures (selectedSucc selection) (Fin.last count) lifted nu := by
    funext position
    unfold insertClockMeasures
    split_ifs with same
    · rw [same]
      exact clockFactor_append_last schedule hpath presentations epsilon bound history output
    · have hposition : position.val ∈ selectedSucc selection :=
        (Finset.mem_insert.mp position.property).resolve_left same
      exact appendedOldFactor schedule hpath presentations selection epsilon bound history output
        ⟨position.val, hposition⟩
  let test : (↥(insert (Fin.last count) (selectedSucc selection)) → ℝ) → ℝ≥0∞ :=
    fun clocks => Q (restoreClocks (insert (Fin.last count) (selectedSucc selection)) clocks appended)
  have htest : Measurable test :=
    hQ.comp ((measurable_restoreClocks_joint
      (insert (Fin.last count) (selectedSucc selection))).comp
      (measurable_id.prodMk measurable_const))
  have hjoint : Measurable (fun point : (selectedSucc selection → ℝ) × ℝ =>
      test (insertClocks (selectedSucc selection) (Fin.last count) point.1 point.2)) :=
    htest.comp (measurable_insertClocks (selectedSucc selection) (Fin.last count))
  have hintegrated : Measurable (fun clocks : selectedSucc selection → ℝ =>
      ∫⁻ time, test (insertClocks (selectedSucc selection) (Fin.last count) clocks time) ∂nu) :=
    hjoint.lintegral_prod_right'
  unfold clockBlockObservable
  simp only [clockBlockKernel_apply]
  rw [selectionEq]
  change (∫⁻ clocks, test clocks ∂Measure.pi (fun position :
    ↥(insert (Fin.last count) (selectedSucc selection)) =>
      overlapClockKernel d (epsilon,
        pastIncoming schedule hpath presentations bound position.val appended))) = _
  rw [familyEq, lintegral_pi_insertClocks (selectedSucc selection) (Fin.last count)
    (not_mem_selectedSucc_last selection) lifted nu htest]
  change (∫⁻ clocks, (∫⁻ time,
    test (insertClocks (selectedSucc selection) (Fin.last count) clocks time) ∂nu)
    ∂Measure.pi (fun position => mu ((selectedSuccEquiv selection).symm position))) = _
  rw [lintegral_pi_succClocks selection mu hintegrated]
  apply lintegral_congr
  intro clocks
  apply lintegral_congr
  intro time
  exact congrArg Q (restoreClocks_append_insert_last selection clocks time history output)

end

end Boltzmann.Molecule.ClockBlockAppendObservable
