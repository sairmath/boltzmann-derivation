module

public import Boltzmann.Molecule.Definition73FiniteClockPiKernel
public import Boltzmann.Molecule.Definition73SelectedClockPrefix

/-!
# Original historical incoming pairs parameterize the selected clock block

The output carrier is literally the selectedBefore subtype of the current
growing prefix. Each original selected schedule index occurs once. Its
clock law is the existing radial-time/ONE-flux measure evaluated at the
actual incoming pair read from the SAME complete history. The constructed
kernel's fiber is the native finite Measure.pi; its factors remain dependent
on the history, with all zero masses preserved.

Restoring any selected clocks leaves the full block unchanged because the
actual incoming readers use only phase history. Appending an output leaves
each OLD selected factor unchanged and gives the actual next input at the
new last factor. The old-only product formula does NOT project the complete
successor product: projection would retain the other factor's true mass.

The complete restored-history test and its clock integral are measurable.
No original/reduced source identity, selected-atom kind assertion, physical
acceptance, history independence or Markov normalization is assumed or proved.
All real radii, all dimensions and empty selected carriers are allowed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.HistoricalClockProduct

open Classical MeasureTheory ProbabilityTheory
open OverlapClockKernel SelectedClockRestoration
open FiniteClockPiKernel SelectedClockPrefix
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d count : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-- The actual historical incoming pairs, once per original selected
atom, parameterize independently constructed original clock factors. -/
def clockBlockKernel (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    Kernel (Definition73GrowingHistoryPrefix d M count)
      (selectedBefore selected count bound → ℝ) :=
  finiteOverlapClockKernel d
    (fun history position => (epsilon,
      pastIncoming schedule hpath presentations bound position.val history))
    (fun position => measurable_const.prodMk
      (measurable_pastIncoming schedule hpath presentations bound position.val))

/-- The fiber is literally the finite product at the SAME original history. -/
theorem clockBlockKernel_apply (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count) :
    clockBlockKernel schedule hpath presentations selected epsilon count bound history =
      Measure.pi (fun position : selectedBefore selected count bound =>
        overlapClockKernel d (epsilon,
          pastIncoming schedule hpath presentations bound position.val history)) := rfl

theorem measurable_clockBlockKernel (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    Measurable (fun history : Definition73GrowingHistoryPrefix d M count =>
      clockBlockKernel schedule hpath presentations selected epsilon count bound history) :=
  (clockBlockKernel schedule hpath presentations selected epsilon count bound).measurable

/-- Actual finite factors retain zero fibers; the bound is not a normalization. -/
theorem clockBlockKernel_mass_le_one (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count) :
    clockBlockKernel schedule hpath presentations selected epsilon count bound history Set.univ ≤
      1 :=
  finiteOverlapClockKernel_mass_le_one d _ _ history

theorem isFiniteKernel_clockBlockKernel (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    IsFiniteKernel (clockBlockKernel (d := d)
      schedule hpath presentations selected epsilon count bound) :=
  isFiniteKernel_finiteOverlapClockKernel d _ _

theorem isSFiniteKernel_clockBlockKernel (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    IsSFiniteKernel (clockBlockKernel (d := d)
      schedule hpath presentations selected epsilon count bound) :=
  isSFiniteKernel_finiteOverlapClockKernel d _ _

theorem isFiniteMeasure_clockBlockKernel (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count) :
    IsFiniteMeasure
      (clockBlockKernel schedule hpath presentations selected epsilon count bound history) :=
  ⟨(clockBlockKernel_mass_le_one schedule hpath presentations selected epsilon
    count bound history).trans_lt (by simp)⟩

/-- At count zero this is the genuine empty product, on its literal subtype. -/
theorem clockBlockKernel_zero (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (bound : 0 ≤ M.atomCount) (history : Definition73GrowingHistoryPrefix d M 0) :
    clockBlockKernel schedule hpath presentations selected epsilon 0 bound history =
      Measure.dirac (fun position : selectedBefore selected 0 bound => Fin.elim0 position.val) := by
  letI : IsEmpty (selectedBefore selected 0 bound) := ⟨fun position => Fin.elim0 position.val⟩
  rw [clockBlockKernel_apply]
  exact Measure.pi_of_empty _ _

/-- Changing stored clocks, even outside the block's own selection, does
not change any of its actual incoming parameters or its full finite law. -/
theorem clockBlockKernel_restoreClocks (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (selection : Finset (Fin count)) (clocks : selection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M count) :
    clockBlockKernel schedule hpath presentations selected epsilon count bound
        (restoreClocks selection clocks history) =
      clockBlockKernel schedule hpath presentations selected epsilon count bound history := by
  simp only [clockBlockKernel_apply, pastIncoming_restoreClocks]

/-- The old selected slot in the ACTUAL next selectedBefore carrier. -/
def oldSelectedIndex (selected : Finset (Fin M.atomCount))
    (bound : count + 1 ≤ M.atomCount)
    (position : selectedBefore selected count (Nat.le_trans (Nat.le_succ count) bound)) :
    selectedBefore selected (count + 1) bound :=
  ⟨position.val.castSucc, (mem_selectedBefore_castSucc selected bound position.val).2
    position.property⟩

theorem oldSelectedIndex_val (selected : Finset (Fin M.atomCount))
    (bound : count + 1 ≤ M.atomCount)
    (position : selectedBefore selected count (Nat.le_trans (Nat.le_succ count) bound)) :
    (oldSelectedIndex selected bound position).val = position.val.castSucc := rfl

/-- EVERY old selected factor keeps its exact original law after append.
This is a factor identity, not an unjustified successor-product marginal. -/
theorem clockFactor_append_old (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (bound : count + 1 ≤ M.atomCount)
    (position : selectedBefore selected count (Nat.le_trans (Nat.le_succ count) bound))
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) :
    overlapClockKernel d (epsilon,
        pastIncoming schedule hpath presentations bound
          (oldSelectedIndex selected bound position).val
          (definition73GrowingHistoryAppend count (history, output))) =
      overlapClockKernel d (epsilon,
        pastIncoming schedule hpath presentations
          (Nat.le_trans (Nat.le_succ count) bound) position.val history) := by
  rw [oldSelectedIndex_val, pastIncoming_append_castSucc]

/-- The OLD-ONLY product at the actual appended history is exactly its
previous block. Any newly selected last factor has NOT been discarded
from a larger measure; it is absent from this explicitly old-only product. -/
theorem oldClockProduct_append (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (bound : count + 1 ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) :
    Measure.pi (fun position : selectedBefore selected count
        (Nat.le_trans (Nat.le_succ count) bound) =>
      overlapClockKernel d (epsilon,
        pastIncoming schedule hpath presentations bound
          (oldSelectedIndex selected bound position).val
          (definition73GrowingHistoryAppend count (history, output)))) =
      clockBlockKernel schedule hpath presentations selected epsilon count
        (Nat.le_trans (Nat.le_succ count) bound) history := by
  rw [clockBlockKernel_apply]
  congr 1
  funext position
  exact clockFactor_append_old schedule hpath presentations selected epsilon bound
    position history output

/-- When the last slot is selected, its factor uses precisely the actual
incoming pair before append; the outgoing phase/time data are not substituted. -/
theorem clockFactor_append_last (epsilon : ℝ) (bound : count + 1 ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) :
    overlapClockKernel d (epsilon,
        pastIncoming schedule hpath presentations bound (Fin.last count)
          (definition73GrowingHistoryAppend count (history, output))) =
      overlapClockKernel d (epsilon,
        schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
          (⟨count, by omega⟩ : Fin M.atomCount)
          (definition73GrowingHistoryPhaseProjection count history)) := by
  rw [pastIncoming_append_last]

/-- The SAME complete-history test after clock restoration is jointly
measurable in original history and all literal selected clocks. -/
theorem measurable_restoredTest (selected : Finset (Fin M.atomCount))
    (count : ℕ) (bound : count ≤ M.atomCount)
    {Q : Definition73GrowingHistoryPrefix d M count → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun point : Definition73GrowingHistoryPrefix d M count ×
        (selectedBefore selected count bound → ℝ) =>
      Q (restoreClocks (selectedBefore selected count bound) point.2 point.1)) :=
  hQ.comp ((measurable_restoreClocks_joint (selectedBefore selected count bound)).comp
    measurable_swap)

/-- Integrate the restored complete-history test against the constructed
history-dependent selected clock block, keeping the external history. -/
def clockBlockObservable (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (Q : Definition73GrowingHistoryPrefix d M count → ℝ≥0∞)
    (history : Definition73GrowingHistoryPrefix d M count) : ℝ≥0∞ :=
  ∫⁻ clocks, Q (restoreClocks (selectedBefore selected count bound) clocks history)
    ∂clockBlockKernel schedule hpath presentations selected epsilon count bound history

theorem measurable_clockBlockObservable (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount)
    {Q : Definition73GrowingHistoryPrefix d M count → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (clockBlockObservable schedule hpath presentations selected epsilon count bound Q) := by
  letI := isSFiniteKernel_clockBlockKernel (d := d)
    schedule hpath presentations selected epsilon count bound
  exact (measurable_restoredTest selected count bound hQ).lintegral_kernel_prod_right'
    (κ := clockBlockKernel schedule hpath presentations selected epsilon count bound)

end

end Boltzmann.Molecule.HistoricalClockProduct
