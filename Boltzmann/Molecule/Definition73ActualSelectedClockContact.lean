module

public import Boltzmann.Molecule.Definition73HistoricalClockProduct

/-!
# Exact contact weight of the original selected O clock block

The scalar radial/one-flux normalization in (7.15) is used at each
literal original selected atom, not once per consumed branch. Its finite
product has mass equal to the indicator that every actual historical
incoming pair admits strict incoming contact. Empty selections retain
unit mass; failed contacts retain zero mass. This is regular-contact
existence, not a physical chronology or prescribed-history indicator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedClockContact

open Classical MeasureTheory ProbabilityTheory
open HistoricalClockProduct SelectedClockPrefix OverlapClockKernel
open scoped ENNReal

noncomputable section

private theorem overlapClockKernel_mass {d : ℕ} (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    overlapClockKernel d (epsilon, incoming) Set.univ =
      if ∃ time ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2),
          ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon
      then 1 else 0 := by
  have same : definition73PhaseTimeRegularContactKernel d .O (epsilon, incoming) Set.univ =
      overlapClockKernel d (epsilon, incoming) Set.univ := by
    have attached : Measurable (fun time : ℝ => (incoming, time)) :=
      measurable_const.prodMk measurable_id
    rw [phaseTimeRegularOverlap_eq_map_clock,
      Measure.map_apply attached MeasurableSet.univ]
    rfl
  rw [← same]
  split_ifs with contact
  · obtain ⟨time, strict, radius⟩ := contact
    rw [definition73PhaseTimeRegularContactKernel_eq_dirac .O incoming strict radius]
    simp
  · rw [definition73PhaseTimeRegularContactKernel_eq_zero .O epsilon incoming contact]
    rfl

variable {M : RawIncidence} {d : ℕ}
  (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-- Each selected ORIGINAL atom is tested at its actual historical input.
The existential signed time is unrestricted by a physical time window. -/
def selectedContactSet (selected : Finset (Fin M.atomCount)) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    Set (Definition73GrowingHistoryPrefix d M count) :=
  {history | ∀ position : selectedBefore selected count bound,
    let incoming := pastIncoming schedule hpath presentations bound position.val history
    ∃ time ∈ definition73IncomingTimes
      (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2),
      ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon}

/-- The whole clock block contributes its TRUE zero/one mass. This does
not normalize a killed fiber or erase the empty-product case. -/
theorem clockBlockKernel_mass_eq_indicator (selected : Finset (Fin M.atomCount))
    (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count) :
    clockBlockKernel schedule hpath presentations selected epsilon count bound history Set.univ =
      (selectedContactSet schedule hpath presentations selected epsilon count bound).indicator
        (fun _ => (1 : ℝ≥0∞)) history := by
  letI : ∀ position : selectedBefore selected count bound, IsFiniteMeasure
      (overlapClockKernel d (epsilon,
        pastIncoming schedule hpath presentations bound position.val history)) :=
    fun position => isFiniteMeasure_overlapClockKernel epsilon _
  rw [clockBlockKernel_apply, Measure.pi_univ]
  by_cases contact : history ∈ selectedContactSet schedule hpath presentations
      selected epsilon count bound
  · rw [Set.indicator_of_mem contact]
    apply Finset.prod_eq_one
    intro position _
    rw [overlapClockKernel_mass, ite_eq_left (contact position)]
  · rw [Set.indicator_of_notMem contact]
    have missing : ∃ position : selectedBefore selected count bound,
        ¬(let incoming := pastIncoming schedule hpath presentations bound position.val history
          ∃ time ∈ definition73IncomingTimes
            (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2),
            ‖incoming.1.1 - incoming.2.1 + time • (incoming.1.2 - incoming.2.2)‖ = epsilon) := by
      exact not_forall.mp contact
    obtain ⟨position, absent⟩ := missing
    apply Finset.prod_eq_zero (Finset.mem_univ position)
    rw [overlapClockKernel_mass, ite_eq_right absent]

/-- Measurability follows from the proved kernel mass formula, not an
unjustified projection of a real-time existential set. -/
theorem measurableSet_selectedContactSet (selected : Finset (Fin M.atomCount))
    (epsilon : ℝ) (count : ℕ) (bound : count ≤ M.atomCount) :
    MeasurableSet (selectedContactSet (d := d) schedule hpath presentations
      selected epsilon count bound) := by
  have measurableMass : Measurable (fun history : Definition73GrowingHistoryPrefix d M count =>
      clockBlockKernel schedule hpath presentations selected epsilon count bound history Set.univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_clockBlockKernel schedule hpath presentations selected epsilon count bound)
  have same : selectedContactSet (d := d) schedule hpath presentations selected epsilon count bound =
      (fun history => clockBlockKernel schedule hpath presentations
        selected epsilon count bound history Set.univ) ⁻¹' {(1 : ℝ≥0∞)} := by
    ext history
    rw [Set.mem_preimage, Set.mem_singleton_iff,
      clockBlockKernel_mass_eq_indicator]
    by_cases contact : history ∈ selectedContactSet schedule hpath presentations selected epsilon count bound
    · simp [contact]
    · simp [contact]
  rw [same]
  exact measurableMass (measurableSet_singleton 1)

end

end Boltzmann.Molecule.ActualSelectedClockContact
