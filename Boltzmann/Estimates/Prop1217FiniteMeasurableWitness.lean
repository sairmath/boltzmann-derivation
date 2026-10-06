module

public import Boltzmann.Estimates.Prop1217FiniteMeasurableMaximum
public import Mathlib.Data.Fintype.Option

/-!
# A deterministic measurable optional witness from a finite carrier

Score a valid witness above the absent choice and an invalid witness below
it. The proved finite measurable maximum therefore returns a valid witness
whenever one exists, and returns absence exactly when no witness exists.
The enumeration and tie breaking are fixed independently of the state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory

private noncomputable def witnessEquiv (W : Type*) [Fintype W] := Fintype.equivFin (Option W)

private noncomputable def witnessValue {X W : Type*} (predicate : X → W → Prop)
    (state : X) : Option W → ℝ
  | none => 1
  | some witness => if predicate state witness then 2 else 0

private noncomputable def witnessScore {X W : Type*} [Fintype W] (predicate : X → W → Prop)
    (code : Fin (Fintype.card (Option W))) (state : X) : ℝ :=
  witnessValue predicate state ((witnessEquiv W).symm code)

private theorem code_nonempty (W : Type*) [Fintype W] :
    (Finset.univ : Finset (Fin (Fintype.card (Option W)))).Nonempty :=
  ⟨witnessEquiv W none, Finset.mem_univ _⟩

/-- A fixed finite classifier selecting the least maximal optional
witness score. No valid-witness choice or measurability oracle is assumed. -/
noncomputable def q1217FiniteWitnessCode {X W : Type*} [Fintype W]
    (predicate : X → W → Prop) : X → Fin (Fintype.card (Option W)) :=
  q1217FiniteMaximumCode Finset.univ (code_nonempty W) (witnessScore predicate)

/-- Decode the literal chosen witness or the absent value. -/
noncomputable def q1217FiniteWitnessChoice {X W : Type*} [Fintype W]
    (predicate : X → W → Prop) (state : X) : Option W :=
  (witnessEquiv W).symm (q1217FiniteWitnessCode predicate state)

/-- The actual finite choice is valid when present, and its absence
certifies that every witness in the original carrier is invalid. -/
theorem q1217_finite_witness_choice_spec {X W : Type*} [Fintype W]
    (predicate : X → W → Prop) (state : X) :
    match q1217FiniteWitnessChoice predicate state with
    | none => ∀ witness, ¬ predicate state witness
    | some witness => predicate state witness := by
  have maximal := (q1217_finite_maximum_code_spec Finset.univ (code_nonempty W)
    (witnessScore predicate) state).2
  have score (witness : Option W) : witnessValue predicate state witness ≤
      witnessValue predicate state (q1217FiniteWitnessChoice predicate state) := by
    simpa only [witnessScore, Equiv.symm_apply_apply, q1217FiniteWitnessChoice,
      q1217FiniteWitnessCode] using maximal (witnessEquiv W witness) (Finset.mem_univ _)
  cases choice : q1217FiniteWitnessChoice predicate state with
  | none =>
      intro witness valid
      have bound := score (some witness)
      rw [choice] at bound
      simp only [witnessValue, valid, ↓reduceIte] at bound
      norm_num at bound
  | some witness =>
      have bound := score none
      rw [choice] at bound
      by_contra invalid
      simp only [witnessValue, invalid, ↓reduceIte] at bound
      norm_num at bound

/-- The chosen optional witness is present exactly when the original
finite predicate has a genuine witness. -/
theorem q1217_finite_witness_choice_present_iff {X W : Type*} [Fintype W]
    (predicate : X → W → Prop) (state : X) :
    (∃ witness, q1217FiniteWitnessChoice predicate state = some witness) ↔
      ∃ witness, predicate state witness := by
  have specification := q1217_finite_witness_choice_spec predicate state
  cases choice : q1217FiniteWitnessChoice predicate state with
  | none =>
      rw [choice] at specification
      constructor
      · rintro ⟨witness, impossible⟩
        cases impossible
      · rintro ⟨witness, valid⟩
        exact False.elim (specification witness valid)
  | some witness =>
      rw [choice] at specification
      exact ⟨fun _ => ⟨witness, specification⟩, fun _ => ⟨witness, rfl⟩⟩

/-- Finite valid-witness events yield the actual classifier's
measurability through the proved score maximum. -/
theorem q1217_finite_witness_code_measurable {X W : Type*} [MeasurableSpace X] [Fintype W]
    (predicate : X → W → Prop) (measurablePredicate : ∀ witness, MeasurableSet {state | predicate state witness}) :
    Measurable (q1217FiniteWitnessCode predicate) := by
  apply q1217_finite_maximum_code_measurable
  intro code
  unfold witnessScore
  cases (witnessEquiv W).symm code with
  | none => exact measurable_const
  | some witness => exact Measurable.ite (measurablePredicate witness) measurable_const measurable_const

end Boltzmann.HardSphere
