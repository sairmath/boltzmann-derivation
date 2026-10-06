module

public import Boltzmann.Estimates.Prop1217ActualGainMeasurability

/-!
# A deterministic measurable choice from a finite scored family

Choose the least code among the actual maximizers of a nonempty finite
family. Finiteness proves existence, comparisons of measurable scores
prove cell measurability, and the selected score dominates every member.
This supplies the selection mechanism for the fixed actual tally family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory

private noncomputable def maxima {X : Type*} {n : ℕ} (family : Finset (Fin n))
    (score : Fin n → X → ℝ) (state : X) : Finset (Fin n) :=
  family.filter fun code => ∀ other ∈ family, score other state ≤ score code state

private theorem maxima_nonempty {X : Type*} {n : ℕ} (family : Finset (Fin n))
    (nonempty : family.Nonempty) (score : Fin n → X → ℝ) (state : X) :
    (maxima family score state).Nonempty := by
  obtain ⟨code, member, maximal⟩ := Finset.exists_max_image family (fun code => score code state) nonempty
  exact ⟨code, Finset.mem_filter.mpr ⟨member, maximal⟩⟩

/-- Least actual maximizer code; ties are settled without a physical
or configuration-dependent enumeration of the candidate family. -/
noncomputable def q1217FiniteMaximumCode {X : Type*} {n : ℕ} (family : Finset (Fin n))
    (nonempty : family.Nonempty) (score : Fin n → X → ℝ) (state : X) : Fin n :=
  (maxima family score state).min' (maxima_nonempty family nonempty score state)

/-- Membership and optimality are proved from the finite maximum. -/
theorem q1217_finite_maximum_code_spec {X : Type*} {n : ℕ} (family : Finset (Fin n))
    (nonempty : family.Nonempty) (score : Fin n → X → ℝ) (state : X) :
    q1217FiniteMaximumCode family nonempty score state ∈ family ∧
      ∀ other ∈ family, score other state ≤ score (q1217FiniteMaximumCode family nonempty score state) state := by
  exact Finset.mem_filter.mp (Finset.min'_mem _ (maxima_nonempty family nonempty score state))

/-- Every cell of the actual least-maximizer classifier is a finite
Boolean combination of measurable score comparisons. -/
theorem q1217_finite_maximum_code_measurable {X : Type*} [MeasurableSpace X] {n : ℕ}
    (family : Finset (Fin n)) (nonempty : family.Nonempty) (score : Fin n → X → ℝ)
    (measurableScore : ∀ code, Measurable (score code)) :
    Measurable (q1217FiniteMaximumCode family nonempty score) := by
  apply measurable_to_countable'
  intro code
  have description : (q1217FiniteMaximumCode family nonempty score) ⁻¹' {code} =
      {state | (code ∈ family ∧ ∀ other ∈ family, score other state ≤ score code state) ∧
        ∀ other : Fin n, (other ∈ family ∧ ∀ next ∈ family, score next state ≤ score other state) → code ≤ other} := by
    ext state
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, q1217FiniteMaximumCode,
      Finset.min'_eq_iff, maxima, Finset.mem_filter]
  rw [description]
  measurability

end Boltzmann.HardSphere
