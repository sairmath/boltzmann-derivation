module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateSelection

/-!
# The explicit two-layer constant regime on the original candidate counts

The actual highest layer is two, irrespective of the ambient scale bound.
The strict original upper threshold quantitatively makes the three actual
roots small compared with rho and v-star. A separate scalar choice realizes
any prescribed finite hierarchy multiplier; it does not claim one fixed C
works for every unbounded later C'.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "M" => candidate parameters hL m hcap₁ hcap₂

/-- The original top-root carrier is smaller than rho-prime by a factor C. -/
theorem candidate_root_mul_lt_previous_crossings {C : ℝ} (hC : 2 ≤ C)
    (hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7) :
    C * (((M).labels.rootLabelSet (M).data.layers).card : ℝ) <
      ((M).data.layers.toyCrossingCount (M).data.layers.bounds.bottom : ℝ) := by
  rw [candidate_rootLabelSet_card, candidate_crossingCount_bottom]
  push_cast
  have hmul := mul_le_mul_of_nonneg_right hC (show (0 : ℝ) ≤ C by linarith)
  nlinarith

/-- The exact original root-cardinality/rho ratio is strictly below C^-2. -/
theorem candidate_root_div_rho_lt {C : ℝ} (hC : 2 ≤ C)
    (hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7) :
    (((M).labels.rootLabelSet (M).data.layers).card : ℝ) / (M).definition71Rho <
      1 / C ^ 2 := by
  rw [candidate_rootLabelSet_card, candidate_rho_eq]
  push_cast
  have hCpos : 0 < C := by linarith
  apply (div_lt_div_iff₀ (show (0 : ℝ) < 2 * (m : ℝ) + 7 by positivity)
    (sq_pos_of_pos hCpos)).mpr
  simpa only [one_mul, mul_comm] using hlarge

/-- The original v-star count uses the same actual crossing carrier, so
the root-cardinality/v-star ratio is strictly below C^-1. -/
theorem candidate_root_div_connectionCount_lt
    (orientation : (M).data.incidence.BondOrientationWellFormed)
    {C : ℝ} (hC : 2 ≤ C) (hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7) :
    (((M).labels.rootLabelSet (M).data.layers).card : ℝ) /
        ((M).data.layers.toyConnectionCount orientation (M).data.layers.bounds.bottom
          (M).data.layers.bounds.top (M).data.layers.bounds.bottom : ℝ) < 1 / C := by
  have hbound := candidate_root_mul_lt_previous_crossings parameters hL m hcap₁ hcap₂ hC hlarge
  rw [candidate_rootLabelSet_card, candidate_crossingCount_bottom] at hbound
  rw [candidate_rootLabelSet_card, candidate_connectionCount_bottom]
  push_cast at hbound ⊢
  apply (div_lt_div_iff₀ (show (0 : ℝ) < 2 * (m : ℝ) + 4 by positivity)
    (show 0 < C by linarith)).mpr
  simpa only [one_mul, mul_comm] using hbound

/-- Any prescribed finite multiplier of (C')^2 can be realized by choosing
C=max(2,K*(C')^2). This is an existential choice for the supplied constants,
not a simultaneous hierarchy for all unbounded subsequent C'. -/
theorem two_layer_selection_constants_exist (K C' : ℝ) (_hK : 0 < K) (_hC' : 1 ≤ C') :
    ∃ C : ℝ, 2 ≤ C ∧ K * C' ^ 2 ≤ C :=
  ⟨max 2 (K * C' ^ 2), le_max_left _ _, le_max_right _ _⟩

end
end Boltzmann.Molecule.ToyPathSequence
