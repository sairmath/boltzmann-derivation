module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateFacts
public import Boltzmann.Molecule.Cutting.ToyPathCandidateCrossings
public import Boltzmann.Molecule.Cutting.ToyLayerSource

/-!
# The original successive layer choices for the native path candidate

All counts refer to the same actual equation (5.88) candidate, with its
original parameter record and two source caps. The canonical initial-link
set and each layer recollision contribution vanish on their actual carriers.
The two Definition 11.23 candidate sets are computed in their original order.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

local instance {bounds : LayerBounds} : LinearOrder (AtomLayer bounds) :=
  inferInstanceAs (LinearOrder {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "M" => candidate parameters hL m hcap₁ hcap₂

private theorem layer_cases (layer : AtomLayer (M).data.layers.bounds) :
    layer = (M).data.layers.bounds.bottom ∨ layer = (M).data.layers.bounds.top := by
  have h := Finset.mem_Icc.mp layer.2
  change 1 ≤ layer.1 ∧ layer.1 ≤ 2 at h
  rcases (show layer.1 = 1 ∨ layer.1 = 2 by omega) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- The literal initial-link label set of the actual candidate is empty. -/
theorem candidate_initialLinkLabelSet_empty : initialLinkLabelSet M = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro label hlabel
  obtain ⟨line, ⟨link, _⟩, _⟩ := (mem_initialLinkLabelSet M label).mp hlabel
  have h := link.val.isLt
  have hz := candidate_linkCount parameters hL m hcap₁ hcap₂
  omega

/-- The existing Definition 7.1 parameter equals the actual crossing sum. -/
theorem candidate_rho_eq : (M).definition71Rho = 2 * m + 7 := by
  rw [(M).toy_definition71Rho_eq_sum_crossings
    (candidate_initialLinkLabelSet_empty parameters hL m hcap₁ hcap₂)
    (candidate_layer_forest parameters hL m hcap₁ hcap₂ (M).wellFormed.bondOrientation)]
  have huniv : (Finset.univ : Finset (AtomLayer (M).data.layers.bounds)) =
      {(M).data.layers.bounds.bottom, (M).data.layers.bounds.top} := by
    ext layer
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact layer_cases parameters hL m hcap₁ hcap₂ layer
  rw [huniv, Finset.sum_pair (by
    intro heq
    have hv := congrArg (fun l : AtomLayer (M).data.layers.bounds => l.val) heq
    change 1 = 2 at hv
    omega), candidate_crossingCount_bottom, candidate_crossingCount_top]

/-- The upper selection's actual eligible set has only physical layer one. -/
theorem candidate_upper_candidates {C : ℝ} (hC : 2 ≤ C)
    (hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7) :
    ToyLayerSelection.candidates Finset.univ (M).data.layers.toyCrossingCount C
      ((M).definition71Rho : ℝ) = {(M).data.layers.bounds.bottom} := by
  ext layer
  constructor
  · intro hc
    have ht := (ToyLayerSelection.mem_candidates _ _ _ _ _).mp hc |>.2
    rcases layer_cases parameters hL m hcap₁ hcap₂ layer with hb | hu
    · exact Finset.mem_singleton.mpr hb
    · subst layer
      change ((M).definition71Rho : ℝ) ≤ C ^ 2 * (M).data.layers.toyCrossingCount (M).data.layers.bounds.top at ht
      rw [candidate_rho_eq, candidate_crossingCount_top] at ht
      push_cast at ht
      linarith
  · intro hb
    have heq := Finset.mem_singleton.mp hb
    subst layer
    apply (ToyLayerSelection.mem_candidates _ _ _ _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change ((M).definition71Rho : ℝ) ≤ C ^ 1 * (M).data.layers.toyCrossingCount (M).data.layers.bounds.bottom
    rw [candidate_rho_eq, candidate_crossingCount_bottom, pow_one]
    push_cast
    have hp := mul_le_mul_of_nonneg_right hC
      (show (0 : ℝ) ≤ 2 * (m : ℝ) + 4 by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem candidate_upper_candidates_nonempty {C : ℝ} (hC : 2 ≤ C)
    (hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7) :
    (ToyLayerSelection.candidates Finset.univ (M).data.layers.toyCrossingCount C
      ((M).definition71Rho : ℝ)).Nonempty := by
  rw [candidate_upper_candidates parameters hL m hcap₁ hcap₂ hC hlarge]
  exact Finset.singleton_nonempty _

/-- The first maximum in Definition 11.23 is the actual bottom layer. -/
theorem candidate_choose_previous {C : ℝ} (hC : 2 ≤ C)
    (hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7) :
    ToyLayerSelection.choose Finset.univ (M).data.layers.toyCrossingCount C
      ((M).definition71Rho : ℝ)
      (candidate_upper_candidates_nonempty parameters hL m hcap₁ hcap₂ hC hlarge) =
        (M).data.layers.bounds.bottom := by
  apply Finset.mem_singleton.mp
  rw [← candidate_upper_candidates parameters hL m hcap₁ hcap₂ hC hlarge]
  exact Finset.max'_mem _ _

theorem candidate_top_threshold {C : ℝ}
    (hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7) :
    C ^ (M).data.layers.bounds.ellHi * (M).data.layers.toyCrossingCount (M).data.layers.bounds.top <
      ((M).definition71Rho : ℝ) := by
  change C ^ 2 * (M).data.layers.toyCrossingCount (M).data.layers.bounds.top < _
  rw [candidate_crossingCount_top, candidate_rho_eq]
  push_cast
  exact hlarge

/-- Taking the original successor gives physical layer two. -/
theorem candidate_choose_upper {C : ℝ} (hC : 2 ≤ C)
    (hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7) :
    ToyLayerSelection.upperSuccessor (M).data.layers C ((M).definition71Rho : ℝ)
      (candidate_upper_candidates_nonempty parameters hL m hcap₁ hcap₂ hC hlarge)
      (candidate_top_threshold parameters hL m hcap₁ hcap₂ hlarge) = (M).data.layers.bounds.top := by
  apply Subtype.ext
  rw [ToyLayerSelection.upperSuccessor_index,
    candidate_choose_previous parameters hL m hcap₁ hcap₂ hC hlarge]
  rfl

/-- The lower selection uses the original connected-crossing carrier,
including both isolated lower roots, and has only physical layer one. -/
theorem candidate_lower_candidates
    (orientation : (M).data.incidence.BondOrientationWellFormed)
    {C' : ℝ} (hC' : 1 ≤ C') :
    ToyLayerSelection.candidates (ToyLayerSelection.belowUpper (M).data.layers.bounds.top)
      ((M).data.layers.toyConnectionCount orientation (M).data.layers.bounds.bottom (M).data.layers.bounds.top)
      C' ((M).data.layers.toyCrossingCount (M).data.layers.bounds.bottom) =
        {(M).data.layers.bounds.bottom} := by
  ext layer
  rcases layer_cases parameters hL m hcap₁ hcap₂ layer with rfl | rfl
  · rw [ToyLayerSelection.mem_candidates, Finset.mem_singleton]
    simp only [ToyLayerSelection.mem_belowUpper, candidate_crossingCount_bottom,
      candidate_connectionCount_bottom]
    change 1 < 2 ∧ ((2 * m + 4 : ℕ) : ℝ) ≤ C' ^ 1 * ((2 * m + 4 : ℕ) : ℝ) ↔ True
    simp only [pow_one, iff_true]
    exact ⟨by omega, by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * m + 4)]⟩
  · rw [ToyLayerSelection.mem_candidates, Finset.mem_singleton]
    simp only [ToyLayerSelection.mem_belowUpper, lt_self_iff_false, false_and]
    have hne : (M).data.layers.bounds.top ≠ (M).data.layers.bounds.bottom := by
      intro heq
      have hv := congrArg (fun l : AtomLayer (M).data.layers.bounds => l.val) heq
      change 2 = 1 at hv
      omega
    exact iff_false_intro hne |>.symm

theorem candidate_lower_candidates_nonempty
    (orientation : (M).data.incidence.BondOrientationWellFormed)
    {C' : ℝ} (hC' : 1 ≤ C') :
    (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper (M).data.layers.bounds.top)
      ((M).data.layers.toyConnectionCount orientation (M).data.layers.bounds.bottom (M).data.layers.bounds.top)
      C' ((M).data.layers.toyCrossingCount (M).data.layers.bounds.bottom)).Nonempty := by
  rw [candidate_lower_candidates parameters hL m hcap₁ hcap₂ orientation hC']
  exact Finset.singleton_nonempty _

/-- The second maximum is the bottom layer, after the first maximum's
successor has fixed the top layer. -/
theorem candidate_choose_lower
    (orientation : (M).data.incidence.BondOrientationWellFormed)
    {C' : ℝ} (hC' : 1 ≤ C') :
    ToyLayerSelection.choose (ToyLayerSelection.belowUpper (M).data.layers.bounds.top)
      ((M).data.layers.toyConnectionCount orientation (M).data.layers.bounds.bottom (M).data.layers.bounds.top)
      C' ((M).data.layers.toyCrossingCount (M).data.layers.bounds.bottom)
      (candidate_lower_candidates_nonempty parameters hL m hcap₁ hcap₂ orientation hC') =
        (M).data.layers.bounds.bottom := by
  apply Finset.mem_singleton.mp
  rw [← candidate_lower_candidates parameters hL m hcap₁ hcap₂ orientation hC']
  exact Finset.max'_mem _ _

end
end Boltzmann.Molecule.ToyPathSequence
