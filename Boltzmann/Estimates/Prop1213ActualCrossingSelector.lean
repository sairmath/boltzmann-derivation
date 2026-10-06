module

public import Boltzmann.Estimates.Prop1213ActualSelectionBudgets
public import Boltzmann.Molecule.Cutting.LayerSelection

/-!
# The actual target has an original crossing-threshold candidate

Equation (7.1), original Reduction 1, and the original lower layer 1
force a threshold candidate. The finite geometric sum is at most 1/2
when cSeven is at least 3; recollisions consume at most the other half
when cTen is at least 2. Exact actual-prefix transport supplies all these
source facts on the same N. No candidate or selector is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private theorem positive_layer_geometric_sum (bounds : LayerBounds) (lower : bounds.ellLo = 1) :
    (∑ layer : AtomLayer bounds, (1 / 3 : ℝ) ^ layer.val) ≤ 1 / 2 := by
  have finite (n : ℕ) : (∑ k ∈ Finset.range n, (1 / 3 : ℝ) ^ (k + 1)) =
      (1 - (1 / 3 : ℝ) ^ n) / 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have same : (∑ layer : AtomLayer bounds, (1 / 3 : ℝ) ^ layer.val) =
      ∑ k ∈ Finset.range bounds.ellHi, (1 / 3 : ℝ) ^ (k + 1) := by
    apply Finset.sum_bij (fun layer _ => layer.val - 1)
    · intro layer _
      have low := AtomLayer.lower_le layer
      have high := AtomLayer.le_upper layer
      exact Finset.mem_range.mpr (by omega)
    · intro first _ last _ same
      apply Subtype.ext
      have firstLow := AtomLayer.lower_le first
      have lastLow := AtomLayer.lower_le last
      omega
    · intro k member
      refine ⟨⟨k + 1, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, Finset.mem_univ _, by simp⟩
      · omega
      · have high := Finset.mem_range.mp member
        omega
    · intro layer _
      have low := AtomLayer.lower_le layer
      congr 1
      omega
  rw [same, finite]
  have nonnegative : 0 ≤ (1 / 3 : ℝ) ^ bounds.ellHi := by positivity
  linarith

/-- Original source bounds force a crossing candidate on the actual N,
without assuming a selector, a candidate, or a final density bound. -/
theorem q1213_actual_crossing_threshold_nonempty
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (K : LayerSelectionConstants)
    (reduction : LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K)
    (seven : 3 ≤ K.cSeven) (ten : 2 ≤ K.cTen) :
    ∃ layer : AtomLayer N.data.layers.bounds,
      K.cSeven⁻¹ ^ layer.val * (layerSelectionRho N.data.layers N.wellFormed.bondOrientation : ℝ) ≤
        (layerSelectionCrossingCount N.data.layers layer : ℝ) := by
  classical
  have lower : N.data.layers.bounds.ellLo = 1 := by
    rw [← trace.bounds_eq]
    exact member.1
  have currentReduction := q1213_actual_prefix_layer_selection_reduction M N member trace K reduction
  have sevenInverse : K.cSeven⁻¹ ≤ (1 / 3 : ℝ) := by
    have bound := inv_anti₀ (by norm_num : (0 : ℝ) < 3) seven
    norm_num at bound ⊢
    exact bound
  have tenInverse : K.cTen⁻¹ ≤ (1 / 2 : ℝ) := by
    have bound := inv_anti₀ (by norm_num : (0 : ℝ) < 2) ten
    norm_num at bound ⊢
    exact bound
  have sumBound : (∑ layer : AtomLayer N.data.layers.bounds, K.cSeven⁻¹ ^ layer.val) ≤ (1 / 2 : ℝ) := by
    refine (Finset.sum_le_sum (fun layer _ => ?_)).trans (positive_layer_geometric_sum _ lower)
    exact pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans K.one_le_cSeven)) sevenInverse _
  by_contra absent
  push Not at absent
  have strict : (∑ layer : AtomLayer N.data.layers.bounds,
      (layerSelectionCrossingCount N.data.layers layer : ℝ)) <
      ∑ layer : AtomLayer N.data.layers.bounds,
        K.cSeven⁻¹ ^ layer.val * (layerSelectionRho N.data.layers N.wellFormed.bondOrientation : ℝ) := by
    exact Finset.sum_lt_sum (fun layer _ => (absent layer).le)
      ⟨N.data.layers.bounds.bottom, Finset.mem_univ _, absent _⟩
  rw [← Finset.sum_mul] at strict
  have counts := strict.trans_le (mul_le_mul_of_nonneg_right sumBound (Nat.cast_nonneg _))
  have recollisions := currentReduction.recollisions_le.trans
    (mul_le_mul_of_nonneg_right tenInverse (Nat.cast_nonneg _))
  have identity : (layerSelectionRho N.data.layers N.wellFormed.bondOrientation : ℝ) =
      (∑ layer : AtomLayer N.data.layers.bounds, (layerSelectionCrossingCount N.data.layers layer : ℝ)) +
        (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) := by
    unfold layerSelectionRho
    rw [Nat.cast_add, Nat.cast_sum]
  linarith only [counts, recollisions, identity]

end Boltzmann.HardSphere
