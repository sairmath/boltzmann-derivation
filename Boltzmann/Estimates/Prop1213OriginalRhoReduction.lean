module

public import Boltzmann.Estimates.Prop1213OriginalBoundaryPrefix

/-!
# Reduction 1 on the existing full original rho, including s0

Use the original Definition 7.1 parameter in both source inequalities.
The same actual O-prefix transports them exactly. The old positive-only
reduction implies this one, but no converse is asserted. At boundary zero
the printed (12.23) exponent is zero; its exact arithmetic scope is stated
explicitly instead of reusing an invalid positive-only geometric sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The two actual Reduction 1 inputs used by Definition 12.12, with
the original full Definition 7.1 rho in both inequalities. -/
structure q1213OriginalReduction (M : LabeledMolecule) (K : LayerSelectionConstants) : Prop where
  root_card_le : (M.data.layers.rootLines.card : ℝ) ≤ K.cTwelve⁻¹ * (M.definition71Rho : ℝ)
  recollisions_le : (layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation : ℝ) ≤
    K.cTen⁻¹ * (M.definition71Rho : ℝ)

/-- Exact scope inclusion for existing proofs with the stronger old
positive-only assumptions; the full-rho converse is not claimed. -/
theorem q1213_original_reduction_of_positive (M : LabeledMolecule) (K : LayerSelectionConstants)
    (old : LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K) :
    q1213OriginalReduction M K := by
  have bound : layerSelectionRho M.data.layers M.wellFormed.bondOrientation ≤ M.definition71Rho := by
    rw [q1213_original_rho_positive_relation]
    omega
  have castBound : (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ) ≤
      (M.definition71Rho : ℝ) := by exact_mod_cast bound
  exact ⟨old.root_card_le.trans (mul_le_mul_of_nonneg_left castBound
      (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTwelve)),
    old.recollisions_le.trans (mul_le_mul_of_nonneg_left castBound
      (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cTen))⟩

/-- The original full-rho source inequalities hold on the SAME actual
target, with exact original H0 and root readers and auxiliary forests. -/
theorem q1213_actual_prefix_original_reduction
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (K : LayerSelectionConstants)
    (reduction : q1213OriginalReduction M K) : q1213OriginalReduction N K := by
  have forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    fun layer => member.2.2.2.2.2.1.1 layer
  constructor
  · rw [q1213_actual_prefix_root_count trace, q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.root_card_le
  · rw [q1213_actual_prefix_total_recollisions_eq M N trace forests,
      q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.recollisions_le

/-- With the printed exponent zero, an H0 threshold candidate is
equivalent to vanishing of the positive-only rho. This keeps the exact
original constants and does not assert that a candidate exists. -/
theorem q1213_original_h0_threshold_iff (M : LabeledMolecule) (K : LayerSelectionConstants) :
    K.cSeven⁻¹ ^ q1213BoundaryIndex (none : q1213Boundary M.data.layers.bounds) *
        (M.definition71Rho : ℝ) ≤ (q1213BoundaryCount M none : ℝ) ↔
      layerSelectionRho M.data.layers M.wellFormed.bondOrientation = 0 := by
  change K.cSeven⁻¹ ^ 0 * (M.definition71Rho : ℝ) ≤ (M.initialLinkParticleNumber : ℝ) ↔ _
  rw [pow_zero, one_mul, q1213_original_rho_positive_relation, Nat.cast_add]
  constructor
  · intro bound
    have zero : (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ) = 0 := by
      have nonnegative : (0 : ℝ) ≤ (layerSelectionRho M.data.layers M.wellFormed.bondOrientation : ℝ) :=
        Nat.cast_nonneg _
      linarith
    exact_mod_cast zero
  · intro zero
    rw [zero]
    simp

end Boltzmann.HardSphere
