module

public import Boltzmann.Estimates.Prop1213ActualPrefixCrossing
public import Boltzmann.Estimates.Prop1213ActualPrefixRank

/-!
# Original Definition 7.1 budgets on the actual O-deletion target

The actual layer casts and original auxiliary forests give exact total R
and rho equalities. Combined with the literal root count, both original
Reduction 1 layer-selection inequalities transport to the SAME target.
This supplies no selector, target Clause (1b), or final thin-component bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

private def layerEquiv {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    AtomLayer source.layers.bounds ≃ AtomLayer target.layers.bounds where
  toFun := AtomLayer.cast trace.bounds_eq
  invFun := AtomLayer.cast trace.bounds_eq.symm
  left_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]
  right_inv := by intro layer; apply Subtype.ext; simp only [AtomLayer.val_cast]

/-- Sum the pointwise current/original equalities along the actual physical
layer equivalence. No selected-layer restriction is needed. -/
theorem q1213_actual_prefix_total_recollisions_eq
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    RawIncidence.layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation =
      RawIncidence.layerSelectionTotalRecollisions M.data.layers M.wellFormed.bondOrientation := by
  unfold RawIncidence.layerSelectionTotalRecollisions
  symm
  apply Fintype.sum_equiv (layerEquiv trace)
  intro layer
  exact (q1213_actual_prefix_layer_recollisions_eq M N trace layer (forests layer)).symm

/-- The original full Definition 7.1 rho is exactly retained by actual
O-deletion; both its physical crossing and recollision sums are preserved. -/
theorem q1213_actual_prefix_rho_eq
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    RawIncidence.layerSelectionRho N.data.layers N.wellFormed.bondOrientation =
      RawIncidence.layerSelectionRho M.data.layers M.wellFormed.bondOrientation := by
  unfold RawIncidence.layerSelectionRho
  rw [q1213_actual_prefix_total_recollisions_eq M N trace forests]
  congr 1
  symm
  apply Fintype.sum_equiv (layerEquiv trace)
  intro layer
  exact (q1213_actual_prefix_crossing_count trace layer).symm

/-- The two original Reduction 1 inequalities used in layer selection
hold on the SAME actual target. Original ExactIsF supplies the forests. -/
theorem q1213_actual_prefix_layer_selection_reduction
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (K : RawIncidence.LayerSelectionConstants)
    (reduction : RawIncidence.LayerSelectionReduction M.data.layers M.wellFormed.bondOrientation K) :
    RawIncidence.LayerSelectionReduction N.data.layers N.wellFormed.bondOrientation K := by
  have forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    fun layer => member.2.2.2.2.2.1.1 layer
  constructor
  · rw [q1213_actual_prefix_root_count trace, q1213_actual_prefix_rho_eq M N trace forests]
    exact reduction.root_card_le
  · rw [q1213_actual_prefix_total_recollisions_eq M N trace forests,
      q1213_actual_prefix_rho_eq M N trace forests]
    exact reduction.recollisions_le

end Boltzmann.HardSphere
