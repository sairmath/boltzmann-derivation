module

public import Boltzmann.Estimates.Prop1213PhysicalCompleteCount
public import Boltzmann.Estimates.Prop1213ActualPrefixAtomLoss

/-!
# Actual complete-component growth is charged to deletion steps

Combine exact physical rank preservation with the literal retained-atom
count and the unchanged occurring-line carrier. Splitting is allowed and
costs at most one complete component per actual O-deletion. The original
source root clause then bounds current physical atom components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Under the original queried auxiliary forest, every new complete
component is charged to an actual deletion step on the SAME prefix. -/
theorem q1213_actual_prefix_complete_component_growth
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer M.data.layers.bounds)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    Nat.card (N.data.ExactLayerComponent (AtomLayer.cast trace.bounds_eq layer)) ≤
      Nat.card (M.data.ExactLayerComponent layer) + trace.stepCount := by
  have before := q1213_physical_recollision_complete_count M layer
  have after := q1213_physical_recollision_complete_count N (AtomLayer.cast trace.bounds_eq layer)
  have rank := q1213_actual_prefix_physical_recollision_eq M N trace layer forest
  have atoms := q1213_actual_prefix_physical_atom_count trace layer
  have lines := Fintype.card_congr (trace.exactLayerLineEquiv layer)
  simp only [MoleculeData.ExactLayerLine, Fintype.card_coe] at lines
  omega

/-- Original ExactIsF supplies the root count and queried forest. The
current atom-component bound explicitly includes actual splitting cost;
no root/Clause (1b) hypothesis on N is used. -/
theorem q1213_actual_prefix_physical_components_le_crossings_add_steps
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (layer : AtomLayer M.data.layers.bounds) :
    N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) ≤
      RawIncidence.layerSelectionCrossingCount N.data.layers (AtomLayer.cast trace.bounds_eq layer) + trace.stepCount := by
  have atoms := q1213_physical_atom_components_le_complete N (AtomLayer.cast trace.bounds_eq layer)
  have growth := q1213_actual_prefix_complete_component_growth M N trace layer
    (member.2.2.2.2.2.1.1 layer)
  have original := q1213_original_complete_component_count M member layer
  rw [q1213_actual_prefix_crossing_count trace layer]
  change _ ≤ (M.data.layers.linesCrossingAt layer).card + trace.stepCount
  omega

end Boltzmann.HardSphere
