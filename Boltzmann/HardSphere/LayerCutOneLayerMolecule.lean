module

public import Boltzmann.HardSphere.PenroseMolecules
public import Boltzmann.Molecule.LayerCutLabeledMolecule

/-!
# Actual temporal cuts inhabit the original one-layer source domain

The constructed labeled piece has precisely its selected physical layer.
If that original physical index is positive, it supplies the original
Definition57OneLayerMolecule domain without an assumed target molecule.
This is only the exact one-layer domain: no F qualification, cluster
regularity, forest, progressing condition or reverse equation (5.88)
preimage is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- The actual temporal piece satisfies the original named singleton-layer predicate. -/
theorem layerCut_isSingleLayerAt (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Definition57IsSingleLayerAt layer.1 (M.layerCut layer) :=
  M.data.layerCutMoleculeData_singleLayer M.wellFormed layer

/-- At an explicitly positive physical layer, the actual constructed piece
inhabits Definition 5.7's original one-layer molecule domain. -/
noncomputable def definition57OneLayerCut (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (positive : 1 ≤ layer.1) :
    Definition57OneLayerMolecule layer.1 where
  molecule := M.layerCut layer
  layer_positive := positive
  lowestLayer_eq := (layerCut_isSingleLayerAt M layer).1
  highestLayer_eq := (layerCut_isSingleLayerAt M layer).2

end Boltzmann.HardSphere
