module

public import Boltzmann.Molecule.LayerCutLayerData
public import Boltzmann.Molecule.LayerCutInitialLinkEndpoints

/-!
# Actual well-formed temporal cut molecule data

The actual raw incidence is instantiated at the exact retained-link
cardinality. Its proved global line paths, atom valences and parent
acyclicity combine with the actual singleton physical-layer data and
transported original unordered link endpoints.

All initial-link well-formedness fields are discharged. A named link
decodes to an actual retained link and therefore witnesses physical
layer one; every local line starts at that same physical layer.
No target molecule or well-formedness certificate is assumed.
This constructs the temporal piece, not its qualification in F or a
reverse reassembly theorem for equation (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

/-- The actual transported initial links satisfy all original link laws
on the actual singleton layer data and the SAME raw incidence. -/
theorem layerCutInitialLinkData_wellFormed (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    (data.layerCutInitialLinkData h layer).WellFormed
      (data.layerCutLayerData h layer (data.layerCutInitialLinkCount layer)) where
  linkEnds_injective := data.layerCutInitialLinkData_linkEnds_injective h layer
  ellLo_eq_one link := ((data.layerCutInitialLinkEquivIdentity layer).symm link).2
  endpoints_start_at_one link := by
    intro endEdge incident
    change layer.1 = 1
    exact ((data.layerCutInitialLinkEquivIdentity layer).symm link).2

/-- The actual temporal molecule data, with the exact physical layer and
the complete original links retained only at physical layer one. -/
noncomputable def layerCutMoleculeData (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) : MoleculeData where
  incidence := data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer)
  layers := data.layerCutLayerData h layer (data.layerCutInitialLinkCount layer)
  links := data.layerCutInitialLinkData h layer

/-- The stored incidence is the SAME actual raw cut at the exact link cardinality. -/
@[simp] theorem layerCutMoleculeData_incidence (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    (data.layerCutMoleculeData h layer).incidence =
      data.layerCutRawIncidence h layer (data.layerCutInitialLinkCount layer) := rfl

/-- The stored layers are the actual proved singleton physical-layer assignment. -/
@[simp] theorem layerCutMoleculeData_layers (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    (data.layerCutMoleculeData h layer).layers =
      data.layerCutLayerData h layer (data.layerCutInitialLinkCount layer) := rfl

/-- The stored links are the complete transported actual original endpoint pairs. -/
@[simp] theorem layerCutMoleculeData_links (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    (data.layerCutMoleculeData h layer).links =
      data.layerCutInitialLinkData h layer := rfl

/-- ALL original molecule well-formedness fields hold for the actual temporal piece. -/
theorem layerCutMoleculeData_wellFormed (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    (data.layerCutMoleculeData h layer).WellFormed where
  linePathWellFormed :=
    data.layerCutRawIncidence_linePathWellFormed h layer (data.layerCutInitialLinkCount layer)
  atomsHaveTwoTopPorts :=
    data.layerCutRawIncidence_atomsHaveTwoTopPorts h layer (data.layerCutInitialLinkCount layer)
  atomsHaveTwoBottomPorts :=
    data.layerCutRawIncidence_atomsHaveTwoBottomPorts h layer (data.layerCutInitialLinkCount layer)
  parentAcyclic :=
    data.layerCutRawIncidence_parentAcyclic h layer (data.layerCutInitialLinkCount layer)
  layerWellFormed :=
    data.layerCutLayerData_wellFormed h layer (data.layerCutInitialLinkCount layer)
  initialLinkWellFormed := data.layerCutInitialLinkData_wellFormed h layer

/-- The complete constructed molecule retains exactly the selected physical layer. -/
theorem layerCutMoleculeData_singleLayer (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    (data.layerCutMoleculeData h layer).layers.bounds.ellLo = layer.1 ∧
      (data.layerCutMoleculeData h layer).layers.bounds.ellHi = layer.1 := ⟨rfl, rfl⟩

end Boltzmann.Molecule.MoleculeData
