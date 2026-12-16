module

public import Boltzmann.Molecule.LayerCutRawIncidence

/-!
# Actual bond orientation of the named temporal-layer incidence

The complete raw edge-side port fiber is identified with the literal
cut-edge-side fiber through the fixed port naming equivalence. The actual
one-port result on each side of a retained bond then proves the two fields
of BondOrientationWellFormed. No orientation is inferred from total arity.

The supplied link count remains arbitrary. No target line path, end
certificate, parent acyclicity, layer assignment, initial-link endpoint
data, or complete target molecule well-formedness is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- The complete actual raw edge-side fiber is the complete literal fiber,
with the same original side and the previously fixed port decoder. -/
def layerCutRawEdgeSidePortFiberEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : data.LayerCutEdge layer) (side : Side) :
    {port : (data.layerCutRawIncidence h layer linkCount).Port //
      port ∈ (data.layerCutRawIncidence h layer linkCount).portsOfEdgeOnSide
        (data.layerCutEdgeEquivIdentity layer edge) side} ≃
      {port : data.LayerPort layer // data.layerPortCutEdge layer port = edge ∧
        data.incidence.portSide port.1 = side} := by
  refine Equiv.subtypeEquiv (data.layerCutPortEquivIdentity layer).symm ?_
  intro port
  rw [RawIncidence.mem_portsOfEdgeOnSide]
  change (data.layerCutEdgeEquivIdentity layer
      (data.layerPortCutEdge layer ((data.layerCutPortEquivIdentity layer).symm port)) =
        data.layerCutEdgeEquivIdentity layer edge ∧
      data.incidence.portSide ((data.layerCutPortEquivIdentity layer).symm port).1 = side) ↔ _
  constructor
  · rintro ⟨sameEdge, sameSide⟩
    exact ⟨(data.layerCutEdgeEquivIdentity layer).injective sameEdge, sameSide⟩
  · rintro ⟨sameEdge, sameSide⟩
    exact ⟨congrArg (data.layerCutEdgeEquivIdentity layer) sameEdge, sameSide⟩

/-- Forward transport uses exactly the original raw-port decoder. -/
@[simp] theorem layerCutRawEdgeSidePortFiberEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : data.LayerCutEdge layer) (side : Side)
    (port : {port : (data.layerCutRawIncidence h layer linkCount).Port //
      port ∈ (data.layerCutRawIncidence h layer linkCount).portsOfEdgeOnSide
        (data.layerCutEdgeEquivIdentity layer edge) side}) :
    (data.layerCutRawEdgeSidePortFiberEquiv h layer linkCount edge side port).1 =
      (data.layerCutPortEquivIdentity layer).symm port.1 := rfl

/-- Reverse transport names the very same retained original port. -/
@[simp] theorem layerCutRawEdgeSidePortFiberEquiv_symm_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : data.LayerCutEdge layer) (side : Side)
    (port : {port : data.LayerPort layer // data.layerPortCutEdge layer port = edge ∧
      data.incidence.portSide port.1 = side}) :
    ((data.layerCutRawEdgeSidePortFiberEquiv h layer linkCount edge side).symm port).1 =
      data.layerCutPortEquivIdentity layer port.1 := rfl

/-- Cardinality is transported only after the complete side-fiber equivalence. -/
theorem layerCutRawIncidence_portsOfEdgeOnSide_card_naming (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : data.LayerCutEdge layer) (side : Side) :
    ((data.layerCutRawIncidence h layer linkCount).portsOfEdgeOnSide
      (data.layerCutEdgeEquivIdentity layer edge) side).card =
      Fintype.card {port : data.LayerPort layer // data.layerPortCutEdge layer port = edge ∧
        data.incidence.portSide port.1 = side} := by
  simpa only [Fintype.card_coe] using Fintype.card_congr
    (data.layerCutRawEdgeSidePortFiberEquiv h layer linkCount edge side)

/-- Every actual raw bond has one port on each specified side, inherited
from the same literal cut bond's proved side-specific fiber. -/
theorem layerCutRawIncidence_portsOfEdgeOnSide_card_of_bond (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (edge : (data.layerCutRawIncidence h layer linkCount).Edge)
    (bond : (data.layerCutRawIncidence h layer linkCount).edgeForm edge = .bond)
    (side : Side) :
    ((data.layerCutRawIncidence h layer linkCount).portsOfEdgeOnSide edge side).card = 1 := by
  obtain ⟨literalEdge, rfl⟩ := (data.layerCutEdgeEquivIdentity layer).surjective edge
  rw [data.layerCutRawIncidence_edgeForm_naming] at bond
  rw [data.layerCutRawIncidence_portsOfEdgeOnSide_card_naming]
  exact data.layerCutPortSideFiber_card_of_bond h layer literalEdge bond side

/-- Both actual bond-orientation fields hold. This uses side-specific
original incidence, not an inference from the total two-port arity. -/
theorem layerCutRawIncidence_bondOrientationWellFormed (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ) :
    (data.layerCutRawIncidence h layer linkCount).BondOrientationWellFormed where
  bottomPort_card edge bond :=
    data.layerCutRawIncidence_portsOfEdgeOnSide_card_of_bond
      h layer linkCount edge bond .bottom
  topPort_card edge bond :=
    data.layerCutRawIncidence_portsOfEdgeOnSide_card_of_bond
      h layer linkCount edge bond .top

end

end Boltzmann.Molecule.MoleculeData
