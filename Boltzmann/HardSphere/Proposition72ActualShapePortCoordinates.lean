module

public import Boltzmann.HardSphere.Proposition72ActualDecoratedForest

/-!
# Actual layer ports in label-free genuine-node and local-slot coordinates

Source: Proposition 7.2, proof part 2. The coordinate carrier is determined
by the counted actual shape. Every actual port is paired with its original
atom, mapped to that atom's genuine shape node and its original local slot.
The map is an equivalence and its inverse recovers the same original port.
This removes raw port names from the later extra-bond word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- All original ports at all original layer atoms, retaining their owners. -/
abbrev Proposition72LayerPort (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) ×
    M.data.incidence.portsAtAtom atom.1

/-- The complete genuine-node/local-slot port coordinates of this shape. -/
abbrev Proposition72ShapePort (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  (proposition72ActualDecoratedLayerForest M layer).1.Node × Fin 4

/-- Every actual port has exactly one shape coordinate and vice versa. -/
def proposition72LayerPortCoordinates (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Proposition72LayerPort M layer ≃ Proposition72ShapePort M layer :=
  (Equiv.sigmaCongrRight fun atom => proposition72AtomPortEquiv M atom.1).trans
    { toFun := fun port => ⟨proposition72ActualLayerShapeNodeEquiv M layer port.1, port.2⟩
      invFun := fun point => ⟨(proposition72ActualLayerShapeNodeEquiv M layer).symm point.1, point.2⟩
      left_inv := by
        rintro ⟨atom, slot⟩
        simp only [Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨node, slot⟩
        simp only [Equiv.apply_symm_apply] }

/-- Decoding a coordinate recovers the exact original port identity. -/
theorem proposition72LayerPortCoordinates_readback (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (port : Proposition72LayerPort M layer) :
    ((proposition72LayerPortCoordinates M layer).symm
      (proposition72LayerPortCoordinates M layer port)).2.1 = port.2.1 :=
  congrArg (fun original : Proposition72LayerPort M layer => original.2.1)
    ((proposition72LayerPortCoordinates M layer).symm_apply_apply port)

/-- Both original side ports of a layer bond belong to the original layer
port carrier. Their membership comes from that bond's actual endpoints. -/
def proposition72LayerBondPort (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (bond : M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (side : Side) : Proposition72LayerPort M layer :=
  ⟨⟨M.data.incidence.portAtom (M.wellFormed.bondOrientation.portOnSide bond.1 side), by
      have endpoints := (M.data.incidence.mem_bondsWithin M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer) bond.1).mp bond.2
      cases side with
      | bottom => exact endpoints.1
      | top => exact endpoints.2⟩,
    ⟨M.wellFormed.bondOrientation.portOnSide bond.1 side,
      (M.data.incidence.mem_portsAtAtom _ _).mpr rfl⟩⟩

/-- The named layer port belongs to exactly the original bond identity. -/
theorem proposition72LayerBondPort_edge (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (bond : M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (side : Side) :
    M.data.incidence.portEdge (proposition72LayerBondPort M layer bond side).2.1 = bond.1.1 :=
  M.wellFormed.bondOrientation.portEdge_portOnSide bond.1 side

/-- Exactly four coordinate ports per original atom; no raw port labels
or phantom vertices enlarge the carrier. -/
theorem proposition72ShapePort_card (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Nat.card (Proposition72ShapePort M layer) = 4 * (M.data.layers.atomsAt layer).card := by
  rw [Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,
    SlotForestShape.node_card, Fintype.card_fin, Fintype.card_coe]
  omega

end
end Boltzmann.HardSphere
