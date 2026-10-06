module

public import Boltzmann.HardSphere.Proposition72ActualShapePortCoordinates
public import Boltzmann.Molecule.PortAtAtomEdgeInjective

/-!
# Literal original ports of every selected forest edge

Source: Proposition 7.2, proof part 2. The selected edge's parent child-slot
is exactly an original port of that edge. Any original port of the same
edge belongs to one of the two actual ranked endpoints. Original acyclicity
then makes the port at the parent unique. These facts supply the concrete
port incidences needed by the decorated-forest decoder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

private abbrev graph (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)

/-- All selected original forest bond identities in the original layer. -/
abbrev Proposition72LayerForestEdge (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  {bond : M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) //
    bond ∈ (graph M layer).spanningForestEdges}

/-- The original port at the actual ranked parent of this selected edge. -/
def proposition72ForestParentPort (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (edge : Proposition72LayerForestEdge M layer) : Proposition72LayerPort M layer :=
  ⟨(proposition72LayerForestOrientation M layer).edgeParent edge,
    proposition72LayerForestChildPortEmbedding M layer
      ((proposition72LayerForestOrientation M layer).edgeParent edge) ⟨edge, rfl⟩⟩

/-- The parent-slot port reads exactly the same original raw bond identity. -/
theorem proposition72ForestParentPort_edge (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (edge : Proposition72LayerForestEdge M layer) :
    M.data.incidence.portEdge (proposition72ForestParentPort M layer edge).2.1 = edge.1.1.1 :=
  proposition72LayerForestChildPortEmbedding_decode M layer _ _

/-- The parent port uses exactly the child slot already present in the shape. -/
theorem proposition72ForestParentPort_slot (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (edge : Proposition72LayerForestEdge M layer) :
    proposition72AtomPortEquiv M (proposition72ForestParentPort M layer edge).1.1
        (proposition72ForestParentPort M layer edge).2 =
      proposition72LayerForestChildSlots M layer
        ((proposition72LayerForestOrientation M layer).edgeParent edge) ⟨edge, rfl⟩ :=
  proposition72LayerForestChildSlots_port M layer _ _

/-- Every original port of a selected edge belongs to one of its original
ranked endpoints, independent of the physical top/bottom orientation. -/
theorem proposition72ForestPort_endpoint (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (edge : Proposition72LayerForestEdge M layer)
    (port : Proposition72LayerPort M layer)
    (onEdge : M.data.incidence.portEdge port.2.1 = edge.1.1.1) :
    port.1 = (proposition72LayerForestOrientation M layer).edgeParent edge ∨
      port.1 = (proposition72LayerForestOrientation M layer).edgeChild edge := by
  have portAtom := (M.data.incidence.mem_portsAtAtom port.1.1 port.2.1).mp port.2.2
  have named := M.data.incidence.port_eq_of_portEdge_of_portSide M.wellFormed.linePathWellFormed
    onEdge rfl (M.wellFormed.bondOrientation.portEdge_portOnSide edge.1.1
      (M.data.incidence.portSide port.2.1))
    (M.wellFormed.bondOrientation.portSide_portOnSide edge.1.1
      (M.data.incidence.portSide port.2.1))
  have endpoint : port.1.1 = M.wellFormed.bondOrientation.parentAtom edge.1.1 ∨
      port.1.1 = M.wellFormed.bondOrientation.childAtom edge.1.1 := by
    cases side : M.data.incidence.portSide port.2.1 with
    | bottom =>
      left
      rw [side] at named
      exact portAtom.symm.trans (congrArg M.data.incidence.portAtom named)
    | top =>
      right
      rw [side] at named
      exact portAtom.symm.trans (congrArg M.data.incidence.portAtom named)
  have endpoints := (proposition72LayerForestOrientation M layer).connects edge
  change Sym2.mk _ _ = Sym2.mk _ _ at endpoints
  rcases Sym2.eq_iff.mp endpoints with ordered | swapped
  · rcases endpoint with parent | child
    · exact Or.inl (Subtype.ext (parent.trans (congrArg Subtype.val ordered.1)))
    · exact Or.inr (Subtype.ext (child.trans (congrArg Subtype.val ordered.2)))
  · rcases endpoint with parent | child
    · exact Or.inr (Subtype.ext (parent.trans (congrArg Subtype.val swapped.1)))
    · exact Or.inl (Subtype.ext (child.trans (congrArg Subtype.val swapped.2)))

/-- Any original port of the selected edge at its ranked parent is exactly
the original child-slot port, by proved original port/edge uniqueness. -/
theorem proposition72ForestParentPort_unique (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (edge : Proposition72LayerForestEdge M layer)
    (port : Proposition72LayerPort M layer)
    (atParent : port.1 = (proposition72LayerForestOrientation M layer).edgeParent edge)
    (onEdge : M.data.incidence.portEdge port.2.1 = edge.1.1.1) :
    port = proposition72ForestParentPort M layer edge := by
  rcases port with ⟨atom, port⟩
  dsimp only at atParent
  subst atom
  apply congrArg (fun member : M.data.incidence.portsAtAtom
    ((proposition72LayerForestOrientation M layer).edgeParent edge).1 =>
      (⟨(proposition72LayerForestOrientation M layer).edgeParent edge, member⟩ : Proposition72LayerPort M layer))
  apply M.data.incidence.portEdge_injective_on_portsAtAtom
    M.wellFormed.linePathWellFormed M.wellFormed.parentAcyclic
  exact onEdge.trans (proposition72ForestParentPort_edge M layer edge).symm

end
end Boltzmann.HardSphere
