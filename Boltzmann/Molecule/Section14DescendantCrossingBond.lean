module

public import Boltzmann.Molecule.Section14TreeRootEdgeForms

/-! # Proposition 14.4: an actual descendant cut has one crossing bond -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom

include tree

/-- The only original bond crossing an actual descendant child is its
entering parent bond. Edge identity, including parallel-edge exclusion,
follows from the original zero-recollision tree. -/
theorem descendant_crossing_bond_eq (parent child : M.data.incidence.Atom)
    (entering edge : M.data.incidence.Edge) (via : M.data.incidence.ParentVia entering parent child)
    (crossing : BondCrossesAtomSubmolecule M.data (M.data.incidence.descendantsOf child) edge) : edge = entering := by
  let bond : M.data.incidence.BondEdge := ⟨edge, crossing.1⟩
  let upper := M.wellFormed.bondOrientation.parentAtom bond
  let lower := M.wellFormed.bondOrientation.childAtom bond
  have actual : M.data.incidence.ParentVia edge upper lower := M.wellFormed.bondOrientation.parentVia_endpoints bond
  obtain ⟨bottom, top, bottomAtom, bottomSide, bottomEdge, topAtom, topSide, topEdge⟩ :=
    M.data.incidence.exists_ports_of_parentVia actual
  have endpoint (port : M.data.incidence.Port) (attached : M.data.incidence.portEdge port = edge) :
      M.data.incidence.portAtom port = upper ∨ M.data.incidence.portAtom port = lower := by
    cases side : M.data.incidence.portSide port with
    | bottom =>
        have same := M.wellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
          (attached.trans bottomEdge.symm) side bottomSide
        exact Or.inl ((congrArg M.data.incidence.portAtom same).trans bottomAtom)
    | top =>
        have same := M.wellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
          (attached.trans topEdge.symm) side topSide
        exact Or.inr ((congrArg M.data.incidence.portAtom same).trans topAtom)
  have upperOutside : upper ∉ M.data.incidence.descendantsOf child := by
    intro inside
    have lowerInside : lower ∈ M.data.incidence.descendantsOf child :=
      (M.data.incidence.mem_descendantsOf child lower).mpr
        (Relation.ReflTransGen.tail ((M.data.incidence.mem_descendantsOf child upper).mp inside) ⟨edge, actual⟩)
    obtain ⟨port, atEdge, outside⟩ := crossing.2.2
    rcases endpoint port ((M.data.incidence.mem_portsOfEdge edge port).mp atEdge) with first | second
    · exact outside (first ▸ inside)
    · exact outside (second ▸ lowerInside)
  have lowerInside : lower ∈ M.data.incidence.descendantsOf child := by
    obtain ⟨port, atEdge, inside⟩ := crossing.2.1
    rcases endpoint port ((M.data.incidence.mem_portsOfEdge edge port).mp atEdge) with first | second
    · exact False.elim (upperOutside (first ▸ inside))
    · exact second ▸ inside
  have forest := M.data.incidence.section14_descendantTree_forest
    M.wellFormed.linePathWellFormed (R) tree.allDescendants tree.rhoZero
  rcases Relation.ReflTransGen.cases_tail ((M.data.incidence.mem_descendantsOf child lower).mp lowerInside) with
    same | ⟨previous, path, step⟩
  · have atChild : M.data.incidence.ParentVia edge upper child := same.symm ▸ actual
    exact M.data.incidence.section14_tree_parent_bond_unique M.wellFormed.parentAcyclic forest
      (R) tree.allDescendants atChild via
  · obtain ⟨lastEdge, lastVia⟩ := step
    have sameEdge := M.data.incidence.section14_tree_parent_bond_unique M.wellFormed.parentAcyclic forest
      (R) tree.allDescendants actual lastVia
    have lastOnEdge : M.data.incidence.ParentVia edge previous lower := sameEdge.symm ▸ lastVia
    have sameParent : previous = upper :=
      (M.wellFormed.bondOrientation.eq_parentAtom_of_parentVia lastOnEdge).trans
        (M.wellFormed.bondOrientation.eq_parentAtom_of_parentVia actual).symm
    exact False.elim (upperOutside (sameParent ▸ (M.data.incidence.mem_descendantsOf child previous).mpr path))

/-- Away from that single entering bond, the actual independent child's
edge form is literally the original form, before the paper root retagging. -/
theorem descendant_edgeForm_of_ne_entering (parent child : M.data.incidence.Atom)
    (entering : M.data.incidence.Edge) (via : M.data.incidence.ParentVia entering parent child)
    (edge : RetainedSubmoleculeEdge M.data (M.data.incidence.descendantsOf child))
    (different : edge.1 ≠ entering) :
    (Section14DescendantSubmolecule.molecule M.data M.wellFormed child).incidence.edgeForm
      (Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child edge) = M.data.incidence.edgeForm edge.1 := by
  have form := Section14DescendantSubmolecule.edgeForm M.data M.wellFormed child edge
  generalize value : (Section14DescendantSubmolecule.molecule M.data M.wellFormed child).incidence.edgeForm
    (Section14DescendantSubmolecule.edgeEquiv M.data M.wellFormed child edge) = edgeForm at form ⊢
  cases form with
  | internalBond internal => exact internal.1.symm
  | crossingBond crossing =>
      exact False.elim (different (tree.descendant_crossing_bond_eq parent child entering edge.1 via crossing))
  | inheritedEnd => rfl

end
end Boltzmann.Molecule.Section14DescendantTree
