module

public import Boltzmann.Molecule.Section14TreeRootEdgeForms
public import Boltzmann.Molecule.Section14OriginalBranchLines

/-! # Proposition 14.4: original root and child incidence carriers

The two branch edge sets contain actual child edges, or the actual bottom
end for an empty branch. Together with the two root top ends they exhaust
the original edge carrier. Original ports split by their original atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantTree
open Classical
noncomputable section

variable {n : ℕ} {M : LabeledMolecule} (tree : Section14DescendantTree n M)

local notation "R" => M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom
local notation "D" => M.section14OriginalChildDescendants (R) tree.rootPresentation

/-- The original root is absent from either actual child atom carrier. -/
theorem root_not_branch (slot : Fin 2) : (R) ∉ D slot := by
  unfold LabeledMolecule.section14OriginalChildDescendants
  cases occupied : M.section14OriginalChildAtSlot (R) tree.rootPresentation slot with
  | none => exact Finset.notMem_empty _
  | some child =>
      intro member
      have step := (M.section14_parent_iff_original_child_slot (R) child tree.rootPresentation).mpr ⟨slot, occupied⟩
      exact M.wellFormed.parentAcyclic (R)
        (Relation.TransGen.head' step ((M.data.incidence.mem_descendantsOf child (R)).mp member))

/-- All original ports in a branch are precisely the ports based at its
actual descendant atoms. -/
def rootBranchPorts (slot : Fin 2) : Finset M.data.incidence.Port :=
  Finset.univ.filter (fun port => M.data.incidence.portAtom port ∈ D slot)

/-- The root ports and the two child port carriers are disjoint and cover
every original port. -/
theorem root_port_partition :
    Disjoint (tree.rootBranchPorts 0) (tree.rootBranchPorts 1) ∧
      Disjoint (M.data.incidence.portsAtAtom (R)) (tree.rootBranchPorts 0 ∪ tree.rootBranchPorts 1) ∧
      (Finset.univ : Finset M.data.incidence.Port) =
        M.data.incidence.portsAtAtom (R) ∪ (tree.rootBranchPorts 0 ∪ tree.rootBranchPorts 1) := by
  have split := M.section14_original_binary_root_split (R) tree.allDescendants tree.rhoZero tree.rootPresentation
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro port first second
    exact Finset.disjoint_left.mp split.1 (Finset.mem_filter.mp first).2 (Finset.mem_filter.mp second).2
  · intro port rootMember branchMember
    have atRoot := (M.data.incidence.mem_portsAtAtom (R) port).mp rootMember
    rcases Finset.mem_union.mp branchMember with first | second
    · have inside := (Finset.mem_filter.mp first).2
      rw [atRoot] at inside
      exact tree.root_not_branch 0 inside
    · have inside := (Finset.mem_filter.mp second).2
      rw [atRoot] at inside
      exact tree.root_not_branch 1 inside
  · ext port
    constructor
    · intro _
      have member : M.data.incidence.portAtom port ∈ insert (R) (D 0 ∪ D 1) := by
        rw [← split.2.1]
        exact Finset.mem_univ _
      rcases Finset.mem_insert.mp member with atRoot | branch
      · exact Finset.mem_union_left _ ((M.data.incidence.mem_portsAtAtom (R) port).mpr atRoot)
      · apply Finset.mem_union_right
        rcases Finset.mem_union.mp branch with first | second
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, first⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, second⟩)
    · intro _
      exact Finset.mem_univ _

/-- Literal original branch edges, retaining the actual bottom end in the
zero-order case. No synthetic edge is added to the original carrier. -/
def rootBranchEdges (slot : Fin 2) : Finset M.data.incidence.Edge :=
  match M.section14OriginalChildAtSlot (R) tree.rootPresentation slot with
  | none => {(M.data.incidence.portEdge
      (if slot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond))}
  | some child => Finset.univ.filter (EdgeMeetsAtomSubmolecule M.data (M.data.incidence.descendantsOf child))

private theorem branch_edge_owner (slot : Fin 2) {edge : M.data.incidence.Edge}
    (member : edge ∈ tree.rootBranchEdges slot) :
    M.data.incidence.lineOfEdge edge ∈ M.section14OriginalBranchLines (R) tree.rootPresentation slot := by
  cases occupied : M.section14OriginalChildAtSlot (R) tree.rootPresentation slot with
  | none =>
      have equal : edge = M.data.incidence.portEdge
          (if slot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond) := by
        simpa only [rootBranchEdges, occupied, Finset.mem_singleton] using member
      simp only [LabeledMolecule.section14OriginalBranchLines, occupied, Finset.mem_singleton]
      exact congrArg M.data.incidence.lineOfEdge equal
  | some child =>
      have meets : EdgeMeetsAtomSubmolecule M.data (M.data.incidence.descendantsOf child) edge := by
        simpa only [rootBranchEdges, occupied, Finset.mem_filter, Finset.mem_univ, true_and] using member
      obtain ⟨port, atEdge, atChild⟩ := meets
      change M.data.incidence.lineOfEdge edge ∈
        match M.section14OriginalChildAtSlot (R) tree.rootPresentation slot with
        | none => _
        | some child => _
      rw [occupied]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.data.incidence.portAtom port, atChild, ?_⟩
      exact ⟨port, rfl, congrArg M.data.incidence.lineOfEdge atEdge⟩

/-- The two original branch edge carriers are disjoint, even at the root
bonds and in either empty-branch case. -/
theorem root_branch_edges_disjoint : Disjoint (tree.rootBranchEdges 0) (tree.rootBranchEdges 1) := by
  apply Finset.disjoint_left.mpr
  intro edge first second
  exact Finset.disjoint_left.mp
    (M.section14_original_branch_lines_disjoint (R) tree.allDescendants tree.rhoZero tree.rootPresentation)
    (branch_edge_owner tree 0 first) (branch_edge_owner tree 1 second)

private theorem port_in_branch_edge (slot : Fin 2) (port : M.data.incidence.Port)
    (member : M.data.incidence.portAtom port ∈ D slot) :
    M.data.incidence.portEdge port ∈ tree.rootBranchEdges slot := by
  cases occupied : M.section14OriginalChildAtSlot (R) tree.rootPresentation slot with
  | none =>
      simp only [LabeledMolecule.section14OriginalChildDescendants, occupied] at member
      exact False.elim (Finset.notMem_empty _ member)
  | some child =>
      have atChild : M.data.incidence.portAtom port ∈ M.data.incidence.descendantsOf child := by
        simpa only [LabeledMolecule.section14OriginalChildDescendants, occupied] using member
      simp only [rootBranchEdges, occupied, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨port, rfl, atChild⟩

private theorem bottom_in_branch_edge (slot : Fin 2) :
    M.data.incidence.portEdge (if slot = 0 then tree.rootPresentation.bottomFirst else tree.rootPresentation.bottomSecond) ∈
      tree.rootBranchEdges slot := by
  cases occupied : M.section14OriginalChildAtSlot (R) tree.rootPresentation slot with
  | none => simp only [rootBranchEdges, occupied, Finset.mem_singleton]
  | some child =>
      have via := (M.section14OriginalChildAtSlot_some_iff (R) tree.rootPresentation slot child).mp occupied
      obtain ⟨port, member, atEdge⟩ := via.2.2
      simp only [rootBranchEdges, occupied, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨port, atEdge, ?_⟩
      rw [(M.data.incidence.mem_topPortsAt child port).mp member |>.1]
      exact M.data.incidence.self_mem_descendantsOf child

include tree in
private theorem every_edge_has_port (edge : M.data.incidence.Edge) :
    ∃ port : M.data.incidence.Port, M.data.incidence.portEdge port = edge := by
  have atRoot := (M.section14RootAtom_spec tree.uniqueRoot tree.connected tree.hasAtom).1
  let rootEdge := (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine tree.uniqueRoot)).val
  let component := HardSphere.definition57ExactComponentOfLine M (M.section14RootLine tree.uniqueRoot)
  have rootComponent : M.data.incidence.moleculeComponentOfEdge rootEdge = component :=
    M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner M.wellFormed.linePathWellFormed _ _
      (M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _)
  have atomMember : (R) ∈ M.data.incidence.moleculeComponentAtoms component :=
    (M.data.incidence.mem_moleculeComponentAtoms component (R)).mpr ⟨rootEdge, .top, rootComponent, atRoot⟩
  have notEmpty := AtomBearingComponentNoEmpty.edge_ne_empty_of_atom_mem_component M.data.incidence
    M.wellFormed.linePathWellFormed.emptyEndArity component (R) atomMember edge
    ((M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      M.wellFormed.linePathWellFormed _ _ rfl).trans (tree.connected _).symm)
  cases form : M.data.incidence.edgeForm edge with
  | emptyEnd => exact False.elim (notEmpty form)
  | bond =>
      exact ⟨M.wellFormed.bondOrientation.portOnSide ⟨edge, form⟩ .top,
        M.wellFormed.bondOrientation.portEdge_portOnSide ⟨edge, form⟩ .top⟩
  | nonemptyEnd status =>
      obtain ⟨port, member⟩ := Finset.card_pos.mp (show 0 < (M.data.incidence.portsOfEdge edge).card by
        rw [M.wellFormed.linePathWellFormed.nonemptyEndArity edge status form]
        decide)
      exact ⟨port, (M.data.incidence.mem_portsOfEdge edge port).mp member⟩

/-- The actual two top ends and actual two branch edge sets exhaust all
original edges. This includes all bonds, end statuses and leaf cases. -/
theorem root_edge_cover :
    (Finset.univ : Finset M.data.incidence.Edge) =
      {M.data.incidence.portEdge tree.rootPresentation.topFirst,
        M.data.incidence.portEdge tree.rootPresentation.topSecond} ∪
          (tree.rootBranchEdges 0 ∪ tree.rootBranchEdges 1) := by
  apply (Finset.eq_univ_of_forall _).symm
  intro edge
  obtain ⟨port, attached⟩ := every_edge_has_port tree edge
  have partition := tree.root_port_partition
  have member : port ∈ M.data.incidence.portsAtAtom (R) ∪ (tree.rootBranchPorts 0 ∪ tree.rootBranchPorts 1) := by
    rw [← partition.2.2]
    exact Finset.mem_univ _
  rcases Finset.mem_union.mp member with atRoot | atBranch
  · have sides : port ∈ M.data.incidence.topPortsAt (R) ∪ M.data.incidence.bottomPortsAt (R) := by
      rw [M.data.incidence.topPortsAt_union_bottomPortsAt]
      exact atRoot
    rcases Finset.mem_union.mp sides with atTop | atBottom
    · apply Finset.mem_union_left
      rcases tree.rootPresentation.top_exhaustive port atTop with first | second
      · simp only [← attached, first, Finset.mem_insert, Finset.mem_singleton, true_or]
      · simp only [← attached, second, Finset.mem_insert, Finset.mem_singleton, or_true]
    · apply Finset.mem_union_right
      rcases tree.rootPresentation.bottom_exhaustive port atBottom with first | second
      · exact Finset.mem_union_left _ ((attached ▸ first ▸ bottom_in_branch_edge tree 0))
      · exact Finset.mem_union_right _ ((attached ▸ second ▸ bottom_in_branch_edge tree 1))
  · apply Finset.mem_union_right
    rcases Finset.mem_union.mp atBranch with first | second
    · exact Finset.mem_union_left _ (attached ▸ port_in_branch_edge tree 0 port (Finset.mem_filter.mp first).2)
    · exact Finset.mem_union_right _ (attached ▸ port_in_branch_edge tree 1 port (Finset.mem_filter.mp second).2)

end
end Boltzmann.Molecule.Section14DescendantTree
