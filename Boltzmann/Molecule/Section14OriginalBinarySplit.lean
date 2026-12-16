module

public import Boltzmann.Molecule.Section14OriginalChildren
public import Boltzmann.Molecule.Section14TreeTopFreePort

/-!
# Proposition 14.4: the original root and its two descendant sets

The original root's two bottom slots split the actual atom set into two
disjoint child descendant sets plus the root. A missing child contributes
the empty set. The exact k = k1+k2+1 identity is produced from the original
zero-recollision tree, without an assumed binary-tree encoding.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical
noncomputable section

/-- The actual original descendant set below a root branch; an original
bottom end contributes the empty atom set. -/
def section14OriginalChildDescendants (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (slot : Fin 2) : Finset M.data.incidence.Atom :=
  match M.section14OriginalChildAtSlot root presentation slot with
  | none => ∅
  | some child => M.data.incidence.descendantsOf child

private theorem child_mem (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (slot : Fin 2) (atom : M.data.incidence.Atom) :
    atom ∈ M.section14OriginalChildDescendants root presentation slot ↔
      ∃ child, M.section14OriginalChildAtSlot root presentation slot = some child ∧
        atom ∈ M.data.incidence.descendantsOf child := by
  unfold section14OriginalChildDescendants
  cases equation : M.section14OriginalChildAtSlot root presentation slot with
  | none => simp
  | some child => simp

/-- The exact original root/two-child decomposition used in the
recurrence following (14.20), including absent children. Its disjointness
and size identity follow from the actual molecule's zero recollision count. -/
theorem section14_original_binary_root_split (M : LabeledMolecule)
    (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root) :
    let first := M.section14OriginalChildDescendants root presentation 0
    let second := M.section14OriginalChildDescendants root presentation 1
    Disjoint first second ∧
      (Finset.univ : Finset M.data.incidence.Atom) = insert root (first ∪ second) ∧
      M.data.incidence.atomCount = 1 + first.card + second.card := by
  let first := M.section14OriginalChildDescendants root presentation 0
  let second := M.section14OriginalChildDescendants root presentation 1
  have forest := M.data.incidence.section14_descendantTree_forest M.wellFormed.linePathWellFormed root allDescendants rhoZero
  have oneParent : ∀ {child firstParent secondParent : M.data.incidence.Atom},
      M.data.incidence.Parent firstParent child → M.data.incidence.Parent secondParent child → firstParent = secondParent := by
    intro child firstParent secondParent firstRelation secondRelation
    rcases firstRelation with ⟨firstEdge, firstVia⟩
    rcases secondRelation with ⟨secondEdge, secondVia⟩
    have edges := M.data.incidence.section14_tree_parent_bond_unique M.wellFormed.parentAcyclic forest
      root allDescendants firstVia secondVia
    subst secondEdge
    exact (M.wellFormed.bondOrientation.eq_parentAtom_of_parentVia firstVia).trans
      (M.wellFormed.bondOrientation.eq_parentAtom_of_parentVia secondVia).symm
  have childrenDisjoint := ActualRootedDescendantPartition.children_descendants_pairwiseDisjoint
    M.data.incidence M.wellFormed.parentAcyclic oneParent root
  have separated : Disjoint first second := by
    apply Finset.disjoint_left.mpr
    intro atom firstMember secondMember
    obtain ⟨firstChild, firstSlot, firstBelow⟩ := (child_mem M root presentation 0 atom).mp firstMember
    obtain ⟨secondChild, secondSlot, secondBelow⟩ := (child_mem M root presentation 1 atom).mp secondMember
    have different := M.section14_original_child_slots_distinct root allDescendants rhoZero presentation firstSlot secondSlot
    have firstParent := (M.section14_parent_iff_original_child_slot root firstChild presentation).mpr ⟨0, firstSlot⟩
    have secondParent := (M.section14_parent_iff_original_child_slot root secondChild presentation).mpr ⟨1, secondSlot⟩
    have disjoint := childrenDisjoint
      (show firstChild ∈ (↑((Finset.univ : Finset M.data.incidence.Atom).filter (fun child => M.data.incidence.Parent root child)) : Set M.data.incidence.Atom) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, firstParent⟩)
      (show secondChild ∈ (↑((Finset.univ : Finset M.data.incidence.Atom).filter (fun child => M.data.incidence.Parent root child)) : Set M.data.incidence.Atom) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, secondParent⟩) different
    exact Finset.disjoint_left.mp disjoint firstBelow secondBelow
  have eraseEq : (Finset.univ : Finset M.data.incidence.Atom).erase root = first ∪ second := by
    have partition := ActualRootedDescendantPartition.descendants_erase_eq_children_biUnion
      M.data.incidence M.wellFormed.parentAcyclic root
    rw [allDescendants] at partition
    refine partition.trans ?_
    ext atom
    constructor
    · intro member
      obtain ⟨child, childMember, below⟩ := Finset.mem_biUnion.mp member
      obtain ⟨slot, slotMember⟩ := (M.section14_parent_iff_original_child_slot root child presentation).mp
        (Finset.mem_filter.mp childMember).2
      fin_cases slot
      · exact Finset.mem_union_left _ ((child_mem M root presentation 0 atom).mpr ⟨child, slotMember, below⟩)
      · exact Finset.mem_union_right _ ((child_mem M root presentation 1 atom).mpr ⟨child, slotMember, below⟩)
    · intro member
      rcases Finset.mem_union.mp member with left | right
      · obtain ⟨child, slot, below⟩ := (child_mem M root presentation 0 atom).mp left
        exact Finset.mem_biUnion.mpr ⟨child, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (M.section14_parent_iff_original_child_slot root child presentation).mpr ⟨0, slot⟩⟩, below⟩
      · obtain ⟨child, slot, below⟩ := (child_mem M root presentation 1 atom).mp right
        exact Finset.mem_biUnion.mpr ⟨child, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (M.section14_parent_iff_original_child_slot root child presentation).mpr ⟨1, slot⟩⟩, below⟩
  have rootAbsent : root ∉ first ∪ second := by rw [← eraseEq]; exact Finset.notMem_erase _ _
  have reconstruct : (Finset.univ : Finset M.data.incidence.Atom) = insert root (first ∪ second) := by
    rw [← eraseEq]
    exact (Finset.insert_erase (Finset.mem_univ root)).symm
  refine ⟨separated, reconstruct, ?_⟩
  change M.data.incidence.atomCount = 1 + first.card + second.card
  have cardinal := congrArg Finset.card reconstruct
  rw [Finset.card_univ, Identity.card, Finset.card_insert_of_notMem rootAbsent,
    Finset.card_union_of_disjoint separated] at cardinal
  omega

end
end Boltzmann.Molecule.LabeledMolecule
