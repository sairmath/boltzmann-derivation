module

public import Boltzmann.Molecule.Parent
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Actual rooted descendant partition

Locked arXiv:2408.07818v3, printed91, the root decomposition used in
equations(9.86) and(9.91). Immediate children are the literal atoms in
`Finset.univ.filter (M.Parent root)`. Every proper descendant begins with
one such child, and the descendant sets of distinct children are disjoint
under parent acyclicity and the at-most-one-parent property.

The cardinality and descendant-count product therefore split exactly at
the root. Zero, one and two children are covered without separate cases;
no binary cardinality assumption is needed. All carriers are the original
RawIncidence atom carriers, not an encoding or a chosen enumeration.
These finite identities prepare root-coordinate Fubini; no time-volume
identity, projected-domain integral or molecule counting result is claimed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRootedDescendantPartition

open Classical
open scoped BigOperators

noncomputable section

private theorem children_eq_of_descendant
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    {root first second : M.Atom}
    (firstChild : M.Parent root first) (secondChild : M.Parent root second)
    (below : M.IsDescendant first second) : first = second := by
  rcases Relation.ReflTransGen.cases_tail below with equal | ⟨parent, path, step⟩
  · exact equal
  · have sameParent : parent = root := oneParent step firstChild
    subst parent
    exact False.elim (acyclic root (Relation.TransGen.head' secondChild path))

/-- Removing the root leaves exactly the union of its actual immediate
children's descendant sets. This equality itself does not need uniqueness
of parents; acyclicity excludes the root from the union. -/
theorem descendants_erase_eq_children_biUnion
    (M : RawIncidence) (acyclic : M.ParentAcyclic) (root : M.Atom) :
    (M.descendantsOf root).erase root =
      ((Finset.univ : Finset M.Atom).filter fun child => M.Parent root child).biUnion
        M.descendantsOf := by
  classical
  ext atom
  rw [Finset.mem_erase, Finset.mem_biUnion]
  constructor
  · rintro ⟨different, member⟩
    have path : Relation.ReflTransGen M.Parent root atom :=
      (M.mem_descendantsOf root atom).mp member
    rcases Relation.ReflTransGen.cases_head path with equal | ⟨child, step, rest⟩
    · exact False.elim (different equal.symm)
    · exact ⟨child, Finset.mem_filter.mpr ⟨Finset.mem_univ child, step⟩,
        (M.mem_descendantsOf child atom).mpr rest⟩
  · rintro ⟨child, childMember, member⟩
    have step : M.Parent root child := (Finset.mem_filter.mp childMember).2
    have rest : Relation.ReflTransGen M.Parent child atom :=
      (M.mem_descendantsOf child atom).mp member
    refine ⟨?_, (M.mem_descendantsOf root atom).mpr (Relation.ReflTransGen.head step rest)⟩
    intro equal
    subst atom
    exact acyclic root (Relation.TransGen.head' step rest)

/-- Distinct immediate children have disjoint actual descendant sets.
The one-parent condition is used in its original parent-relation form. -/
theorem children_descendants_pairwiseDisjoint
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (root : M.Atom) :
    Set.PairwiseDisjoint
      (↑((Finset.univ : Finset M.Atom).filter fun child => M.Parent root child))
      M.descendantsOf := by
  classical
  have unique : Relator.RightUnique M.Child := by
    intro child first second firstParent secondParent
    exact oneParent firstParent secondParent
  intro first firstMember second secondMember different
  have firstChild : M.Parent root first := (Finset.mem_filter.mp firstMember).2
  have secondChild : M.Parent root second := (Finset.mem_filter.mp secondMember).2
  refine Finset.disjoint_left.mpr ?_
  intro atom firstDescendant secondDescendant
  have firstPath : Relation.ReflTransGen M.Child atom first :=
    Relation.reflTransGen_swap.mpr ((M.mem_descendantsOf first atom).mp firstDescendant)
  have secondPath : Relation.ReflTransGen M.Child atom second :=
    Relation.reflTransGen_swap.mpr ((M.mem_descendantsOf second atom).mp secondDescendant)
  rcases Relation.ReflTransGen.total_of_right_unique unique firstPath secondPath with
    forward | backward
  · exact different (children_eq_of_descendant M acyclic oneParent firstChild secondChild
      (Relation.reflTransGen_swap.mp forward))
  · exact different (children_eq_of_descendant M acyclic oneParent secondChild firstChild
      (Relation.reflTransGen_swap.mp backward)).symm

/-- Exact root/child cardinality decomposition, including leaves and unary
branches without deleting or replacing their actual atom carriers. -/
theorem descendant_count_eq_one_add_child_counts
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (root : M.Atom) :
    (M.descendantsOf root).card =
      1 + ∑ child ∈ (Finset.univ : Finset M.Atom).filter (fun child => M.Parent root child),
        (M.descendantsOf child).card := by
  classical
  calc
    (M.descendantsOf root).card = ((M.descendantsOf root).erase root).card + 1 :=
      (Finset.card_erase_add_one (M.self_mem_descendantsOf root)).symm
    _ = (∑ child ∈ (Finset.univ : Finset M.Atom).filter (fun child => M.Parent root child),
        (M.descendantsOf child).card) + 1 := by
      rw [descendants_erase_eq_children_biUnion M acyclic root,
        Finset.card_biUnion (children_descendants_pairwiseDisjoint M acyclic oneParent root)]
    _ = _ := Nat.add_comm _ _

/-- The exact descendant-count denominator product splits into the root
count and the products over the actual child subtrees, as in(9.86). -/
theorem descendant_count_product_eq_root_mul_children
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (root : M.Atom) :
    (∏ atom ∈ M.descendantsOf root, (M.descendantsOf atom).card) =
      (M.descendantsOf root).card *
        ∏ child ∈ (Finset.univ : Finset M.Atom).filter (fun child => M.Parent root child),
          ∏ atom ∈ M.descendantsOf child, (M.descendantsOf atom).card := by
  classical
  calc
    (∏ atom ∈ M.descendantsOf root, (M.descendantsOf atom).card) =
        (M.descendantsOf root).card *
          ∏ atom ∈ (M.descendantsOf root).erase root, (M.descendantsOf atom).card :=
      (Finset.mul_prod_erase (M.descendantsOf root)
        (fun atom => (M.descendantsOf atom).card) (M.self_mem_descendantsOf root)).symm
    _ = _ := by
      rw [descendants_erase_eq_children_biUnion M acyclic root,
        Finset.prod_biUnion (children_descendants_pairwiseDisjoint M acyclic oneParent root)]

end

end Boltzmann.Molecule.ActualRootedDescendantPartition
