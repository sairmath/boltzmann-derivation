module

public import Boltzmann.Molecule.Section14GraftParentIncidence

/-! # Proposition 14.4: every actual graft atom descends from the new root -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

private theorem source_root_ancestor (branch : Section14TreeBranchClass)
    (atom : (Section14GraftBranch.source branch).Atom) :
    ∃ root : (Section14GraftBranch.source branch).Atom,
      (Section14GraftBranch.source branch).EdgeAtAtomOnSide root .top
        (Section14GraftBranch.sourceEdgeEquiv branch (Section14GraftBranch.rootEdge branch)) ∧
      (Section14GraftBranch.source branch).IsDescendant atom root := by
  cases branch with
  | none => exact atom.val.elim0
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      refine ⟨treeClass.out.1.section14RootAtom treeClass.out.2.uniqueRoot treeClass.out.2.connected treeClass.out.2.hasAtom,
        (treeClass.out.1.section14RootAtom_spec treeClass.out.2.uniqueRoot treeClass.out.2.connected treeClass.out.2.hasAtom).1, ?_⟩
      apply (treeClass.out.1.data.incidence.mem_descendantsOf _ atom).mp
      rw [treeClass.out.2.allDescendants]
      exact Finset.mem_univ _

private theorem branch_root_bond (branch : Section14TreeBranchClass)
    (atom : (Section14GraftBranch.source branch).Atom) :
    Section14GraftBranch.edgeForm branch (Section14GraftBranch.rootEdge branch) = .bond := by
  cases branch with
  | none => exact atom.val.elim0
  | some branch => obtain ⟨n, treeClass⟩ := branch; simp only [Section14GraftBranch.edgeForm, ite_true]

private theorem parentPath_map {first last : (Section14GraftBranch.source (branches slot)).Atom}
    (path : Relation.ReflTransGen (Section14GraftBranch.source (branches slot)).Parent first last) :
    Relation.ReflTransGen (incidence branches kind).Parent
      (oldAtom branches kind slot first) (oldAtom branches kind slot last) := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail path step ih =>
      obtain ⟨edge, via⟩ := step
      exact ih.tail ⟨oldEdge branches kind slot edge, old_parentVia branches kind slot via⟩

private theorem old_descends (atom : (Section14GraftBranch.source (branches slot)).Atom) :
    (incidence branches kind).IsDescendant (oldAtom branches kind slot atom) (newRootAtom branches kind) := by
  obtain ⟨root, atTop, ancestor⟩ := source_root_ancestor (branches slot) atom
  have bond : (incidence branches kind).edgeForm (incomingEdge branches kind slot) = .bond :=
    (edgeForm_read _ _ _).trans (branch_root_bond (branches slot) root)
  have atRoot : (incidence branches kind).EdgeAtAtomOnSide (newRootAtom branches kind) .bottom
      (incomingEdge branches kind slot) := (root_serial branches kind slot).1
  have atChild : (incidence branches kind).EdgeAtAtomOnSide (oldAtom branches kind slot root) .top
      (incomingEdge branches kind slot) := by
    rw [incomingEdge_old]
    exact old_edgeAt branches kind slot atTop
  exact Relation.ReflTransGen.head ⟨incomingEdge branches kind slot, bond, atRoot, atChild⟩
    (parentPath_map branches kind slot ancestor)

/-- Every original atom of either branch and the new root itself belongs
to the actual descendant set of the new root. -/
theorem allDescendants : (incidence branches kind).descendantsOf (newRootAtom branches kind) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro atom
  obtain ⟨atom, rfl⟩ := (atomEquiv branches).surjective atom
  cases atom with
  | inl root => cases root; exact (incidence branches kind).self_mem_descendantsOf _
  | inr branch =>
      obtain ⟨slot, atom⟩ := branch
      apply (RawIncidence.mem_descendantsOf _ _ _).mpr
      have path := old_descends branches kind slot (Section14GraftBranch.sourceAtomEquiv (branches slot) atom)
      simpa only [oldAtom, Equiv.symm_apply_apply] using path

end
end Boltzmann.Molecule.Section14Graft
