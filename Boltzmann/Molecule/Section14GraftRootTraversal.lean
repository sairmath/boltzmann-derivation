module

public import Boltzmann.Molecule.Section14GraftTraversal
public import Boltzmann.Molecule.Section14GraftAtomValence

/-! # Proposition 14.4: extend the original root-particle path to the new root -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

/-- The new actual root atom in the graft's nominal carrier. -/
def newRootAtom : (incidence branches kind).Atom := atomEquiv branches (.inl ())

/-- The new actual top edge of the chosen incoming particle. -/
def newTopEdge : (incidence branches kind).Edge := edgeEquiv branches (.inl slot)

private theorem branch_root_bond (branch : Section14TreeBranchClass)
    (atom : (Section14GraftBranch.source branch).Atom) :
    Section14GraftBranch.edgeForm branch (Section14GraftBranch.rootEdge branch) = .bond := by
  cases branch with
  | none => exact atom.val.elim0
  | some branch => obtain ⟨n, treeClass⟩ := branch; simp only [Section14GraftBranch.edgeForm, ite_true]

private theorem rootSerial :
    (incidence branches kind).SerialAt (atomEquiv branches (.inl ()))
      (oldEdge branches kind slot
        (Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot))))
      (edgeEquiv branches (.inl slot)) := by
  simpa only [oldEdge, Equiv.symm_apply_apply] using root_serial branches kind slot

private theorem rootBond (atom : (Section14GraftBranch.source (branches slot)).Atom) :
    (incidence branches kind).edgeForm
      (oldEdge branches kind slot
        (Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot)))) = .bond := by
  simp only [oldEdge, Equiv.symm_apply_apply, edgeForm_read]
  exact branch_root_bond _ atom

/-- Follow the entire original root-particle path and then its incoming
bond to the new root. No original edge or atom is removed. -/
def appendRootWalk {incoming top : (Section14GraftBranch.source (branches slot)).Edge}
    {atom : (Section14GraftBranch.source (branches slot)).Atom}
    (walk : (Section14GraftBranch.source (branches slot)).LineTraversal incoming atom top)
    (atRoot : top = Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot))) :
    (incidence branches kind).LineTraversal (oldEdge branches kind slot incoming)
      (oldAtom branches kind slot atom) (edgeEquiv branches (.inl slot)) := by
  revert atRoot
  induction walk with
  | @finish incoming top atom serial =>
      intro atRoot
      have mapped := old_serial branches kind slot serial
      have root := rootSerial branches kind slot
      have bond := rootBond branches kind slot atom
      rw [← atRoot] at root bond
      exact .step mapped ⟨bond, root.1, mapped.2.1⟩ (.finish root)
  | step serial via rest ih =>
      intro atRoot
      exact .step (old_serial _ _ _ serial) (old_parentVia _ _ _ via) (ih atRoot)

/-- The extended edge list is exactly the original list followed by the
single new top edge. The entering bond retains its original identity. -/
theorem appendRootWalk_edges {incoming top : (Section14GraftBranch.source (branches slot)).Edge}
    {atom : (Section14GraftBranch.source (branches slot)).Atom}
    (walk : (Section14GraftBranch.source (branches slot)).LineTraversal incoming atom top)
    (atRoot : top = Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot))) :
    (appendRootWalk branches kind slot walk atRoot).edges =
      walk.edges.map (oldEdge branches kind slot) ++ [newTopEdge branches kind slot] := by
  revert atRoot
  induction walk with
  | finish => intro atRoot; rfl
  | step serial via rest ih => intro atRoot; exact congrArg (List.cons _) (ih atRoot)

/-- The extended atom list is exactly the original list followed by the
single new root atom. -/
theorem appendRootWalk_atoms {incoming top : (Section14GraftBranch.source (branches slot)).Edge}
    {atom : (Section14GraftBranch.source (branches slot)).Atom}
    (walk : (Section14GraftBranch.source (branches slot)).LineTraversal incoming atom top)
    (atRoot : top = Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot))) :
    (appendRootWalk branches kind slot walk atRoot).atoms =
      walk.atoms.map (oldAtom branches kind slot) ++ [newRootAtom branches kind] := by
  revert atRoot
  induction walk with
  | finish => intro atRoot; rfl
  | step serial via rest ih => intro atRoot; exact congrArg (List.cons _) (ih atRoot)

/-- No edge is repeated after adjoining the new top edge. -/
theorem appendRootWalk_edges_nodup {incoming top : (Section14GraftBranch.source (branches slot)).Edge}
    {atom : (Section14GraftBranch.source (branches slot)).Atom}
    (walk : (Section14GraftBranch.source (branches slot)).LineTraversal incoming atom top)
    (atRoot : top = Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot)))
    (nodup : walk.edges.Nodup) : (appendRootWalk branches kind slot walk atRoot).edges.Nodup := by
  rw [appendRootWalk_edges, List.nodup_append]
  refine ⟨nodup.map (oldEdge_injective branches kind slot), by simp, ?_⟩
  intro first member second last
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
  have equal : second = newTopEdge branches kind slot := List.mem_singleton.mp last
  subst second
  intro same
  have impossible := (edgeEquiv branches).injective same
  cases impossible

/-- No atom is repeated after adjoining the new root. -/
theorem appendRootWalk_atoms_nodup {incoming top : (Section14GraftBranch.source (branches slot)).Edge}
    {atom : (Section14GraftBranch.source (branches slot)).Atom}
    (walk : (Section14GraftBranch.source (branches slot)).LineTraversal incoming atom top)
    (atRoot : top = Section14GraftBranch.sourceEdgeEquiv (branches slot) (Section14GraftBranch.rootEdge (branches slot)))
    (nodup : walk.atoms.Nodup) : (appendRootWalk branches kind slot walk atRoot).atoms.Nodup := by
  rw [appendRootWalk_atoms, List.nodup_append]
  refine ⟨nodup.map (oldAtom_injective branches kind slot), by simp, ?_⟩
  intro first member second last
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
  have equal : second = newRootAtom branches kind := List.mem_singleton.mp last
  subst second
  intro same
  have impossible := (atomEquiv branches).injective same
  cases impossible

end
end Boltzmann.Molecule.Section14Graft
