module

public import Boltzmann.Molecule.Section14GraftBranchDescendants

/-! # Proposition 14.4: the actual intrinsic root of an occupied source branch -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14GraftBranch
open Classical
noncomputable section

variable (branch : Section14TreeBranchClass) (occupied : branch ≠ none)

/-- The intrinsic root of the original representative of an occupied branch. -/
def sourceRoot : (source branch).Atom := by
  cases branch with
  | none => exact False.elim (occupied rfl)
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      exact treeClass.out.1.section14RootAtom treeClass.out.2.uniqueRoot treeClass.out.2.connected treeClass.out.2.hasAtom

/-- Its actual incoming edge is incident on its top side. -/
theorem sourceRoot_top : (source branch).EdgeAtAtomOnSide (sourceRoot branch occupied) .top
    (sourceEdgeEquiv branch (rootEdge branch)) := by
  cases branch with
  | none => exact False.elim (occupied rfl)
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      exact (treeClass.out.1.section14RootAtom_spec treeClass.out.2.uniqueRoot treeClass.out.2.connected treeClass.out.2.hasAtom).1

/-- All original branch atoms descend from that actual source root. -/
theorem sourceRoot_descendants : (source branch).descendantsOf (sourceRoot branch occupied) = Finset.univ := by
  cases branch with
  | none => exact False.elim (occupied rfl)
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact treeClass.out.2.allDescendants

include occupied in
/-- The graft changes this original incoming root end into an actual bond. -/
theorem rootEdge_bond : edgeForm branch (rootEdge branch) = .bond := by
  cases branch with
  | none => exact False.elim (occupied rfl)
  | some branch => obtain ⟨n, treeClass⟩ := branch; simp only [edgeForm, ite_true]

end
end Boltzmann.Molecule.Section14GraftBranch

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)
  (occupied : branches slot ≠ none)

/-- The actual root of an occupied original branch, inside the graft. -/
def branchRoot : (incidence branches kind).Atom :=
  oldAtom branches kind slot (Section14GraftBranch.sourceRoot (branches slot) occupied)

/-- The graft's original incoming edge gives the actual parent relation
from its new root to the original branch root. -/
theorem branchRoot_parentVia : (incidence branches kind).ParentVia
    (incomingEdge branches kind slot) (newRootAtom branches kind) (branchRoot branches kind slot occupied) := by
  refine ⟨(edgeForm_read _ _ _).trans (Section14GraftBranch.rootEdge_bond (branches slot) occupied),
    (root_serial branches kind slot).1, ?_⟩
  rw [incomingEdge_old]
  exact old_edgeAt branches kind slot (Section14GraftBranch.sourceRoot_top (branches slot) occupied)

/-- The branch root has exactly the atoms of the original source branch
as descendants, with no root atom or atoms from the other branch. -/
theorem branchRoot_descendants : (incidence branches kind).descendantsOf (branchRoot branches kind slot occupied) =
    (Finset.univ : Finset (Section14GraftBranch.source (branches slot)).Atom).image (oldAtom branches kind slot) := by
  rw [branchRoot, old_descendants_eq, Section14GraftBranch.sourceRoot_descendants]

end
end Boltzmann.Molecule.Section14Graft
