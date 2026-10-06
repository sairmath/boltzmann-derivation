module

public import Boltzmann.Molecule.Section14GraftSourceEmbedding

/-! # Proposition 14.4: retain the complete original branch traversals -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

/-- Map an entire original branch traversal using its actual retained
edges, atoms, serial incidences and original parent bonds. -/
def mapWalk {incoming top : (Section14GraftBranch.source (branches slot)).Edge}
    {atom : (Section14GraftBranch.source (branches slot)).Atom}
    (walk : (Section14GraftBranch.source (branches slot)).LineTraversal incoming atom top) :
    (incidence branches kind).LineTraversal (oldEdge branches kind slot incoming)
      (oldAtom branches kind slot atom) (oldEdge branches kind slot top) := by
  induction walk with
  | finish serial => exact .finish (old_serial _ _ _ serial)
  | step serial via rest ih => exact .step (old_serial _ _ _ serial) (old_parentVia _ _ _ via) ih

/-- The complete original ordered edge list is retained, with no deletion
or duplication of the incoming end. -/
theorem mapWalk_edges {incoming top : (Section14GraftBranch.source (branches slot)).Edge}
    {atom : (Section14GraftBranch.source (branches slot)).Atom}
    (walk : (Section14GraftBranch.source (branches slot)).LineTraversal incoming atom top) :
    (mapWalk branches kind slot walk).edges = walk.edges.map (oldEdge branches kind slot) := by
  induction walk with
  | finish => rfl
  | step serial via rest ih => exact congrArg (List.cons _) ih

/-- The complete original ordered atom list is retained. -/
theorem mapWalk_atoms {incoming top : (Section14GraftBranch.source (branches slot)).Edge}
    {atom : (Section14GraftBranch.source (branches slot)).Atom}
    (walk : (Section14GraftBranch.source (branches slot)).LineTraversal incoming atom top) :
    (mapWalk branches kind slot walk).atoms = walk.atoms.map (oldAtom branches kind slot) := by
  induction walk with
  | finish => rfl
  | step serial via rest ih => exact congrArg (List.cons _) ih

/-- Original edge simplicity survives the actual branch injection. -/
theorem mapWalk_edges_nodup {incoming top : (Section14GraftBranch.source (branches slot)).Edge}
    {atom : (Section14GraftBranch.source (branches slot)).Atom}
    (walk : (Section14GraftBranch.source (branches slot)).LineTraversal incoming atom top)
    (nodup : walk.edges.Nodup) : (mapWalk branches kind slot walk).edges.Nodup := by
  rw [mapWalk_edges]
  exact nodup.map (oldEdge_injective branches kind slot)

/-- Original atom simplicity survives the actual branch injection. -/
theorem mapWalk_atoms_nodup {incoming top : (Section14GraftBranch.source (branches slot)).Edge}
    {atom : (Section14GraftBranch.source (branches slot)).Atom}
    (walk : (Section14GraftBranch.source (branches slot)).LineTraversal incoming atom top)
    (nodup : walk.atoms.Nodup) : (mapWalk branches kind slot walk).atoms.Nodup := by
  rw [mapWalk_atoms]
  exact nodup.map (oldAtom_injective branches kind slot)

end
end Boltzmann.Molecule.Section14Graft
