module

public import Boltzmann.Molecule.OvSegment

/-!
# Actual line traversal transport under local relation preservation

The original finish/step constructors build a genuine target traversal
from total atom and edge maps. Seriality is required only at the actual
recorded transitions. ParentVia preservation is required only for an
actual original parent bond whose edge and endpoint atoms occur in the
original traversal. Both target lists are the exact mapped source lists.

Nodup transport needs injectivity only on the actual listed carriers.
No target path certificate, target well-formedness, endpoint end form,
complete target edge fiber, global carrier equivalence, or cut molecule
is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

variable {M N : RawIncidence} {incoming top : M.Edge} {start : M.Atom}

/-- Transport the actual constructors, using relation preservation only
on the original recorded incidence carriers. -/
noncomputable def mapOfLocalRelations
    (walk : M.LineTraversal incoming start top)
    (atomMap : M.Atom → N.Atom) (edgeMap : M.Edge → N.Edge)
    (serialMap : ∀ lower atom upper,
      (lower, atom, upper) ∈ walk.transitions →
        N.SerialAt (atomMap atom) (edgeMap lower) (edgeMap upper))
    (parentMap : ∀ bond parent child,
      bond ∈ walk.edges → parent ∈ walk.atoms → child ∈ walk.atoms →
        M.ParentVia bond parent child →
          N.ParentVia (edgeMap bond) (atomMap parent) (atomMap child)) :
    N.LineTraversal (edgeMap incoming) (atomMap start) (edgeMap top) := by
  induction walk with
  | @finish incoming top start serial =>
      exact .finish (serialMap incoming start top (by simp))
  | @step incoming bond top child parent serial parentVia rest ih =>
      refine .step (serialMap incoming child bond (by simp))
        (parentMap bond parent child (by simp) (by simp) (by simp) parentVia) ?_
      apply ih
      · intro lower atom upper member
        exact serialMap lower atom upper (by simp [member])
      · intro edge ancestor descendant edgeMem ancestorMem descendantMem originalParent
        exact parentMap edge ancestor descendant (by simp [edgeMem])
          (by simp [ancestorMem]) (by simp [descendantMem]) originalParent

/-- Every target edge is the mapped original edge in the original order,
including both indexed boundary edges. -/
@[simp] theorem mapOfLocalRelations_edges
    (walk : M.LineTraversal incoming start top)
    (atomMap : M.Atom → N.Atom) (edgeMap : M.Edge → N.Edge)
    (serialMap : ∀ lower atom upper,
      (lower, atom, upper) ∈ walk.transitions →
        N.SerialAt (atomMap atom) (edgeMap lower) (edgeMap upper))
    (parentMap : ∀ bond parent child,
      bond ∈ walk.edges → parent ∈ walk.atoms → child ∈ walk.atoms →
        M.ParentVia bond parent child →
          N.ParentVia (edgeMap bond) (atomMap parent) (atomMap child)) :
    (walk.mapOfLocalRelations atomMap edgeMap serialMap parentMap).edges =
      walk.edges.map edgeMap := by
  induction walk with
  | finish => rfl
  | step serial parentVia rest ih =>
      simp only [mapOfLocalRelations, edges, List.map_cons]
      congr 1
      exact ih _ _

/-- Every target atom is the mapped original atom in the original order. -/
@[simp] theorem mapOfLocalRelations_atoms
    (walk : M.LineTraversal incoming start top)
    (atomMap : M.Atom → N.Atom) (edgeMap : M.Edge → N.Edge)
    (serialMap : ∀ lower atom upper,
      (lower, atom, upper) ∈ walk.transitions →
        N.SerialAt (atomMap atom) (edgeMap lower) (edgeMap upper))
    (parentMap : ∀ bond parent child,
      bond ∈ walk.edges → parent ∈ walk.atoms → child ∈ walk.atoms →
        M.ParentVia bond parent child →
          N.ParentVia (edgeMap bond) (atomMap parent) (atomMap child)) :
    (walk.mapOfLocalRelations atomMap edgeMap serialMap parentMap).atoms =
      walk.atoms.map atomMap := by
  induction walk with
  | finish => rfl
  | step serial parentVia rest ih =>
      simp only [mapOfLocalRelations, atoms, List.map_cons]
      congr 1
      exact ih _ _

/-- Actual edge-list nodup only requires injectivity on that original
listed edge carrier; the total map may identify edges outside the walk. -/
theorem mapOfLocalRelations_edges_nodup
    (walk : M.LineTraversal incoming start top)
    (atomMap : M.Atom → N.Atom) (edgeMap : M.Edge → N.Edge)
    (serialMap : ∀ lower atom upper,
      (lower, atom, upper) ∈ walk.transitions →
        N.SerialAt (atomMap atom) (edgeMap lower) (edgeMap upper))
    (parentMap : ∀ bond parent child,
      bond ∈ walk.edges → parent ∈ walk.atoms → child ∈ walk.atoms →
        M.ParentVia bond parent child →
          N.ParentVia (edgeMap bond) (atomMap parent) (atomMap child))
    (nodup : walk.edges.Nodup)
    (injective : Set.InjOn edgeMap {edge | edge ∈ walk.edges}) :
    (walk.mapOfLocalRelations atomMap edgeMap serialMap parentMap).edges.Nodup := by
  rw [mapOfLocalRelations_edges]
  exact List.Nodup.map_on (fun _ firstMem _ secondMem equal =>
    injective firstMem secondMem equal) nodup

/-- Actual atom-list nodup only requires injectivity on that original
listed atom carrier, with no global atom-injectivity requirement. -/
theorem mapOfLocalRelations_atoms_nodup
    (walk : M.LineTraversal incoming start top)
    (atomMap : M.Atom → N.Atom) (edgeMap : M.Edge → N.Edge)
    (serialMap : ∀ lower atom upper,
      (lower, atom, upper) ∈ walk.transitions →
        N.SerialAt (atomMap atom) (edgeMap lower) (edgeMap upper))
    (parentMap : ∀ bond parent child,
      bond ∈ walk.edges → parent ∈ walk.atoms → child ∈ walk.atoms →
        M.ParentVia bond parent child →
          N.ParentVia (edgeMap bond) (atomMap parent) (atomMap child))
    (nodup : walk.atoms.Nodup)
    (injective : Set.InjOn atomMap {atom | atom ∈ walk.atoms}) :
    (walk.mapOfLocalRelations atomMap edgeMap serialMap parentMap).atoms.Nodup := by
  rw [mapOfLocalRelations_atoms]
  exact List.Nodup.map_on (fun _ firstMem _ secondMem equal =>
    injective firstMem secondMem equal) nodup

end Boltzmann.Molecule.RawIncidence.LineTraversal
