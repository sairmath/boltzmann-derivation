module

public import Boltzmann.Molecule.Section14GraftRootPresentation

/-! # Proposition 14.4: exact original descendant sets inside a graft -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

private theorem path_from_old {first last : (incidence branches kind).Atom}
    (path : Relation.ReflTransGen (incidence branches kind).Parent first last) :
    ∀ original : (Section14GraftBranch.source (branches slot)).Atom,
      first = oldAtom branches kind slot original →
        ∃ finalAtom : (Section14GraftBranch.source (branches slot)).Atom,
          last = oldAtom branches kind slot finalAtom ∧
            Relation.ReflTransGen (Section14GraftBranch.source (branches slot)).Parent original finalAtom := by
  induction path with
  | refl => intro original same; exact ⟨original, same, .refl⟩
  | tail path step ih =>
      intro original same
      obtain ⟨middle, middleEq, firstPath⟩ := ih original same
      rw [middleEq] at step
      obtain ⟨finalAtom, finalEq, lastStep⟩ := parent_from_old branches kind slot middle _ step
      exact ⟨finalAtom, finalEq, firstPath.tail lastStep⟩

/-- The original parent paths embed literally inside their original branch. -/
theorem old_descendant_map {first last : (Section14GraftBranch.source (branches slot)).Atom}
    (path : (Section14GraftBranch.source (branches slot)).IsDescendant last first) :
    (incidence branches kind).IsDescendant (oldAtom branches kind slot last) (oldAtom branches kind slot first) := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail path step ih =>
      obtain ⟨edge, via⟩ := step
      exact ih.tail ⟨oldEdge branches kind slot edge, old_parentVia branches kind slot via⟩

/-- Descendants of an original atom stay in the same original branch;
the actual graft descendant set is exactly the image of the source set. -/
theorem old_descendants_eq (root : (Section14GraftBranch.source (branches slot)).Atom) :
    (incidence branches kind).descendantsOf (oldAtom branches kind slot root) =
      ((Section14GraftBranch.source (branches slot)).descendantsOf root).image (oldAtom branches kind slot) := by
  ext atom
  constructor
  · intro member
    obtain ⟨original, equal, path⟩ := path_from_old branches kind slot
      (((incidence branches kind).mem_descendantsOf _ _).mp member) root rfl
    exact Finset.mem_image.mpr ⟨original,
      ((Section14GraftBranch.source (branches slot)).mem_descendantsOf _ _).mpr path, equal.symm⟩
  · intro member
    obtain ⟨original, below, rfl⟩ := Finset.mem_image.mp member
    exact ((incidence branches kind).mem_descendantsOf _ _).mpr
      (old_descendant_map branches kind slot
        (((Section14GraftBranch.source (branches slot)).mem_descendantsOf _ _).mp below))

end
end Boltzmann.Molecule.Section14Graft
