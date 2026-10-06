module

public import Boltzmann.Molecule.Section14GraftParentIncidence

/-! # Proposition 14.4: parent acyclicity of the literal original-branch graft -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)

private theorem source_acyclic (branch : Section14TreeBranchClass) :
    (Section14GraftBranch.source branch).ParentAcyclic := by
  cases branch with
  | none => intro atom; exact atom.val.elim0
  | some branch => obtain ⟨n, treeClass⟩ := branch; exact treeClass.out.1.wellFormed.parentAcyclic

private theorem path_from_old {first last : (incidence branches kind).Atom}
    (path : Relation.TransGen (incidence branches kind).Parent first last) :
    ∀ original : (Section14GraftBranch.source (branches slot)).Atom,
      first = oldAtom branches kind slot original →
        ∃ finalAtom : (Section14GraftBranch.source (branches slot)).Atom,
          last = oldAtom branches kind slot finalAtom ∧
            Relation.TransGen (Section14GraftBranch.source (branches slot)).Parent original finalAtom := by
  induction path using Relation.TransGen.trans_induction_on with
  | single step =>
      intro original same
      rw [same] at step
      obtain ⟨child, childEq, originalStep⟩ := parent_from_old branches kind slot original _ step
      exact ⟨child, childEq, Relation.TransGen.single originalStep⟩
  | trans _ _ first last =>
      intro original same
      obtain ⟨middle, middleEq, firstPath⟩ := first original same
      obtain ⟨finalAtom, finalEq, lastPath⟩ := last middle middleEq
      exact ⟨finalAtom, finalEq, firstPath.trans lastPath⟩

/-- The actual root graft has no directed parent cycle. A cycle cannot
enter the new root, and a path starting in either original branch stays
inside that branch as an actual original parent path. -/
theorem parentAcyclic : (incidence branches kind).ParentAcyclic := by
  intro atom cycle
  obtain ⟨atom, rfl⟩ := (atomEquiv branches).surjective atom
  cases atom with
  | inl root =>
      cases root
      cases cycle with
      | single step => exact root_no_parent branches kind _ step
      | tail path step => exact root_no_parent branches kind _ step
  | inr branch =>
      obtain ⟨slot, atom⟩ := branch
      have same : atomEquiv branches (.inr ⟨slot, atom⟩) =
          oldAtom branches kind slot (Section14GraftBranch.sourceAtomEquiv (branches slot) atom) := by
        simp only [oldAtom, Equiv.symm_apply_apply]
      obtain ⟨last, lastEq, originalPath⟩ := path_from_old branches kind slot cycle _ same
      have equal := oldAtom_injective branches kind slot (lastEq.symm.trans same)
      rw [equal] at originalPath
      exact source_acyclic (branches slot) _ originalPath

end
end Boltzmann.Molecule.Section14Graft
