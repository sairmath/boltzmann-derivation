module

public import Boltzmann.Molecule.Section14OriginalBranchLines

/-!
# Proposition 14.4: every original child step stays on its particle branch

Both actual owner lines of a descendant atom belong to that original
branch. Hence a step in the other branch cannot change any of its particle
coordinates, including when the original schedules interleave.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical
noncomputable section

/-- Each original descendant's two ordered bottom owners belong to its
actual original particle branch. An absent branch has no such atom. -/
theorem section14_original_branch_owners (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (rootPresentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (slot : Fin 2) (atom : M.data.incidence.Atom)
    (member : atom ∈ M.section14OriginalChildDescendants root rootPresentation slot)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation atom) :
    M.data.incidence.lineOfEdge (M.data.incidence.portEdge presentation.bottomFirst) ∈
        M.section14OriginalBranchLines root rootPresentation slot ∧
      M.data.incidence.lineOfEdge (M.data.incidence.portEdge presentation.bottomSecond) ∈
        M.section14OriginalBranchLines root rootPresentation slot := by
  cases childAt : M.section14OriginalChildAtSlot root rootPresentation slot with
  | none =>
      simp only [section14OriginalChildDescendants, childAt, Finset.notMem_empty] at member
  | some child =>
      simp only [section14OriginalChildDescendants, childAt] at member
      simp only [section14OriginalBranchLines, childAt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨atom, member, ⟨presentation.bottomFirst,
          ((M.data.incidence.mem_bottomPortsAt _ _).mp presentation.bottomFirst_mem).1, rfl⟩⟩,
        ⟨atom, member, ⟨presentation.bottomSecond,
          ((M.data.incidence.mem_bottomPortsAt _ _).mp presentation.bottomSecond_mem).1, rfl⟩⟩⟩

/-- Neither owner of a step in the other original branch can touch a
particle in this branch. Original zero-recollision geometry supplies
the disjointness; it is not an extra coordinate-independence premise. -/
theorem section14_original_other_branch_owners (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (rootPresentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (slot other : Fin 2) (different : slot ≠ other)
    (line : M.data.incidence.Line) (lineMember : line ∈ M.section14OriginalBranchLines root rootPresentation slot)
    (atom : M.data.incidence.Atom)
    (atomMember : atom ∈ M.section14OriginalChildDescendants root rootPresentation other)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation atom) :
    line ≠ M.data.incidence.lineOfEdge (M.data.incidence.portEdge presentation.bottomFirst) ∧
      line ≠ M.data.incidence.lineOfEdge (M.data.incidence.portEdge presentation.bottomSecond) := by
  have separation := M.section14_original_branch_lines_disjoint root allDescendants rhoZero rootPresentation
  have disjoint : Disjoint (M.section14OriginalBranchLines root rootPresentation slot)
      (M.section14OriginalBranchLines root rootPresentation other) := by
    fin_cases slot <;> fin_cases other
    · exact False.elim (different rfl)
    · exact separation
    · exact separation.symm
    · exact False.elim (different rfl)
  have owners := M.section14_original_branch_owners root rootPresentation other atom atomMember presentation
  exact ⟨fun same => Finset.disjoint_left.mp disjoint lineMember (same.symm ▸ owners.1),
    fun same => Finset.disjoint_left.mp disjoint lineMember (same.symm ▸ owners.2)⟩

end
end Boltzmann.Molecule.LabeledMolecule
