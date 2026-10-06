module

public import Boltzmann.Molecule.Section14OriginalBranchLines

/-!
# Proposition 14.4: complete original particle and bottom-input partition

Each actual child branch has k_i+1 original particle lines, including the
one-line leaf when no child is present. The disjoint branches exhaust the
original connected tree's k+1 particle lines. The complete original bottom
input product therefore splits into the two branch products exactly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical
open scoped BigOperators
noncomputable section

variable (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)

include allDescendants rhoZero

/-- Every actual branch contains one more particle line than its original
atoms; an absent child has zero atoms and one original particle line. -/
theorem section14_original_branch_line_card (slot : Fin 2) :
    (M.section14OriginalBranchLines root presentation slot).card =
      (M.section14OriginalChildDescendants root presentation slot).card + 1 := by
  cases childAt : M.section14OriginalChildAtSlot root presentation slot with
  | none => simp only [section14OriginalBranchLines, section14OriginalChildDescendants,
      childAt, Finset.card_singleton, Finset.card_empty, zero_add]
  | some child =>
      have particleCount := Section14DescendantSubmolecule.lineCount M.data M.wellFormed child
        root allDescendants rhoZero
      have exactCarrier := Fintype.card_congr
        (Section14DescendantSubmolecule.lineEquiv M.data M.wellFormed child)
      have count : (Finset.univ.filter
          (M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf child))).card =
          (Section14DescendantSubmolecule.molecule M.data M.wellFormed child).incidence.lineCount := by
        simpa only [Fintype.card_subtype, Identity.card] using exactCarrier
      simpa only [section14OriginalBranchLines, section14OriginalChildDescendants, childAt] using
        count.trans particleCount

/-- The two original particle branches exhaust the complete connected tree.
No surviving or missing particle is inferred merely from the atom split. -/
theorem section14_original_particle_partition
    (connected : ∀ first second : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M first =
        HardSphere.definition57ExactComponentOfLine M second) :
    Disjoint (M.section14OriginalBranchLines root presentation 0)
        (M.section14OriginalBranchLines root presentation 1) ∧
      (Finset.univ : Finset M.data.incidence.Line) =
        M.section14OriginalBranchLines root presentation 0 ∪
          M.section14OriginalBranchLines root presentation 1 := by
  have disjoint := M.section14_original_branch_lines_disjoint root allDescendants rhoZero presentation
  refine ⟨disjoint, ?_⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, Identity.card, Finset.card_union_of_disjoint disjoint,
    M.section14_original_branch_line_card root allDescendants rhoZero presentation 0,
    M.section14_original_branch_line_card root allDescendants rhoZero presentation 1]
  have atoms := (M.section14_original_binary_root_split root allDescendants rhoZero presentation).2.2
  have particles := section14_tree_particle_count M
    (M.data.incidence.lineOfEdge (M.data.incidence.portEdge presentation.bottomFirst))
    (connected _) rhoZero
  omega

/-- The complete original bottom-end product splits exactly over the
two disjoint original particle branches, including the leaf input factors. -/
theorem section14_original_bottom_product_split
    (connected : ∀ first second : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M first =
        HardSphere.definition57ExactComponentOfLine M second)
    {A : Type*} [CommMonoid A] (input : M.data.incidence.BottomEnd → A) :
    (∏ edge : M.data.incidence.BottomEnd, input edge) =
      (∏ line ∈ M.section14OriginalBranchLines root presentation 0,
        input (M.wellFormed.lineEndWellFormed.bottomEndOf line)) *
      (∏ line ∈ M.section14OriginalBranchLines root presentation 1,
        input (M.wellFormed.lineEndWellFormed.bottomEndOf line)) := by
  have partition := M.section14_original_particle_partition root allDescendants rhoZero presentation connected
  have reindex : (∏ line : M.data.incidence.Line, input (M.wellFormed.lineEndWellFormed.bottomEndOf line)) =
      ∏ edge : M.data.incidence.BottomEnd, input edge :=
    Fintype.prod_equiv M.wellFormed.lineEndWellFormed.lineEquivBottomEnd _ _ (fun _ => rfl)
  rw [← reindex, ← Finset.prod_union partition.1, ← partition.2]

end
end Boltzmann.Molecule.LabeledMolecule
