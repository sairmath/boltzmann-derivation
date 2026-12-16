module

public import Boltzmann.Molecule.Section14DescendantPrefixCounts
public import Boltzmann.Molecule.Section14OriginalBranchOwnerPartition

/-!
# Proposition 14.4: complete child prefixes and separation of outside steps

Every child step is before its entering parent. Before the original root,
an original step outside this child is in the other actual particle branch
and cannot change either of this child's coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantSubmolecule
open Classical
noncomputable section

variable (source : MoleculeData) (hWF : source.WellFormed) (child : source.incidence.Atom)
    (original : source.incidence.Definition73AtomLinearization)

/-- Every inherited descendant step is strictly before the original entering parent. -/
theorem inheritedSchedule_before_parent (parent : source.incidence.Atom)
    (related : source.incidence.Parent parent child)
    (index : Fin (molecule source hWF child).incidence.atomCount) :
    inheritedScheduleEmbedding source hWF child original index < original.indexOf parent := by
  let atom := (atomEquiv source hWF child).symm ((inheritedSchedule source hWF child original).atomAt index)
  have before : source.incidence.Precedes atom.1 parent :=
    Relation.TransGen.head' related ((source.incidence.mem_descendantsOf child atom.1).mp atom.2)
  have indices := original.indexOf_lt_of_precedes before
  have reader := inheritedSchedule_read source hWF child original index
  have position := congrArg original.indexOf reader
  rw [original.indexOf_atomAt] at position
  exact position.trans_lt indices

/-- Immediately before the entering parent, the inherited prefix already
contains every atom of the actual child. -/
theorem inheritedPrefixCount_at_parent (parent : source.incidence.Atom)
    (related : source.incidence.Parent parent child) :
    inheritedPrefixCount source hWF child original (original.indexOf parent).val =
      (molecule source hWF child).incidence.atomCount := by
  unfold inheritedPrefixCount
  have all : ∀ index, (inheritedScheduleEmbedding source hWF child original index).val <
      (original.indexOf parent).val := fun index =>
    inheritedSchedule_before_parent source hWF child original parent related index
  simp only [all, Finset.filter_true, Finset.card_fin]

end
end Boltzmann.Molecule.Section14DescendantSubmolecule

namespace Boltzmann.Molecule.LabeledMolecule
open Classical
noncomputable section

/-- Before the original root, a step outside an actual child cannot touch
any particle line of that child. The original root split produces the
other-branch membership, rather than assuming update independence. -/
theorem section14_original_prefix_outside_child (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (rootPresentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (schedule : M.data.incidence.Definition73AtomLinearization)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (child : M.data.incidence.Atom) (related : M.data.incidence.Parent root child)
    (index : Fin M.data.incidence.atomCount) (before : index.val < (schedule.indexOf root).val)
    (outside : schedule.atomAt index ∉ M.data.incidence.descendantsOf child)
    (line : M.data.incidence.Line)
    (meets : M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf child) line) :
    line ≠ M.data.incidence.lineOfEdge (M.data.incidence.portEdge (presentations (schedule.atomAt index)).bottomFirst) ∧
      line ≠ M.data.incidence.lineOfEdge (M.data.incidence.portEdge (presentations (schedule.atomAt index)).bottomSecond) := by
  have notRoot : schedule.atomAt index ≠ root := by
    intro same
    have positions := congrArg (fun atom => (schedule.indexOf atom).val) same
    rw [schedule.indexOf_atomAt] at positions
    omega
  have split := M.section14_original_binary_root_split root allDescendants rhoZero rootPresentation
  have member : schedule.atomAt index ∈ M.section14OriginalChildDescendants root rootPresentation 0 ∪
      M.section14OriginalChildDescendants root rootPresentation 1 := by
    apply (Finset.mem_insert.mp (show schedule.atomAt index ∈ insert root
      (M.section14OriginalChildDescendants root rootPresentation 0 ∪
        M.section14OriginalChildDescendants root rootPresentation 1) by
          rw [← split.2.1]; exact Finset.mem_univ _)).resolve_left notRoot
  obtain ⟨slot, occupied⟩ := (M.section14_parent_iff_original_child_slot root child rootPresentation).mp related
  fin_cases slot
  · change M.section14OriginalChildAtSlot root rootPresentation 0 = some child at occupied
    have notFirst : schedule.atomAt index ∉ M.section14OriginalChildDescendants root rootPresentation 0 := by
      simpa only [section14OriginalChildDescendants, occupied] using outside
    have lineFirst : line ∈ M.section14OriginalBranchLines root rootPresentation 0 := by
      simp only [section14OriginalBranchLines, occupied, Finset.mem_filter, Finset.mem_univ, true_and]
      exact meets
    exact M.section14_original_other_branch_owners root allDescendants rhoZero rootPresentation 0 1 (by decide)
      line lineFirst (schedule.atomAt index) ((Finset.mem_union.mp member).resolve_left notFirst)
      (presentations (schedule.atomAt index))
  · change M.section14OriginalChildAtSlot root rootPresentation 1 = some child at occupied
    have notSecond : schedule.atomAt index ∉ M.section14OriginalChildDescendants root rootPresentation 1 := by
      simpa only [section14OriginalChildDescendants, occupied] using outside
    have lineSecond : line ∈ M.section14OriginalBranchLines root rootPresentation 1 := by
      simp only [section14OriginalBranchLines, occupied, Finset.mem_filter, Finset.mem_univ, true_and]
      exact meets
    exact M.section14_original_other_branch_owners root allDescendants rhoZero rootPresentation 1 0 (by decide)
      line lineSecond (schedule.atomAt index) ((Finset.mem_union.mp member).resolve_right notSecond)
      (presentations (schedule.atomAt index))

end
end Boltzmann.Molecule.LabeledMolecule
