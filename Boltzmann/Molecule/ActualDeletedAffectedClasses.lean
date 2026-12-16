module

public import Boltzmann.Molecule.ActualNormalOJointStep
public import Boltzmann.Molecule.ActualDeletedCutAtomPortEquiv

/-!
# Actual affected classes after deleting an unselected O atom

Cut classification must use the surviving incident atoms, not an assumed
invariance of affected classes. The target's actual OriginalClassAffected
predicate is equivalent to selected and unselected RETAINED witnesses in
the same original maximal class. When the site is unselected, the selected
witness is automatically retained; the unselected witness must still be
different from the site. Thus disappearance of the sole unselected witness
is represented explicitly rather than excluded by an alignment hypothesis.

This supplies the class split in the actual free-output carrier comparison
for Definition 8.12 / P8.14. It proves no contact-measure or native-word law.
All maximal classes, including isolated empty ones, stay in the carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedAffectedClasses

open Classical ActualNormalOJointStep ActualDeletedCutAtomPortEquiv
open RawIncidence.OvSegment.AffectedSegmentPorts

noncomputable section

private theorem canonical_incidence_iff {M : RawIncidence}
    (path : M.LinePathWellFormed) (segment : M.CSkeletonEdge) (atom : M.Atom) :
    atom ∈ M.segmentAtoms (canonicalOriginalSegment path segment).firstEdge ↔
      M.CSkeletonEdgeIncidentAt segment atom := by
  have firstMember : (canonicalOriginalSegment path segment).firstEdge ∈ segment.val := by
    rw [← canonicalOriginalSegment_edges path segment]
    exact List.mem_toFinset.mpr (canonicalOriginalSegment path segment).firstEdge_mem
  constructor
  · intro member
    obtain ⟨port, based, same⟩ := (M.mem_segmentAtoms _ _).mp member
    refine ⟨M.portSide port, M.portEdge port, ?_, ?_⟩
    · have canonical := M.eq_maximalOvSegmentOf_of_mem segment firstMember
      rw [canonical]
      exact (M.mem_maximalOvSegmentEdges _ _).mpr same
    · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, based, rfl, rfl⟩
  · rintro ⟨side, edge, member, incident⟩
    obtain ⟨port, based, _portSide, portEdge⟩ :=
      (M.edgeAtAtomOnSide_iff _ _ _).mp incident
    refine (M.mem_segmentAtoms _ _).mpr ⟨port, based, ?_⟩
    rw [portEdge]
    exact M.sameMaximalOvSegment_of_mem_maximalOvSegment segment firstMember member

private theorem retained_segment_member_iff {source target : MoleculeData}
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge)
    (atom : RetainedODeletionAtom deletion.site) :
    deletion.atomEquiv atom ∈ target.incidence.segmentAtoms
      (canonicalOriginalSegment deletion.targetWellFormed.linePathWellFormed
        (deletion.cSkeletonEdgeEquiv segment)).firstEdge ↔
    atom.val ∈ source.incidence.segmentAtoms
      (canonicalOriginalSegment deletion.sourceWellFormed.linePathWellFormed segment).firstEdge := by
  rw [canonical_incidence_iff, canonical_incidence_iff]
  exact exists_congr fun side =>
    retained_class_incidence_onSide_iff deletion segment atom side

/-- Exact target affectedness uses both kinds of retained witnesses on the
actual original class; neither affectedness nor root ownership is assumed. -/
theorem target_affected_iff_retained_witnesses {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (segment : source.incidence.CSkeletonEdge) :
    OriginalClassAffected deletion.targetWellFormed.linePathWellFormed
      (targetSelection deletion selection) (deletion.cSkeletonEdgeEquiv segment) ↔
    (∃ atom : RetainedODeletionAtom deletion.site,
      atom.val ∈ source.incidence.segmentAtoms
        (canonicalOriginalSegment deletion.sourceWellFormed.linePathWellFormed segment).firstEdge ∧
      atom.val ∈ selection) ∧
    (∃ atom : RetainedODeletionAtom deletion.site,
      atom.val ∈ source.incidence.segmentAtoms
        (canonicalOriginalSegment deletion.sourceWellFormed.linePathWellFormed segment).firstEdge ∧
      atom.val ∉ selection) := by
  have selected (atom : target.incidence.Atom) :
      atom ∈ targetSelection deletion selection ↔
        (deletion.atomEquiv.symm atom).val ∈ selection := by
    simp only [targetSelection, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨first, firstMember, firstSelected⟩, ⟨second, secondMember, secondUnselected⟩⟩
    refine ⟨⟨deletion.atomEquiv.symm first, ?_, (selected first).mp firstSelected⟩,
      ⟨deletion.atomEquiv.symm second, ?_, fun h => secondUnselected ((selected second).mpr h)⟩⟩
    · apply (retained_segment_member_iff deletion segment (deletion.atomEquiv.symm first)).mp
      simpa only [Equiv.apply_symm_apply] using firstMember
    · apply (retained_segment_member_iff deletion segment (deletion.atomEquiv.symm second)).mp
      simpa only [Equiv.apply_symm_apply] using secondMember
  · rintro ⟨⟨first, firstMember, firstSelected⟩, ⟨second, secondMember, secondUnselected⟩⟩
    refine ⟨⟨deletion.atomEquiv first,
        (retained_segment_member_iff deletion segment first).mpr firstMember, ?_⟩,
      ⟨deletion.atomEquiv second,
        (retained_segment_member_iff deletion segment second).mpr secondMember, ?_⟩⟩
    · apply (selected _).mpr
      simpa only [Equiv.symm_apply_apply] using firstSelected
    · intro h
      apply secondUnselected
      simpa only [Equiv.symm_apply_apply] using (selected _).mp h

/-- In the actual free-output branch the site is unselected, so only the
unselected witness can disappear. The sole-unselected-site case is kept
explicitly, not ruled out by a stronger cut assumption. -/
theorem target_affected_iff_of_site_not_selected {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (notSelected : deletion.site.atom ∉ selection)
    (segment : source.incidence.CSkeletonEdge) :
    OriginalClassAffected deletion.targetWellFormed.linePathWellFormed
      (targetSelection deletion selection) (deletion.cSkeletonEdgeEquiv segment) ↔
    (∃ atom ∈ source.incidence.segmentAtoms
      (canonicalOriginalSegment deletion.sourceWellFormed.linePathWellFormed segment).firstEdge,
      atom ∈ selection) ∧
    (∃ atom ∈ source.incidence.segmentAtoms
      (canonicalOriginalSegment deletion.sourceWellFormed.linePathWellFormed segment).firstEdge,
      atom ∉ selection ∧ atom ≠ deletion.site.atom) := by
  rw [target_affected_iff_retained_witnesses]
  constructor
  · rintro ⟨⟨first, firstMember, firstSelected⟩, ⟨second, secondMember, secondUnselected⟩⟩
    exact ⟨⟨first.val, firstMember, firstSelected⟩,
      ⟨second.val, secondMember, secondUnselected, second.property⟩⟩
  · rintro ⟨⟨first, firstMember, firstSelected⟩,
      ⟨second, secondMember, secondUnselected, retained⟩⟩
    have firstRetained : first ≠ deletion.site.atom := by
      intro same
      exact notSelected (same ▸ firstSelected)
    exact ⟨⟨⟨first, firstRetained⟩, firstMember, firstSelected⟩,
      ⟨⟨second, retained⟩, secondMember, secondUnselected⟩⟩

end

end Boltzmann.Molecule.ActualDeletedAffectedClasses
