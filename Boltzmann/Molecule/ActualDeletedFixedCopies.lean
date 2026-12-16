module

public import Boltzmann.Molecule.ActualDeletedAffectedClasses
public import Boltzmann.Molecule.Definition812GeneralCutFixedCarrier

/-!
# Actual new fixed copies retained through original O deletion

The existing general-cut fixed-edge decomposition has an inherited summand
and an affected-class/local-copy summand. This file compares only the latter.
Its local FixedCopy type contains EVERY unselected original atom index,
including both endpoint indices; it is not the internal simple-pair carrier.

For a certified deletion at an unselected original site, target new copies
are exactly source new copies whose literal original atom is retained.
The selected witness survives because the site is unselected; each retained
copy supplies the other witness needed for actual target affectedness.
If the deleted site was the sole unselected witness, no retained source copy
remains in that class, and the target class is correctly unaffected.

Both original class and atom decoders are explicit. Inherited fixed edges
remain the independent old summand. No phase anchor, first-owner, fixed-end
deletion, contact/source equality or native-word law is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedFixedCopies

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutFixedData
open GeneralCutRaw GeneralCutLinePath
open ActualNormalOJointStep ActualDeletedCutAtomPortEquiv ActualDeletedAffectedClasses

noncomputable section

/-- Precisely the NEW summand of the existing GeneralCutFixedBlocks.
The inherited Definition73FixedEdge summand is not included. -/
abbrev NewFixedCopies (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) :=
  Σ edgeClass : AffectedOriginalClass wf.linePathWellFormed selection,
    AffectedFixedCopy wf.linePathWellFormed wf.parentAcyclic selection edgeClass

private abbrev UnselectedAtom (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection) :=
  {atom : OriginalAtom (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) //
    atom.val ∉ selection}

private def copyAtomEquiv (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection) :
    AffectedFixedCopy wf.linePathWellFormed wf.parentAcyclic selection edgeClass ≃
      UnselectedAtom data wf selection edgeClass :=
  (atomBondCountIndexEquiv wf.linePathWellFormed wf.parentAcyclic
    (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)
    (canonicalOriginalSegment_isMaximal wf.linePathWellFormed edgeClass.val)
    (affectedClass_atoms_nonempty wf.linePathWellFormed selection edgeClass)).subtypeEquiv
      (fun index => not_congr (mem_originalSelectedIndices wf.linePathWellFormed
        wf.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
        (affectedClass_atoms_nonempty _ _ edgeClass) selection index))

/-- The actual original atom of the existing local fixed-copy index. -/
def copyOriginalAtom (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (copy : NewFixedCopies data wf selection) :
    data.incidence.Atom :=
  (copyAtomEquiv data wf selection copy.1 copy.2).val.val

private theorem copyOriginalAtom_symm (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (edgeClass : AffectedOriginalClass wf.linePathWellFormed selection)
    (atom : UnselectedAtom data wf selection edgeClass) :
    copyOriginalAtom data wf selection
        ⟨edgeClass, (copyAtomEquiv data wf selection edgeClass).symm atom⟩ = atom.val.val :=
  congrArg (fun atom : UnselectedAtom data wf selection edgeClass => atom.val.val)
    ((copyAtomEquiv data wf selection edgeClass).apply_symm_apply atom)

private theorem copy_ext (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (first second : NewFixedCopies data wf selection)
    (classes : first.1.val = second.1.val)
    (atoms : copyOriginalAtom data wf selection first =
      copyOriginalAtom data wf selection second) : first = second := by
  rcases first with ⟨firstClass, first⟩
  rcases second with ⟨secondClass, second⟩
  have sameClass : firstClass = secondClass := Subtype.ext classes
  subst secondClass
  apply congrArg (Sigma.mk firstClass)
  apply (copyAtomEquiv data wf selection firstClass).injective
  apply Subtype.ext
  apply Subtype.ext
  exact atoms

/-- The actual fixed edge named by this existing new-copy summand. -/
def newFixedEdge (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (copy : NewFixedCopies data wf selection) :
    Definition73FixedEdge
      (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection) :=
  (generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection).symm
    (Sum.inr copy)

/-- Its actual fixed-carrier decoder returns the same new class/copy,
never an inherited fixed-edge identity. -/
theorem newFixedEdge_decode (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (copy : NewFixedCopies data wf selection) :
    generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection
      (newFixedEdge data wf selection copy) = Sum.inr copy :=
  (generalCutFixedEdgeEquiv wf.linePathWellFormed wf.parentAcyclic selection).apply_symm_apply _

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
    · rw [M.eq_maximalOvSegmentOf_of_mem segment firstMember]
      exact (M.mem_maximalOvSegmentEdges _ _).mpr same
    · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, based, rfl, rfl⟩
  · rintro ⟨side, edge, member, incident⟩
    obtain ⟨port, based, _portSide, portEdge⟩ :=
      (M.edgeAtAtomOnSide_iff _ _ _).mp incident
    refine (M.mem_segmentAtoms _ _).mpr ⟨port, based, ?_⟩
    rw [portEdge]
    exact M.sameMaximalOvSegment_of_mem_maximalOvSegment segment firstMember member

private theorem retained_member_iff {source target : MoleculeData}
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

private theorem selected_map_iff {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (atom : RetainedODeletionAtom deletion.site) :
    deletion.atomEquiv atom ∈ targetSelection deletion selection ↔ atom.val ∈ selection := by
  simp only [targetSelection, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.symm_apply_apply]

private def deletedCopy {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (notSelected : deletion.site.atom ∉ selection)
    (copy : {copy : NewFixedCopies source deletion.sourceWellFormed selection //
      copyOriginalAtom source deletion.sourceWellFormed selection copy ≠ deletion.site.atom}) :
    NewFixedCopies target deletion.targetWellFormed (targetSelection deletion selection) := by
  let atom := copyAtomEquiv source deletion.sourceWellFormed selection copy.val.1 copy.val.2
  let retained : RetainedODeletionAtom deletion.site := ⟨atom.val.val, copy.property⟩
  have affected := (target_affected_iff_of_site_not_selected deletion selection
    notSelected copy.val.1.val).mpr
      ⟨copy.val.1.property.1, ⟨atom.val.val, atom.val.property, atom.property, copy.property⟩⟩
  let targetClass : AffectedOriginalClass deletion.targetWellFormed.linePathWellFormed
      (targetSelection deletion selection) := ⟨deletion.cSkeletonEdgeEquiv copy.val.1.val, affected⟩
  exact ⟨targetClass, (copyAtomEquiv target deletion.targetWellFormed
    (targetSelection deletion selection) targetClass).symm
      ⟨⟨deletion.atomEquiv retained,
        (retained_member_iff deletion copy.val.1.val retained).mpr atom.val.property⟩,
        fun selected => atom.property ((selected_map_iff deletion selection retained).mp selected)⟩⟩

private theorem deletedCopy_class {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (notSelected : deletion.site.atom ∉ selection)
    (copy : {copy : NewFixedCopies source deletion.sourceWellFormed selection //
      copyOriginalAtom source deletion.sourceWellFormed selection copy ≠ deletion.site.atom}) :
    (deletedCopy deletion selection notSelected copy).1.val =
      deletion.cSkeletonEdgeEquiv copy.val.1.val := rfl

private theorem deletedCopy_atom {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (notSelected : deletion.site.atom ∉ selection)
    (copy : {copy : NewFixedCopies source deletion.sourceWellFormed selection //
      copyOriginalAtom source deletion.sourceWellFormed selection copy ≠ deletion.site.atom}) :
    copyOriginalAtom target deletion.targetWellFormed (targetSelection deletion selection)
      (deletedCopy deletion selection notSelected copy) =
      deletion.atomEquiv
        ⟨copyOriginalAtom source deletion.sourceWellFormed selection copy.val, copy.property⟩ :=
  copyOriginalAtom_symm _ _ _ _ _

private theorem deletedCopy_bijective {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (notSelected : deletion.site.atom ∉ selection) :
    Function.Bijective (deletedCopy deletion selection notSelected) := by
  constructor
  · intro first second same
    apply Subtype.ext
    apply copy_ext source deletion.sourceWellFormed selection first.val second.val
    · apply deletion.cSkeletonEdgeEquiv.injective
      exact congrArg (fun copy : NewFixedCopies target deletion.targetWellFormed
        (targetSelection deletion selection) => copy.1.val) same
    · have atoms := congrArg
        (copyOriginalAtom target deletion.targetWellFormed (targetSelection deletion selection)) same
      rw [deletedCopy_atom, deletedCopy_atom] at atoms
      exact congrArg Subtype.val (deletion.atomEquiv.injective atoms)
  · intro targetCopy
    let originalClass := deletion.cSkeletonEdgeEquiv.symm targetCopy.1.val
    have affectedTarget : OriginalClassAffected deletion.targetWellFormed.linePathWellFormed
        (targetSelection deletion selection) (deletion.cSkeletonEdgeEquiv originalClass) := by
      simpa only [originalClass, Equiv.apply_symm_apply] using targetCopy.1.property
    obtain ⟨⟨selected, selectedMember, selectedSelection⟩,
      ⟨unselected, unselectedMember, unselectedSelection⟩⟩ :=
      (target_affected_iff_retained_witnesses deletion selection originalClass).mp affectedTarget
    let sourceClass : AffectedOriginalClass deletion.sourceWellFormed.linePathWellFormed selection :=
      ⟨originalClass, ⟨⟨selected.val, selectedMember, selectedSelection⟩,
        ⟨unselected.val, unselectedMember, unselectedSelection⟩⟩⟩
    let targetAtom := copyAtomEquiv target deletion.targetWellFormed
      (targetSelection deletion selection) targetCopy.1 targetCopy.2
    let originalAtom := deletion.atomEquiv.symm targetAtom.val.val
    have targetMember : deletion.atomEquiv originalAtom ∈ target.incidence.segmentAtoms
        (canonicalOriginalSegment deletion.targetWellFormed.linePathWellFormed
          (deletion.cSkeletonEdgeEquiv originalClass)).firstEdge := by
      simpa only [originalAtom, originalClass, Equiv.apply_symm_apply] using targetAtom.val.property
    have originalMember := (retained_member_iff deletion originalClass originalAtom).mp targetMember
    have originalUnselected : originalAtom.val ∉ selection := by
      intro selected
      apply targetAtom.property
      have mapped := (selected_map_iff deletion selection originalAtom).mpr selected
      simpa only [originalAtom, Equiv.apply_symm_apply] using mapped
    let atom : UnselectedAtom source deletion.sourceWellFormed selection sourceClass :=
      ⟨⟨originalAtom.val, originalMember⟩, originalUnselected⟩
    let sourceCopy : NewFixedCopies source deletion.sourceWellFormed selection :=
      ⟨sourceClass, (copyAtomEquiv source deletion.sourceWellFormed selection sourceClass).symm atom⟩
    have readCopy : copyOriginalAtom source deletion.sourceWellFormed selection sourceCopy =
        originalAtom.val := copyOriginalAtom_symm _ _ _ _ _
    let retained : {copy : NewFixedCopies source deletion.sourceWellFormed selection //
        copyOriginalAtom source deletion.sourceWellFormed selection copy ≠ deletion.site.atom} :=
      ⟨sourceCopy, by rw [readCopy]; exact originalAtom.property⟩
    refine ⟨retained, ?_⟩
    apply copy_ext target deletion.targetWellFormed (targetSelection deletion selection)
    · change deletion.cSkeletonEdgeEquiv originalClass = targetCopy.1.val
      exact deletion.cSkeletonEdgeEquiv.apply_symm_apply _
    · calc
        _ = deletion.atomEquiv
            ⟨copyOriginalAtom source deletion.sourceWellFormed selection retained.val,
              retained.property⟩ := deletedCopy_atom deletion selection notSelected retained
        _ = deletion.atomEquiv originalAtom :=
          congrArg deletion.atomEquiv (Subtype.ext readCopy)
        _ = copyOriginalAtom target deletion.targetWellFormed
            (targetSelection deletion selection) targetCopy := deletion.atomEquiv.apply_symm_apply _

/-- Actual new fixed copies after deleting an unselected original site are
exactly the original new copies whose original atom is retained. This is a
genuine equivalence on the existing class/copy summands, not an affectedness
invariance assumption; classes with no retained unselected witness vanish. -/
def deletedNewFixedCopyEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (notSelected : deletion.site.atom ∉ selection) :
    {copy : NewFixedCopies source deletion.sourceWellFormed selection //
      copyOriginalAtom source deletion.sourceWellFormed selection copy ≠ deletion.site.atom} ≃
    NewFixedCopies target deletion.targetWellFormed (targetSelection deletion selection) :=
  Equiv.ofBijective (deletedCopy deletion selection notSelected)
    (deletedCopy_bijective deletion selection notSelected)

/-- The new copy retains the SAME original maximal-class label under the
certified deletion's class map. No unchanged first-owner claim is made. -/
theorem deletedNewFixedCopyEquiv_class {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (notSelected : deletion.site.atom ∉ selection)
    (copy : {copy : NewFixedCopies source deletion.sourceWellFormed selection //
      copyOriginalAtom source deletion.sourceWellFormed selection copy ≠ deletion.site.atom}) :
    (deletedNewFixedCopyEquiv deletion selection notSelected copy).1.val =
      deletion.cSkeletonEdgeEquiv copy.val.1.val :=
  deletedCopy_class deletion selection notSelected copy

/-- The unselected atom is read literally through the certified retained
atom equivalence, including both endpoint indices of the original chain. -/
theorem deletedNewFixedCopyEquiv_atom {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (notSelected : deletion.site.atom ∉ selection)
    (copy : {copy : NewFixedCopies source deletion.sourceWellFormed selection //
      copyOriginalAtom source deletion.sourceWellFormed selection copy ≠ deletion.site.atom}) :
    copyOriginalAtom target deletion.targetWellFormed (targetSelection deletion selection)
      (deletedNewFixedCopyEquiv deletion selection notSelected copy) =
      deletion.atomEquiv
        ⟨copyOriginalAtom source deletion.sourceWellFormed selection copy.val, copy.property⟩ :=
  deletedCopy_atom deletion selection notSelected copy

end

end Boltzmann.Molecule.ActualDeletedFixedCopies
