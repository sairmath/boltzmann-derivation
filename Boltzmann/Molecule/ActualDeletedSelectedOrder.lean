module

public import Boltzmann.Molecule.ActualNormalOJointStep
public import Boltzmann.Molecule.ActualDeletedCutAtomPortEquiv
public import Boltzmann.Molecule.Definition73ODeletionParentOrder
public import Boltzmann.Molecule.Cutting.OvSegmentAtomAncestor

/-!
# Actual retained atom order on each maximal class after deletion

The actual high-to-low index map is constructed from the original canonical
segment decoders and the certified deletion's atom map. Its order is proved
from genuine ancestor reflection and the existing original ancestor/index
equivalence, not inferred from incidence sets or equal cardinalities.
Removing an unselected site preserves the actual selected open intervals.
This is the consecutive-selected input for the nonempty free-port fiber
comparison; no cut-edge, anchor, owner or source-measure equality is assumed.
Empty classes remain in the carriers and require no nonempty hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedSelectedOrder

open Classical RawIncidence.OvSegment
open RawIncidence.OvSegment.AffectedSegmentPorts
open ActualNormalOJointStep ActualDeletedCutAtomPortEquiv

noncomputable section

private theorem canonical_member_iff {M : RawIncidence}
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
  rw [canonical_member_iff, canonical_member_iff]
  exact exists_congr fun side => retained_class_incidence_onSide_iff deletion segment atom side

private def retainedClassAtomEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge) :
    {atom : OriginalAtom (canonicalOriginalSegment
      deletion.sourceWellFormed.linePathWellFormed segment) // atom.val ≠ deletion.site.atom} ≃
    OriginalAtom (canonicalOriginalSegment deletion.targetWellFormed.linePathWellFormed
      (deletion.cSkeletonEdgeEquiv segment)) where
  toFun atom := ⟨deletion.atomEquiv ⟨atom.val.val, atom.property⟩,
    (retained_member_iff deletion segment _).mpr atom.val.property⟩
  invFun atom := ⟨⟨(deletion.atomEquiv.symm atom.val).val,
    (retained_member_iff deletion segment _).mp (by
      simpa only [Equiv.apply_symm_apply] using atom.property)⟩,
    (deletion.atomEquiv.symm atom.val).property⟩
  left_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : RetainedODeletionAtom deletion.site => a.val)
      (deletion.atomEquiv.symm_apply_apply ⟨atom.val.val, atom.property⟩)
  right_inv atom := by
    apply Subtype.ext
    exact deletion.atomEquiv.apply_symm_apply atom.val

/-- The actual canonical high-to-low index correspondence, including empty
classes. Only the deleted original atom is excluded from its domain. -/
def retainedClassIndexEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge) :
    {index : Fin (atomsHighToLow (canonicalOriginalSegment
      deletion.sourceWellFormed.linePathWellFormed segment)).length //
      (atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
        index).val ≠ deletion.site.atom} ≃
    Fin (atomsHighToLow (canonicalOriginalSegment
      deletion.targetWellFormed.linePathWellFormed (deletion.cSkeletonEdgeEquiv segment))).length :=
  ((atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)).subtypeEquiv
        (p := fun index => (atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
          index).val ≠ deletion.site.atom)
        (q := fun atom => atom.val ≠ deletion.site.atom) (fun _ => Iff.rfl)).trans
    ((retainedClassAtomEquiv deletion segment).trans
      (atomListIndexEquiv deletion.targetWellFormed.linePathWellFormed
        deletion.targetWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)).symm)

/-- The index correspondence reads the same retained original atom. -/
theorem retainedClassIndexEquiv_decode {source target : MoleculeData}
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge)
    (index : {index : Fin (atomsHighToLow (canonicalOriginalSegment
      deletion.sourceWellFormed.linePathWellFormed segment)).length //
      (atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
        index).val ≠ deletion.site.atom}) :
    (atomListIndexEquiv deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
      (retainedClassIndexEquiv deletion segment index)).val =
    deletion.atomEquiv ⟨(atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
      index.val).val, index.property⟩ := by
  change ((atomListIndexEquiv deletion.targetWellFormed.linePathWellFormed
    deletion.targetWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _))
      ((atomListIndexEquiv deletion.targetWellFormed.linePathWellFormed
        deletion.targetWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem listIndex_parent_iff {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (maximal : segment.IsMaximal)
    (first last : Fin (atomsHighToLow segment).length) :
    Relation.TransGen M.Parent
      (atomListIndexEquiv path acyclic segment maximal first).val
      (atomListIndexEquiv path acyclic segment maximal last).val ↔ first.val < last.val := by
  have nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty :=
    ⟨(atomListIndexEquiv path acyclic segment maximal first).val,
      (atomListIndexEquiv path acyclic segment maximal first).property⟩
  let size := length_atomsHighToLow_eq_bonds_add_one path acyclic segment maximal nonemptyAtoms
  exact AtomAncestor.transGen_parent_atomBondCountIndex_iff_lt path acyclic segment maximal
    nonemptyAtoms (Fin.cast size first) (Fin.cast size last)

private theorem parent_path_lift {source target : MoleculeData}
    (deletion : ODeletion source target) {first last : target.incidence.Atom}
    (walk : Relation.TransGen target.incidence.Parent first last) :
    Relation.TransGen source.incidence.Parent
      (deletion.atomEquiv.symm first).val (deletion.atomEquiv.symm last).val := by
  induction walk using Relation.TransGen.trans_induction_on with
  | single step => exact deletion.parent_transGen_source step
  | trans _ _ firstIH secondIH => exact firstIH.trans secondIH

/-- Strict order on the actual retained indices is preserved and reflected.
Reflection of real target ancestor paths and totality prove the forward
direction; no new traversal-order or affectedness premise is accepted. -/
theorem retainedClassIndexEquiv_lt_iff {source target : MoleculeData}
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge)
    (first last : {index : Fin (atomsHighToLow (canonicalOriginalSegment
      deletion.sourceWellFormed.linePathWellFormed segment)).length //
      (atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
        index).val ≠ deletion.site.atom}) :
    (retainedClassIndexEquiv deletion segment first).val <
      (retainedClassIndexEquiv deletion segment last).val ↔ first.val.val < last.val.val := by
  have reflect (a b : {index : Fin (atomsHighToLow (canonicalOriginalSegment
      deletion.sourceWellFormed.linePathWellFormed segment)).length //
      (atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
        index).val ≠ deletion.site.atom})
      (ordered : (retainedClassIndexEquiv deletion segment a).val <
        (retainedClassIndexEquiv deletion segment b).val) : a.val.val < b.val.val := by
    have walk := (listIndex_parent_iff deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
      (retainedClassIndexEquiv deletion segment a)
      (retainedClassIndexEquiv deletion segment b)).mpr ordered
    rw [retainedClassIndexEquiv_decode, retainedClassIndexEquiv_decode] at walk
    have lifted := parent_path_lift deletion walk
    simp only [Equiv.symm_apply_apply] at lifted
    exact (listIndex_parent_iff deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
      a.val b.val).mp lifted
  constructor
  · exact reflect first last
  · intro ordered
    rcases lt_trichotomy (retainedClassIndexEquiv deletion segment first).val
      (retainedClassIndexEquiv deletion segment last).val with forward | equal | backward
    · exact forward
    · have same := (retainedClassIndexEquiv deletion segment).injective (Fin.ext equal)
      have values := congrArg (fun i => i.val.val) same
      omega
    · have reverseOrder := reflect last first backward
      omega

/-- With the removed site outside the actual selection, an open interval
contains no selected target atom exactly when the corresponding ORIGINAL
interval contains no selected source atom. This is the actual selected-gap
consumer, including the case where a class ceases to be affected. -/
theorem selected_interval_empty_iff {source target : MoleculeData}
    (deletion : ODeletion source target) (segment : source.incidence.CSkeletonEdge)
    (selection : Finset source.incidence.Atom) (outside : deletion.site.atom ∉ selection)
    (first last : {index : Fin (atomsHighToLow (canonicalOriginalSegment
      deletion.sourceWellFormed.linePathWellFormed segment)).length //
      (atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
        index).val ≠ deletion.site.atom}) :
    let original := atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic
      (canonicalOriginalSegment deletion.sourceWellFormed.linePathWellFormed segment)
      (canonicalOriginalSegment_isMaximal _ _)
    let reduced := atomListIndexEquiv deletion.targetWellFormed.linePathWellFormed
      deletion.targetWellFormed.parentAcyclic
      (canonicalOriginalSegment deletion.targetWellFormed.linePathWellFormed
        (deletion.cSkeletonEdgeEquiv segment)) (canonicalOriginalSegment_isMaximal _ _)
    (∀ middle, (retainedClassIndexEquiv deletion segment first).val < middle.val →
      middle.val < (retainedClassIndexEquiv deletion segment last).val →
      (reduced middle).val ∉ targetSelection deletion selection) ↔
    (∀ middle, first.val.val < middle.val → middle.val < last.val.val →
      (original middle).val ∉ selection) := by
  dsimp only
  have selected (index : {index : Fin (atomsHighToLow (canonicalOriginalSegment
      deletion.sourceWellFormed.linePathWellFormed segment)).length //
      (atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
        index).val ≠ deletion.site.atom}) :
      (atomListIndexEquiv deletion.targetWellFormed.linePathWellFormed
        deletion.targetWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
        (retainedClassIndexEquiv deletion segment index)).val ∈ targetSelection deletion selection ↔
      (atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
        index.val).val ∈ selection := by
    rw [retainedClassIndexEquiv_decode]
    simp only [targetSelection, Finset.mem_filter, Finset.mem_univ,
      true_and, Equiv.symm_apply_apply]
  constructor
  · intro targetGap middle below above member
    have retained : (atomListIndexEquiv deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic _ (canonicalOriginalSegment_isMaximal _ _)
        middle).val ≠ deletion.site.atom := fun same => outside (same ▸ member)
    exact targetGap (retainedClassIndexEquiv deletion segment ⟨middle, retained⟩)
      ((retainedClassIndexEquiv_lt_iff deletion segment first ⟨middle, retained⟩).mpr below)
      ((retainedClassIndexEquiv_lt_iff deletion segment ⟨middle, retained⟩ last).mpr above)
      ((selected ⟨middle, retained⟩).mpr member)
  · intro sourceGap middle below above member
    obtain ⟨original, rfl⟩ := (retainedClassIndexEquiv deletion segment).surjective middle
    exact sourceGap original.val
      ((retainedClassIndexEquiv_lt_iff deletion segment first original).mp below)
      ((retainedClassIndexEquiv_lt_iff deletion segment original last).mp above)
      ((selected original).mp member)

end

end Boltzmann.Molecule.ActualDeletedSelectedOrder
