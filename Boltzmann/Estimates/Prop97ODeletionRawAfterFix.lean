module

public import Boltzmann.Estimates.Prop97ODeletionPairPortGeometry
public import Boltzmann.Molecule.Cutting.Good

/-!
# Literal raw after-fixing reflection through one actual O deletion

The singleton is cut from `univ.erase first` on each side of the surgery.
Its raw fixed-port set and degree are transported by the retained port
equivalence. Both side conditions use that same fixed-port set with the
same selected port inserted. The original ambient still includes the
deleted O atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem retained_owner_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (port : RetainedODeletionPort deletion.site) (atom : RetainedODeletionAtom deletion.site) :
    target.incidence.portAtom (deletion.portEquiv port) = deletion.atomEquiv atom ↔
      source.incidence.portAtom port.val = atom.val := by
  rw [deletion.portAtom_map]
  constructor
  · intro equal
    exact congrArg Subtype.val (deletion.atomEquiv.injective equal)
  · intro equal
    exact congrArg deletion.atomEquiv (Subtype.ext equal)

private theorem retained_serialPortsAt_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (first second : RetainedODeletionPort deletion.site) :
    target.incidence.SerialPortsAt (deletion.portEquiv first) (deletion.portEquiv second) ↔
      source.incidence.SerialPortsAt first.val second.val := by
  simp only [SerialPortsAt, deletion.portAtom_map, deletion.portSide_map,
    deletion.portEdge_map, deletion.lineOfEdge_map]
  constructor
  · rintro ⟨owner, side, line⟩
    exact ⟨congrArg Subtype.val (deletion.atomEquiv.injective owner), side,
      deletion.lineEquiv.injective line⟩
  · rintro ⟨owner, side, line⟩
    exact ⟨congrArg deletion.atomEquiv (Subtype.ext owner), side,
      congrArg deletion.lineEquiv line⟩

private theorem retained_raw_fixed_member_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (originalRegular : source.incidence.IsRegular) (mappedRegular : target.incidence.IsRegular)
    (first second : RetainedODeletionAtom deletion.site)
    (port : RetainedODeletionPort deletion.site) :
    deletion.portEquiv port ∈ target.incidence.fixedPiecePortsAt
        (Finset.univ.erase (deletion.atomEquiv first)) {deletion.atomEquiv second}
        (deletion.atomEquiv second) ↔
      port.val ∈ source.incidence.fixedPiecePortsAt
        (Finset.univ.erase first.val) {second.val} second.val := by
  rw [target.incidence.mem_fixedPiecePortsAt, source.incidence.mem_fixedPiecePortsAt]
  constructor
  · rintro ⟨owner, form⟩
    have originalOwner := (retained_owner_iff deletion port second).mp owner
    exact ⟨originalOwner,
      (q97_oDeletion_afterFix_singleton_piecePortForm deletion originalRegular mappedRegular
        port first second originalOwner).symm.trans form⟩
  · rintro ⟨owner, form⟩
    exact ⟨(retained_owner_iff deletion port second).mpr owner,
      (q97_oDeletion_afterFix_singleton_piecePortForm deletion originalRegular mappedRegular
        port first second owner).trans form⟩

private theorem retained_raw_fixed_card
    {source target : MoleculeData} (deletion : ODeletion source target)
    (originalRegular : source.incidence.IsRegular) (mappedRegular : target.incidence.IsRegular)
    (first second : RetainedODeletionAtom deletion.site) :
    (target.incidence.fixedPiecePortsAt
        (Finset.univ.erase (deletion.atomEquiv first)) {deletion.atomEquiv second}
        (deletion.atomEquiv second)).card =
      (source.incidence.fixedPiecePortsAt
        (Finset.univ.erase first.val) {second.val} second.val).card := by
  have membership (port : target.incidence.Port) :
      port ∈ target.incidence.fixedPiecePortsAt
          (Finset.univ.erase (deletion.atomEquiv first)) {deletion.atomEquiv second}
          (deletion.atomEquiv second) ↔
        (deletion.portEquiv.symm port).val ∈ source.incidence.fixedPiecePortsAt
          (Finset.univ.erase first.val) {second.val} second.val := by
    simpa only [Equiv.apply_symm_apply] using
      retained_raw_fixed_member_iff deletion originalRegular mappedRegular first second
        (deletion.portEquiv.symm port)
  apply Finset.card_bij (fun port _ => (deletion.portEquiv.symm port).val)
  · intro port member
    exact (membership port).mp member
  · intro left _ right _ equal
    exact deletion.portEquiv.symm.injective (Subtype.ext equal)
  · intro original member
    have owner := (source.incidence.mem_fixedPiecePortsAt _ _ _ _).mp member
    have retained : source.incidence.portAtom original ≠ deletion.site.atom :=
      fun deleted => second.property (owner.1.symm.trans deleted)
    let port := deletion.portEquiv ⟨original, retained⟩
    have decoded : (deletion.portEquiv.symm port).val = original :=
      congrArg Subtype.val (deletion.portEquiv.symm_apply_apply ⟨original, retained⟩)
    refine ⟨port, (membership port).mpr ?_, decoded⟩
    rwa [decoded]

private theorem retained_raw_insert_member_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (originalRegular : source.incidence.IsRegular) (mappedRegular : target.incidence.IsRegular)
    (first second : RetainedODeletionAtom deletion.site)
    (fixed port : RetainedODeletionPort deletion.site) :
    deletion.portEquiv port ∈ insert (deletion.portEquiv fixed)
        (target.incidence.fixedPiecePortsAt
          (Finset.univ.erase (deletion.atomEquiv first)) {deletion.atomEquiv second}
          (deletion.atomEquiv second)) ↔
      port.val ∈ insert fixed.val (source.incidence.fixedPiecePortsAt
        (Finset.univ.erase first.val) {second.val} second.val) := by
  rw [Finset.mem_insert, Finset.mem_insert]
  apply or_congr ?_
    (retained_raw_fixed_member_iff deletion originalRegular mappedRegular first second port)
  constructor
  · intro equal
    exact congrArg Subtype.val (deletion.portEquiv.injective equal)
  · intro equal
    exact congrArg deletion.portEquiv (Subtype.ext equal)

/-- Reflect the actual erased-atom singleton afterfix through the same
O surgery. Its source ambient is literally `univ.erase first.val`. -/
theorem q97_oDeletion_raw_afterFix_reflection
    {source target : MoleculeData} (deletion : ODeletion source target)
    (originalRegular : source.incidence.IsRegular) (mappedRegular : target.incidence.IsRegular)
    (first second : RetainedODeletionAtom deletion.site)
    (fixed : RetainedODeletionPort deletion.site)
    (owner : source.incidence.portAtom fixed.val = second.val)
    (after : target.incidence.IsThirtyThreeAAfterFixing Finset.univ
      (deletion.atomEquiv first) (deletion.atomEquiv second) (deletion.portEquiv fixed)) :
    source.incidence.IsThirtyThreeAAfterFixing Finset.univ
      first.val second.val fixed.val := by
  obtain ⟨degree, notFixed, cSide, oSerial⟩ := after
  have sameCard := retained_raw_fixed_card deletion originalRegular mappedRegular first second
  have originalSum := source.incidence.pieceDegree_add_card_fixedPiecePortsAt
    deletion.sourceWellFormed.atomsHaveTwoTopPorts
    deletion.sourceWellFormed.atomsHaveTwoBottomPorts
    (Finset.univ.erase first.val) {second.val} second.val
  have mappedSum := target.incidence.pieceDegree_add_card_fixedPiecePortsAt
    deletion.targetWellFormed.atomsHaveTwoTopPorts
    deletion.targetWellFormed.atomsHaveTwoBottomPorts
    (Finset.univ.erase (deletion.atomEquiv first)) {deletion.atomEquiv second}
    (deletion.atomEquiv second)
  have owned (port : source.incidence.Port)
      (member : port ∈ insert fixed.val (source.incidence.fixedPiecePortsAt
        (Finset.univ.erase first.val) {second.val} second.val)) :
      source.incidence.portAtom port = second.val := by
    rcases Finset.mem_insert.mp member with equal | member
    · rw [equal]
      exact owner
    · exact ((source.incidence.mem_fixedPiecePortsAt _ _ _ _).mp member).1
  have retained (port : source.incidence.Port)
      (member : port ∈ insert fixed.val (source.incidence.fixedPiecePortsAt
        (Finset.univ.erase first.val) {second.val} second.val)) :
      source.incidence.portAtom port ≠ deletion.site.atom :=
    fun deleted => second.property ((owned port member).symm.trans deleted)
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · rw [← q97_oDeletion_afterFix_singleton_piecePortForm deletion originalRegular
      mappedRegular fixed first second owner]
    exact notFixed
  · intro isC
    have mappedKind : target.incidence.atomKind (deletion.atomEquiv second) = .C :=
      (deletion.atomKind_map second).trans isC
    rcases cSide mappedKind with top | bottom
    · left
      intro port member
      let kept : RetainedODeletionPort deletion.site := ⟨port, retained port member⟩
      have mappedMember := (retained_raw_insert_member_iff deletion originalRegular
        mappedRegular first second fixed kept).mpr member
      simpa only [deletion.portSide_map] using top (deletion.portEquiv kept) mappedMember
    · right
      intro port member
      let kept : RetainedODeletionPort deletion.site := ⟨port, retained port member⟩
      have mappedMember := (retained_raw_insert_member_iff deletion originalRegular
        mappedRegular first second fixed kept).mpr member
      simpa only [deletion.portSide_map] using bottom (deletion.portEquiv kept) mappedMember
  · intro isO port member other otherMember different serial
    let kept : RetainedODeletionPort deletion.site := ⟨port, retained port member⟩
    let otherKept : RetainedODeletionPort deletion.site := ⟨other, retained other otherMember⟩
    have mappedKind : target.incidence.atomKind (deletion.atomEquiv second) = .O :=
      (deletion.atomKind_map second).trans isO
    have mappedMember := (retained_raw_insert_member_iff deletion originalRegular
      mappedRegular first second fixed kept).mpr member
    have mappedOtherMember := (retained_raw_insert_member_iff deletion originalRegular
      mappedRegular first second fixed otherKept).mpr otherMember
    have mappedDifferent : deletion.portEquiv kept ≠ deletion.portEquiv otherKept := by
      intro equal
      exact different (congrArg Subtype.val (deletion.portEquiv.injective equal))
    exact oSerial mappedKind (deletion.portEquiv kept) mappedMember
      (deletion.portEquiv otherKept) mappedOtherMember mappedDifferent
      ((retained_serialPortsAt_iff deletion kept otherKept).mpr serial)

end
end Boltzmann.HardSphere
