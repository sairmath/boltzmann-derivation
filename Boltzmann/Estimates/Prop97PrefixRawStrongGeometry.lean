module

public import Boltzmann.Estimates.Prop97ODeletionRawAfterFix
public import Boltzmann.Estimates.Prop1218ActualPrefixPortReader
public import Boltzmann.Molecule.Cutting.StrongDegeneracy

/-!
# Raw strong-pair structure on the same actual deletion prefix

The seven independent whole-pair structural fields use the same retained
atom and port names. The after-fixing field is the literal raw singleton
predicate on the original univ.erase ambient. Fullness supplies regularity
at each actual intermediate molecule. Physical phase bounds remain a
separate consumer.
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

private theorem retained_pair_form
    {source target : MoleculeData} (deletion : ODeletion source target)
    (first second : RetainedODeletionAtom deletion.site)
    (port : RetainedODeletionPort deletion.site) :
    (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).portForm
        (deletion.portEquiv port) =
      (source.incidence.pairPiece first.val second.val).portForm port.val :=
  q97_oDeletion_whole_pair_portForm deletion port first second

private theorem retained_pair_member_iff
    {source target : MoleculeData} (deletion : ODeletion source target)
    (first second : RetainedODeletionAtom deletion.site)
    (port : RetainedODeletionPort deletion.site) :
    target.incidence.portAtom (deletion.portEquiv port) ∈
        (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).atoms ↔
      source.incidence.portAtom port.val ∈ (source.incidence.pairPiece first.val second.val).atoms := by
  simp only [pairPiece, CutComponent.piece_atoms, Finset.mem_insert, Finset.mem_singleton]
  exact or_congr (retained_owner_iff deletion port first) (retained_owner_iff deletion port second)

private theorem retained_ports_filter_card
    {source target : MoleculeData} (deletion : ODeletion source target)
    (atom : RetainedODeletionAtom deletion.site)
    (originalPredicate : source.incidence.Port → Prop) (nativePredicate : target.incidence.Port → Prop)
    [DecidablePred originalPredicate] [DecidablePred nativePredicate]
    (predicate : ∀ port : RetainedODeletionPort deletion.site,
      nativePredicate (deletion.portEquiv port) ↔ originalPredicate port.val) :
    ((target.incidence.portsAtAtom (deletion.atomEquiv atom)).filter nativePredicate).card =
      ((source.incidence.portsAtAtom atom.val).filter originalPredicate).card := by
  have membership (port : target.incidence.Port) :
      port ∈ (target.incidence.portsAtAtom (deletion.atomEquiv atom)).filter nativePredicate ↔
        (deletion.portEquiv.symm port).val ∈
          (source.incidence.portsAtAtom atom.val).filter originalPredicate := by
    simp only [Finset.mem_filter, mem_portsAtAtom]
    apply and_congr
    · simpa only [Equiv.apply_symm_apply] using
        retained_owner_iff deletion (deletion.portEquiv.symm port) atom
    · simpa only [Equiv.apply_symm_apply] using predicate (deletion.portEquiv.symm port)
  apply Finset.card_bij (fun port _ => (deletion.portEquiv.symm port).val)
  · intro port member
    exact (membership port).mp member
  · intro first _ second _ equal
    exact deletion.portEquiv.symm.injective (Subtype.ext equal)
  · intro original member
    have owner := (source.incidence.mem_portsAtAtom _ _).mp (Finset.mem_filter.mp member).1
    have retained : source.incidence.portAtom original ≠ deletion.site.atom :=
      fun deleted => atom.property (owner.symm.trans deleted)
    let port := deletion.portEquiv ⟨original, retained⟩
    have decoded : (deletion.portEquiv.symm port).val = original :=
      congrArg Subtype.val (deletion.portEquiv.symm_apply_apply ⟨original, retained⟩)
    refine ⟨port, (membership port).mpr ?_, decoded⟩
    rwa [decoded]

private theorem retained_pair_degree
    {source target : MoleculeData} (deletion : ODeletion source target)
    (first second atom : RetainedODeletionAtom deletion.site) :
    (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).degree
        (deletion.atomEquiv atom) =
      (source.incidence.pairPiece first.val second.val).degree atom.val := by
  unfold CutComponent.degree CutComponent.nonFixedPortsAt
  apply retained_ports_filter_card deletion atom
    (fun port => (source.incidence.pairPiece first.val second.val).portForm port ≠ .nonemptyEnd .fixed)
    (fun port => (target.incidence.pairPiece (deletion.atomEquiv first)
      (deletion.atomEquiv second)).portForm port ≠ .nonemptyEnd .fixed)
  intro port
  rw [retained_pair_form deletion first second port]

private theorem retained_pair_bond_reflection
    {source target : MoleculeData} (deletion : ODeletion source target)
    (first second left right : RetainedODeletionAtom deletion.site)
    (bond : (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).BondBetween
      (deletion.atomEquiv left) (deletion.atomEquiv right)) :
    (source.incidence.pairPiece first.val second.val).BondBetween left.val right.val := by
  obtain ⟨p, q, ownerP, ownerQ, formP, formQ, seesP, seesQ⟩ := bond
  let originalP := deletion.portEquiv.symm p
  let originalQ := deletion.portEquiv.symm q
  refine ⟨originalP.val, originalQ.val,
    (retained_owner_iff deletion originalP left).mp ?_,
    (retained_owner_iff deletion originalQ right).mp ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [originalP, Equiv.apply_symm_apply] using ownerP
  · simpa only [originalQ, Equiv.apply_symm_apply] using ownerQ
  · exact (retained_pair_form deletion first second originalP).symm.trans
      (by simpa only [originalP, Equiv.apply_symm_apply] using formP)
  · exact (retained_pair_form deletion first second originalQ).symm.trans
      (by simpa only [originalQ, Equiv.apply_symm_apply] using formQ)
  · apply (q97_oDeletion_seesAtom_iff deletion originalP right).mp
    simpa only [originalP, Equiv.apply_symm_apply] using seesP
  · apply (q97_oDeletion_seesAtom_iff deletion originalQ left).mp
    simpa only [originalQ, Equiv.apply_symm_apply] using seesQ

private theorem retained_pair_fortyFour_reflection
    {source target : MoleculeData} (deletion : ODeletion source target)
    (first second : RetainedODeletionAtom deletion.site)
    (shape : (target.incidence.pairPiece
      (deletion.atomEquiv first) (deletion.atomEquiv second)).IsFortyFour) :
    (source.incidence.pairPiece first.val second.val).IsFortyFour := by
  obtain ⟨left, right, different, carrier, bond, degreeLeft, degreeRight⟩ := shape
  let originalLeft := deletion.atomEquiv.symm left
  let originalRight := deletion.atomEquiv.symm right
  have nativeBond : (target.incidence.pairPiece
      (deletion.atomEquiv first) (deletion.atomEquiv second)).BondBetween
        (deletion.atomEquiv originalLeft) (deletion.atomEquiv originalRight) := by
    simpa only [originalLeft, originalRight, Equiv.apply_symm_apply] using bond
  refine ⟨originalLeft.val, originalRight.val, ?_, ?_,
    retained_pair_bond_reflection deletion first second originalLeft originalRight nativeBond, ?_, ?_⟩
  · intro equal
    exact different (deletion.atomEquiv.symm.injective (Subtype.ext equal))
  · change ({deletion.atomEquiv first, deletion.atomEquiv second} : Finset _) = {left, right} at carrier
    change ({first.val, second.val} : Finset _) = {originalLeft.val, originalRight.val}
    have mapped := congrArg
      (fun atoms : Finset target.incidence.Atom =>
        atoms.image (fun atom => (deletion.atomEquiv.symm atom).val)) carrier
    simpa only [originalLeft, originalRight, Finset.image_insert, Finset.image_singleton,
      Equiv.symm_apply_apply] using mapped
  · calc
      (source.incidence.pairPiece first.val second.val).degree originalLeft.val =
          (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).degree
            (deletion.atomEquiv originalLeft) := (retained_pair_degree deletion first second originalLeft).symm
      _ = 4 := by simpa only [originalLeft, Equiv.apply_symm_apply] using degreeLeft
  · calc
      (source.incidence.pairPiece first.val second.val).degree originalRight.val =
          (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).degree
            (deletion.atomEquiv originalRight) := (retained_pair_degree deletion first second originalRight).symm
      _ = 4 := by simpa only [originalRight, Equiv.apply_symm_apply] using degreeRight

private theorem retained_pair_free_reflection
    {source target : MoleculeData} (deletion : ODeletion source target)
    (first second : RetainedODeletionAtom deletion.site)
    (port : RetainedODeletionPort deletion.site)
    (free : (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).IsFreePort
      (deletion.portEquiv port)) :
    (source.incidence.pairPiece first.val second.val).IsFreePort port.val :=
  ⟨(retained_pair_member_iff deletion first second port).mp free.1,
    (retained_pair_form deletion first second port).symm.trans free.2⟩

private theorem retained_pair_regularAfterFixing_reflection
    {source target : MoleculeData} (deletion : ODeletion source target)
    (first second : RetainedODeletionAtom deletion.site)
    (port : RetainedODeletionPort deletion.site)
    (regular : (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).RegularAfterFixing
      (deletion.portEquiv port)) :
    (source.incidence.pairPiece first.val second.val).RegularAfterFixing port.val := by
  intro isO partner serial
  have retained : source.incidence.portAtom partner ≠ deletion.site.atom :=
    fun deleted => port.property (serial.1.trans deleted)
  let kept : RetainedODeletionPort deletion.site := ⟨partner, retained⟩
  have mappedO : target.incidence.atomKind (target.incidence.portAtom (deletion.portEquiv port)) = .O := by
    rw [deletion.portAtom_map, deletion.atomKind_map]
    exact isO
  have free := regular mappedO (deletion.portEquiv kept)
    ((retained_serialPortsAt_iff deletion port kept).mpr serial)
  exact (retained_pair_form deletion first second kept).symm.trans free

private theorem retained_raw_pair_geometry_reflection
    {source target : MoleculeData} (deletion : ODeletion source target)
    (full : source.IsFull)
    (first second : RetainedODeletionAtom deletion.site)
    (firstEnd secondEnd : RetainedODeletionPort deletion.site)
    (geometry :
      target.incidence.portAtom (deletion.portEquiv firstEnd) = deletion.atomEquiv first ∧
      target.incidence.portAtom (deletion.portEquiv secondEnd) = deletion.atomEquiv second ∧
      (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).IsFortyFour ∧
      (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).IsFreePort
        (deletion.portEquiv firstEnd) ∧
      (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).IsFreePort
        (deletion.portEquiv secondEnd) ∧
      (target.incidence.IsThirtyThreeAAfterFixing Finset.univ
          (deletion.atomEquiv first) (deletion.atomEquiv second) (deletion.portEquiv secondEnd) ∨
        target.incidence.IsThirtyThreeAAfterFixing Finset.univ
          (deletion.atomEquiv second) (deletion.atomEquiv first) (deletion.portEquiv firstEnd)) ∧
      (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).RegularAfterFixing
        (deletion.portEquiv firstEnd) ∧
      (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).RegularAfterFixing
        (deletion.portEquiv secondEnd)) :
    source.incidence.portAtom firstEnd.val = first.val ∧
      source.incidence.portAtom secondEnd.val = second.val ∧
      (source.incidence.pairPiece first.val second.val).IsFortyFour ∧
      (source.incidence.pairPiece first.val second.val).IsFreePort firstEnd.val ∧
      (source.incidence.pairPiece first.val second.val).IsFreePort secondEnd.val ∧
      (source.incidence.IsThirtyThreeAAfterFixing Finset.univ first.val second.val secondEnd.val ∨
        source.incidence.IsThirtyThreeAAfterFixing Finset.univ second.val first.val firstEnd.val) ∧
      (source.incidence.pairPiece first.val second.val).RegularAfterFixing firstEnd.val ∧
      (source.incidence.pairPiece first.val second.val).RegularAfterFixing secondEnd.val := by
  obtain ⟨ownerFirst, ownerSecond, shape, freeFirst, freeSecond, after, regularFirst, regularSecond⟩ := geometry
  have originalOwnerFirst := (retained_owner_iff deletion firstEnd first).mp ownerFirst
  have originalOwnerSecond := (retained_owner_iff deletion secondEnd second).mp ownerSecond
  have originalRegular := source.incidence.isRegular_of_isFull full
  have mappedRegular := target.incidence.isRegular_of_isFull (deletion.target_isFull full)
  have originalAfter :
      source.incidence.IsThirtyThreeAAfterFixing Finset.univ first.val second.val secondEnd.val ∨
        source.incidence.IsThirtyThreeAAfterFixing Finset.univ second.val first.val firstEnd.val := by
    rcases after with forward | backward
    · exact Or.inl (q97_oDeletion_raw_afterFix_reflection deletion originalRegular mappedRegular
        first second secondEnd originalOwnerSecond forward)
    · exact Or.inr (q97_oDeletion_raw_afterFix_reflection deletion originalRegular mappedRegular
        second first firstEnd originalOwnerFirst backward)
  exact ⟨originalOwnerFirst, originalOwnerSecond,
    retained_pair_fortyFour_reflection deletion first second shape,
    retained_pair_free_reflection deletion first second firstEnd freeFirst,
    retained_pair_free_reflection deletion first second secondEnd freeSecond,
    originalAfter,
    retained_pair_regularAfterFixing_reflection deletion first second firstEnd regularFirst,
    retained_pair_regularAfterFixing_reflection deletion first second secondEnd regularSecond⟩

/-- The same actual prefix reflects the seven independent whole-pair
fields together with the literal raw afterfix disjunction. -/
theorem q97_prefix_pair_raw_strong_geometry_reflection
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    source.IsFull →
    ∀ (first second : target.incidence.Atom) (firstEnd secondEnd : target.incidence.Port),
      (target.incidence.portAtom firstEnd = first ∧
        target.incidence.portAtom secondEnd = second ∧
        (target.incidence.pairPiece first second).IsFortyFour ∧
        (target.incidence.pairPiece first second).IsFreePort firstEnd ∧
        (target.incidence.pairPiece first second).IsFreePort secondEnd ∧
        (target.incidence.IsThirtyThreeAAfterFixing Finset.univ first second secondEnd ∨
          target.incidence.IsThirtyThreeAAfterFixing Finset.univ second first firstEnd) ∧
        (target.incidence.pairPiece first second).RegularAfterFixing firstEnd ∧
        (target.incidence.pairPiece first second).RegularAfterFixing secondEnd) →
      source.incidence.portAtom (q1218_actual_prefix_portEmbedding trace firstEnd) =
          trace.retainedAtomEmbedding first ∧
        source.incidence.portAtom (q1218_actual_prefix_portEmbedding trace secondEnd) =
          trace.retainedAtomEmbedding second ∧
        (source.incidence.pairPiece (trace.retainedAtomEmbedding first)
          (trace.retainedAtomEmbedding second)).IsFortyFour ∧
        (source.incidence.pairPiece (trace.retainedAtomEmbedding first)
          (trace.retainedAtomEmbedding second)).IsFreePort
            (q1218_actual_prefix_portEmbedding trace firstEnd) ∧
        (source.incidence.pairPiece (trace.retainedAtomEmbedding first)
          (trace.retainedAtomEmbedding second)).IsFreePort
            (q1218_actual_prefix_portEmbedding trace secondEnd) ∧
        (source.incidence.IsThirtyThreeAAfterFixing Finset.univ
            (trace.retainedAtomEmbedding first) (trace.retainedAtomEmbedding second)
            (q1218_actual_prefix_portEmbedding trace secondEnd) ∨
          source.incidence.IsThirtyThreeAAfterFixing Finset.univ
            (trace.retainedAtomEmbedding second) (trace.retainedAtomEmbedding first)
            (q1218_actual_prefix_portEmbedding trace firstEnd)) ∧
        (source.incidence.pairPiece (trace.retainedAtomEmbedding first)
          (trace.retainedAtomEmbedding second)).RegularAfterFixing
            (q1218_actual_prefix_portEmbedding trace firstEnd) ∧
        (source.incidence.pairPiece (trace.retainedAtomEmbedding first)
          (trace.retainedAtomEmbedding second)).RegularAfterFixing
            (q1218_actual_prefix_portEmbedding trace secondEnd) := by
  induction trace with
  | done _ _ =>
      intro _full first second firstEnd secondEnd geometry
      exact geometry
  | step deletion rest ih =>
      intro full first second firstEnd secondEnd geometry
      have middleGeometry := ih (deletion.target_isFull full) first second firstEnd secondEnd geometry
      have originalGeometry := retained_raw_pair_geometry_reflection deletion full
        (deletion.atomEquiv.symm (rest.retainedAtomEmbedding first))
        (deletion.atomEquiv.symm (rest.retainedAtomEmbedding second))
        (deletion.portEquiv.symm (q1218_actual_prefix_portEmbedding rest firstEnd))
        (deletion.portEquiv.symm (q1218_actual_prefix_portEmbedding rest secondEnd))
        (by simpa only [Equiv.apply_symm_apply] using middleGeometry)
      simpa only [ODeletionPrefix.retainedAtomEmbedding, q1218_actual_prefix_portEmbedding,
        Function.Embedding.coeFn_mk] using originalGeometry

end
end Boltzmann.HardSphere
