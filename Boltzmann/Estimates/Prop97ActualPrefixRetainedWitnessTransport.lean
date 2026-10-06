module

public import Boltzmann.Estimates.Prop97PrefixPrimitiveReflection
public import Boltzmann.Estimates.Prop97PrefixRawStrongGeometry
public import Boltzmann.Estimates.Prop1218ActualPrefixSplittingData
public import Boltzmann.Estimates.Prop1217ActualUniformStrongPairPorts

/-!
# Witness geometry at the same actually retained owners

The original and target atom and port names are the readers of one actual
O-deletion prefix. Primitivity is equivalent at these names, and an original
port has a target lift exactly when its original owner has a target lift.
The forward raw strong geometry keeps the same selected ports. These facts
do not assert that an arbitrary original owner survives a chosen refinement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Primitivity is equivalent at the same target owners and their literal
original retained names; no survival or target pair is chosen. -/
theorem q97_prefix_primitive_pair_iff
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (parent child : target.incidence.Atom) :
    target.incidence.PrimitivePair target.layers parent child ↔
      source.incidence.PrimitivePair source.layers
        (trace.retainedAtomEmbedding parent) (trace.retainedAtomEmbedding child) := by
  constructor
  · exact q97_prefix_primitive_pair_reflection trace parent child
  · intro primitive
    obtain ⟨bounds, layerRead⟩ := trace.atomLayer_retainedAtomEmbedding
    have sameLayer : target.layers.atomLayer parent = target.layers.atomLayer child :=
      (layerRead parent).trans
        ((congrArg (AtomLayer.cast bounds) primitive.1).trans (layerRead child).symm)
    refine ⟨sameLayer, (q97_prefix_ovParent_iff trace parent child).mpr primitive.2.1, ?_⟩
    rintro ⟨chain, nonempty, allC, connected⟩
    have originalConnected : List.IsChain
        (fun a b => source.incidence.OvParent
          (trace.retainedAtomEmbedding a) (trace.retainedAtomEmbedding b))
        (parent :: chain ++ [child]) :=
      connected.imp_of_mem_imp (fun a b _ _ step =>
        (q97_prefix_ovParent_iff trace a b).mp step)
    have mapped := List.isChain_map_of_isChain trace.retainedAtomEmbedding
      (fun _ _ step => step) originalConnected
    apply primitive.2.2
    refine ⟨chain.map trace.retainedAtomEmbedding,
      fun empty => nonempty (List.map_eq_nil_iff.mp empty), ?_, ?_⟩
    · intro atom member
      obtain ⟨native, before, rfl⟩ := List.mem_map.mp member
      exact (trace.atomKind_retainedAtomEmbedding native).symm.trans (allC native before)
    · simpa only [List.map_cons, List.map_append, List.map_nil] using mapped

private theorem port_lift_of_owner_lift
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ originalPort : source.incidence.Port,
      (∃ atom : target.incidence.Atom,
        trace.retainedAtomEmbedding atom = source.incidence.portAtom originalPort) →
      ∃ port : target.incidence.Port,
        q1218_actual_prefix_portEmbedding trace port = originalPort := by
  induction trace with
  | done _ _ =>
      intro originalPort _owner
      exact ⟨originalPort, rfl⟩
  | @step source middle target first rest ih =>
      intro originalPort owner
      obtain ⟨atom, read⟩ := owner
      let keptAtom := first.atomEquiv.symm (rest.retainedAtomEmbedding atom)
      have atomRead : keptAtom.val = source.incidence.portAtom originalPort := read
      have retained : source.incidence.portAtom originalPort ≠ first.site.atom :=
        fun deleted => keptAtom.property (atomRead.trans deleted)
      let nextPort := first.portEquiv ⟨originalPort, retained⟩
      have nextOwner : middle.incidence.portAtom nextPort = rest.retainedAtomEmbedding atom := by
        rw [first.portAtom_map]
        exact (congrArg first.atomEquiv (Subtype.ext atomRead.symm)).trans
          (first.atomEquiv.apply_symm_apply (rest.retainedAtomEmbedding atom))
      obtain ⟨port, portRead⟩ := ih nextPort ⟨atom, nextOwner.symm⟩
      refine ⟨port, ?_⟩
      change (first.portEquiv.symm (q1218_actual_prefix_portEmbedding rest port)).val = originalPort
      rw [portRead]
      exact congrArg Subtype.val (first.portEquiv.symm_apply_apply ⟨originalPort, retained⟩)

/-- All and only ports owned by actually retained original atoms lift through
the same prefix's genuine port equivalences. -/
theorem q97_prefix_port_lift_iff_owner_lift
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (originalPort : source.incidence.Port) :
    (∃ port : target.incidence.Port,
      q1218_actual_prefix_portEmbedding trace port = originalPort) ↔
      ∃ atom : target.incidence.Atom,
        trace.retainedAtomEmbedding atom = source.incidence.portAtom originalPort := by
  constructor
  · rintro ⟨port, rfl⟩
    exact ⟨target.incidence.portAtom port, (q1218_actual_prefix_portAtom trace port).symm⟩
  · exact port_lift_of_owner_lift trace originalPort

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

private theorem retained_serial_iff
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

private theorem retained_owned_filter_card
    {source target : MoleculeData} (deletion : ODeletion source target)
    (atom : RetainedODeletionAtom deletion.site)
    (originalPredicate : source.incidence.Port → Prop)
    (nativePredicate : target.incidence.Port → Prop)
    [DecidablePred originalPredicate] [DecidablePred nativePredicate]
    (predicate : ∀ port : RetainedODeletionPort deletion.site,
      source.incidence.portAtom port.val = atom.val →
      (nativePredicate (deletion.portEquiv port) ↔ originalPredicate port.val)) :
    ((target.incidence.portsAtAtom (deletion.atomEquiv atom)).filter nativePredicate).card =
      ((source.incidence.portsAtAtom atom.val).filter originalPredicate).card := by
  have membership (port : target.incidence.Port) :
      port ∈ (target.incidence.portsAtAtom (deletion.atomEquiv atom)).filter nativePredicate ↔
        (deletion.portEquiv.symm port).val ∈
          (source.incidence.portsAtAtom atom.val).filter originalPredicate := by
    simp only [Finset.mem_filter, mem_portsAtAtom]
    have ownerRead := retained_owner_iff deletion (deletion.portEquiv.symm port) atom
    simp only [Equiv.apply_symm_apply] at ownerRead
    constructor
    · rintro ⟨owner, property⟩
      have originalOwner := ownerRead.mp owner
      refine ⟨originalOwner, ?_⟩
      apply (predicate (deletion.portEquiv.symm port) originalOwner).mp
      simpa only [Equiv.apply_symm_apply] using property
    · rintro ⟨owner, property⟩
      refine ⟨ownerRead.mpr owner, ?_⟩
      simpa only [Equiv.apply_symm_apply] using
        (predicate (deletion.portEquiv.symm port) owner).mpr property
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
  apply retained_owned_filter_card deletion atom
    (fun port => (source.incidence.pairPiece first.val second.val).portForm port ≠ .nonemptyEnd .fixed)
    (fun port => (target.incidence.pairPiece (deletion.atomEquiv first)
      (deletion.atomEquiv second)).portForm port ≠ .nonemptyEnd .fixed)
  intro port _owner
  unfold pairPiece
  rw [q97_oDeletion_whole_pair_portForm deletion port first second]

private theorem retained_pair_bond_forward
    {source target : MoleculeData} (deletion : ODeletion source target)
    (first second : RetainedODeletionAtom deletion.site)
    (bond : (source.incidence.pairPiece first.val second.val).BondBetween first.val second.val) :
    (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).BondBetween
      (deletion.atomEquiv first) (deletion.atomEquiv second) := by
  obtain ⟨p, q, ownerP, ownerQ, formP, formQ, seesP, seesQ⟩ := bond
  let keptP : RetainedODeletionPort deletion.site :=
    ⟨p, fun deleted => first.property (ownerP.symm.trans deleted)⟩
  let keptQ : RetainedODeletionPort deletion.site :=
    ⟨q, fun deleted => second.property (ownerQ.symm.trans deleted)⟩
  refine ⟨deletion.portEquiv keptP, deletion.portEquiv keptQ,
    (retained_owner_iff deletion keptP first).mpr ownerP,
    (retained_owner_iff deletion keptQ second).mpr ownerQ, ?_, ?_,
    (q97_oDeletion_seesAtom_iff deletion keptP second).mpr seesP,
    (q97_oDeletion_seesAtom_iff deletion keptQ first).mpr seesQ⟩
  · exact (q97_oDeletion_whole_pair_portForm deletion keptP first second).trans formP
  · exact (q97_oDeletion_whole_pair_portForm deletion keptQ first second).trans formQ

private theorem pair_shape_fields {M : RawIncidence} {first second : M.Atom}
    (shape : (M.pairPiece first second).IsFortyFour) :
    first ≠ second ∧ (M.pairPiece first second).BondBetween first second ∧
      (M.pairPiece first second).degree first = 4 ∧
      (M.pairPiece first second).degree second = 4 := by
  obtain ⟨left, right, different, carrier, bond, degreeLeft, degreeRight⟩ := shape
  change ({first, second} : Finset M.Atom) = {left, right} at carrier
  rcases pair_eq_cases different carrier.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨different, bond, degreeLeft, degreeRight⟩
  · obtain ⟨p, q, ownerP, ownerQ, formP, formQ, seesP, seesQ⟩ := bond
    exact ⟨different.symm,
      ⟨q, p, ownerQ, ownerP, formQ, formP, seesQ, seesP⟩, degreeRight, degreeLeft⟩

private theorem retained_pair_free_forward
    {source target : MoleculeData} (deletion : ODeletion source target)
    (first second : RetainedODeletionAtom deletion.site)
    (port : RetainedODeletionPort deletion.site)
    (free : (source.incidence.pairPiece first.val second.val).IsFreePort port.val) :
    (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).IsFreePort
      (deletion.portEquiv port) := by
  refine ⟨?_, (q97_oDeletion_whole_pair_portForm deletion port first second).trans free.2⟩
  have belongs := free.1
  simp only [pairPiece, CutComponent.piece_atoms, Finset.mem_insert, Finset.mem_singleton] at belongs ⊢
  exact (or_congr (retained_owner_iff deletion port first)
    (retained_owner_iff deletion port second)).mpr belongs

private theorem retained_regular_after_forward
    {source target : MoleculeData} (deletion : ODeletion source target)
    (first second : RetainedODeletionAtom deletion.site)
    (port : RetainedODeletionPort deletion.site)
    (regular : (source.incidence.pairPiece first.val second.val).RegularAfterFixing port.val) :
    (target.incidence.pairPiece (deletion.atomEquiv first) (deletion.atomEquiv second)).RegularAfterFixing
      (deletion.portEquiv port) := by
  intro isO partner serial
  let kept := deletion.portEquiv.symm partner
  have sourceO : source.incidence.atomKind (source.incidence.portAtom port.val) = .O := by
    simpa only [deletion.portAtom_map, deletion.atomKind_map] using isO
  have sourceSerial := (retained_serial_iff deletion port kept).mp
    (by simpa only [kept, Equiv.apply_symm_apply] using serial)
  have free := regular sourceO kept.val sourceSerial
  have sameForm : (target.incidence.pairPiece (deletion.atomEquiv first)
      (deletion.atomEquiv second)).portForm partner =
      (source.incidence.pairPiece first.val second.val).portForm kept.val := by
    simpa only [kept, pairPiece, Equiv.apply_symm_apply] using
      q97_oDeletion_whole_pair_portForm deletion kept first second
  exact sameForm.trans free

private theorem retained_raw_after_forward
    {source target : MoleculeData} (deletion : ODeletion source target)
    (originalRegular : source.incidence.IsRegular) (nativeRegular : target.incidence.IsRegular)
    (first second : RetainedODeletionAtom deletion.site)
    (fixed : RetainedODeletionPort deletion.site)
    (owner : source.incidence.portAtom fixed.val = second.val)
    (after : source.incidence.IsThirtyThreeAAfterFixing Finset.univ
      first.val second.val fixed.val) :
    target.incidence.IsThirtyThreeAAfterFixing Finset.univ
      (deletion.atomEquiv first) (deletion.atomEquiv second) (deletion.portEquiv fixed) := by
  obtain ⟨degree, notFixed, cSide, oSerial⟩ := after
  have rawForm (port : RetainedODeletionPort deletion.site)
      (owned : source.incidence.portAtom port.val = second.val) :=
    q97_oDeletion_afterFix_singleton_piecePortForm deletion originalRegular nativeRegular
      port first second owned
  have fixedMember (port : RetainedODeletionPort deletion.site) :
      deletion.portEquiv port ∈ insert (deletion.portEquiv fixed)
          (target.incidence.fixedPiecePortsAt (Finset.univ.erase (deletion.atomEquiv first))
            {deletion.atomEquiv second} (deletion.atomEquiv second)) ↔
        port.val ∈ insert fixed.val (source.incidence.fixedPiecePortsAt
          (Finset.univ.erase first.val) {second.val} second.val) := by
    simp only [Finset.mem_insert, mem_fixedPiecePortsAt]
    have samePort : deletion.portEquiv port = deletion.portEquiv fixed ↔ port.val = fixed.val := by
      constructor
      · intro equal
        exact congrArg Subtype.val (deletion.portEquiv.injective equal)
      · intro equal
        exact congrArg deletion.portEquiv (Subtype.ext equal)
    apply or_congr samePort
    constructor
    · rintro ⟨owned, form⟩
      have originalOwner := (retained_owner_iff deletion port second).mp owned
      exact ⟨originalOwner, (rawForm port originalOwner).symm.trans form⟩
    · rintro ⟨owned, form⟩
      exact ⟨(retained_owner_iff deletion port second).mpr owned, (rawForm port owned).trans form⟩
  have degreeSame : target.incidence.pieceDegree
      (Finset.univ.erase (deletion.atomEquiv first)) {deletion.atomEquiv second}
      (deletion.atomEquiv second) =
      source.incidence.pieceDegree (Finset.univ.erase first.val) {second.val} second.val := by
    unfold pieceDegree nonFixedPiecePortsIn
    apply retained_owned_filter_card deletion second
      (fun port => source.incidence.piecePortForm
        (Finset.univ.erase first.val) {second.val} port ≠ .nonemptyEnd .fixed)
      (fun port => target.incidence.piecePortForm
        (Finset.univ.erase (deletion.atomEquiv first)) {deletion.atomEquiv second} port ≠ .nonemptyEnd .fixed)
    intro port owned
    rw [rawForm port owned]
  refine ⟨degreeSame.trans degree, ?_, ?_, ?_⟩
  · rw [rawForm fixed owner]
    exact notFixed
  · intro nativeC
    have sourceC : source.incidence.atomKind second.val = .C :=
      (deletion.atomKind_map second).symm.trans nativeC
    rcases cSide sourceC with top | bottom
    · left
      intro port member
      let kept := deletion.portEquiv.symm port
      have originalMember := (fixedMember kept).mp
        (by simpa only [kept, Equiv.apply_symm_apply] using member)
      have sameSide : target.incidence.portSide port = source.incidence.portSide kept.val := by
        simpa only [kept, Equiv.apply_symm_apply] using deletion.portSide_map kept
      exact sameSide.trans (top kept.val originalMember)
    · right
      intro port member
      let kept := deletion.portEquiv.symm port
      have originalMember := (fixedMember kept).mp
        (by simpa only [kept, Equiv.apply_symm_apply] using member)
      have sameSide : target.incidence.portSide port = source.incidence.portSide kept.val := by
        simpa only [kept, Equiv.apply_symm_apply] using deletion.portSide_map kept
      exact sameSide.trans (bottom kept.val originalMember)
  · intro nativeO port member other otherMember different serial
    let kept := deletion.portEquiv.symm port
    let otherKept := deletion.portEquiv.symm other
    have sourceO : source.incidence.atomKind second.val = .O :=
      (deletion.atomKind_map second).symm.trans nativeO
    have originalMember := (fixedMember kept).mp
      (by simpa only [kept, Equiv.apply_symm_apply] using member)
    have originalOther := (fixedMember otherKept).mp
      (by simpa only [otherKept, Equiv.apply_symm_apply] using otherMember)
    have originalDifferent : kept.val ≠ otherKept.val := by
      intro equal
      exact different (deletion.portEquiv.symm.injective (Subtype.ext equal))
    exact oSerial sourceO kept.val originalMember otherKept.val originalOther originalDifferent
      ((retained_serial_iff deletion kept otherKept).mp
        (by simpa only [kept, otherKept, Equiv.apply_symm_apply] using serial))

private theorem one_step_raw_geometry_forward
    {source target : MoleculeData} (deletion : ODeletion source target)
    (full : source.IsFull)
    (first second : RetainedODeletionAtom deletion.site)
    (firstEnd secondEnd : RetainedODeletionPort deletion.site)
    (geometry :
      source.incidence.portAtom firstEnd.val = first.val ∧
      source.incidence.portAtom secondEnd.val = second.val ∧
      (source.incidence.pairPiece first.val second.val).IsFortyFour ∧
      (source.incidence.pairPiece first.val second.val).IsFreePort firstEnd.val ∧
      (source.incidence.pairPiece first.val second.val).IsFreePort secondEnd.val ∧
      (source.incidence.IsThirtyThreeAAfterFixing Finset.univ first.val second.val secondEnd.val ∨
        source.incidence.IsThirtyThreeAAfterFixing Finset.univ second.val first.val firstEnd.val) ∧
      (source.incidence.pairPiece first.val second.val).RegularAfterFixing firstEnd.val ∧
      (source.incidence.pairPiece first.val second.val).RegularAfterFixing secondEnd.val) :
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
        (deletion.portEquiv secondEnd) := by
  obtain ⟨ownerFirst, ownerSecond, shape, freeFirst, freeSecond, after, regularFirst, regularSecond⟩ := geometry
  obtain ⟨different, bond, degreeFirst, degreeSecond⟩ := pair_shape_fields shape
  have nativeShape : (target.incidence.pairPiece
      (deletion.atomEquiv first) (deletion.atomEquiv second)).IsFortyFour := by
    refine ⟨deletion.atomEquiv first, deletion.atomEquiv second, ?_, rfl,
      retained_pair_bond_forward deletion first second bond,
      (retained_pair_degree deletion first second first).trans degreeFirst,
      (retained_pair_degree deletion first second second).trans degreeSecond⟩
    intro same
    exact different (congrArg Subtype.val (deletion.atomEquiv.injective same))
  have sourceRegular := source.incidence.isRegular_of_isFull full
  have targetRegular := target.incidence.isRegular_of_isFull (deletion.target_isFull full)
  have nativeAfter :
      target.incidence.IsThirtyThreeAAfterFixing Finset.univ
          (deletion.atomEquiv first) (deletion.atomEquiv second) (deletion.portEquiv secondEnd) ∨
        target.incidence.IsThirtyThreeAAfterFixing Finset.univ
          (deletion.atomEquiv second) (deletion.atomEquiv first) (deletion.portEquiv firstEnd) := by
    rcases after with forward | backward
    · exact Or.inl (retained_raw_after_forward deletion sourceRegular targetRegular
        first second secondEnd ownerSecond forward)
    · exact Or.inr (retained_raw_after_forward deletion sourceRegular targetRegular
        second first firstEnd ownerFirst backward)
  exact ⟨(retained_owner_iff deletion firstEnd first).mpr ownerFirst,
    (retained_owner_iff deletion secondEnd second).mpr ownerSecond, nativeShape,
    retained_pair_free_forward deletion first second firstEnd freeFirst,
    retained_pair_free_forward deletion first second secondEnd freeSecond, nativeAfter,
    retained_regular_after_forward deletion first second firstEnd regularFirst,
    retained_regular_after_forward deletion first second secondEnd regularSecond⟩

/-- Forward raw whole-pair geometry at the actual retained atom and port names.
The original afterfix ambient is literally univ.erase of the original owner. -/
theorem q97_prefix_pair_raw_strong_geometry_preservation
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    source.IsFull →
    ∀ (first second : target.incidence.Atom) (firstEnd secondEnd : target.incidence.Port),
      (source.incidence.portAtom (q1218_actual_prefix_portEmbedding trace firstEnd) =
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
            (q1218_actual_prefix_portEmbedding trace secondEnd)) →
      target.incidence.portAtom firstEnd = first ∧
        target.incidence.portAtom secondEnd = second ∧
        (target.incidence.pairPiece first second).IsFortyFour ∧
        (target.incidence.pairPiece first second).IsFreePort firstEnd ∧
        (target.incidence.pairPiece first second).IsFreePort secondEnd ∧
        (target.incidence.IsThirtyThreeAAfterFixing Finset.univ first second secondEnd ∨
          target.incidence.IsThirtyThreeAAfterFixing Finset.univ second first firstEnd) ∧
        (target.incidence.pairPiece first second).RegularAfterFixing firstEnd ∧
        (target.incidence.pairPiece first second).RegularAfterFixing secondEnd := by
  induction trace with
  | done _ _ =>
      intro _full first second firstEnd secondEnd geometry
      exact geometry
  | step deletion rest ih =>
      intro full first second firstEnd secondEnd geometry
      have middleGeometry := one_step_raw_geometry_forward deletion full
        (deletion.atomEquiv.symm (rest.retainedAtomEmbedding first))
        (deletion.atomEquiv.symm (rest.retainedAtomEmbedding second))
        (deletion.portEquiv.symm (q1218_actual_prefix_portEmbedding rest firstEnd))
        (deletion.portEquiv.symm (q1218_actual_prefix_portEmbedding rest secondEnd))
        (by simpa only [ODeletionPrefix.retainedAtomEmbedding, q1218_actual_prefix_portEmbedding,
          Function.Embedding.coeFn_mk] using geometry)
      exact ih (deletion.target_isFull full) first second firstEnd secondEnd
        (by simpa only [Equiv.apply_symm_apply] using middleGeometry)

/-- Preserve the original uniform pair certificate and primitive relation on
the literal image of its whole support, using the same original ports and D.
Regular-contact hypotheses are the physical phase readback hypotheses. -/
theorem q97_prefix_uniform_strong_primitive_pair_preservation
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (full : source.IsFull) {d : ℕ} (D : source.incidence.SplittingData d)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (support : Set (Definition94Variables d source.incidence))
    (regular : ∀ state ∈ support, ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet D.eps)
    (first second : target.incidence.Atom)
    (certificate :
      source.incidence.ActualUniformStrongPairPorts D support
        (trace.retainedAtomEmbedding first) (trace.retainedAtomEmbedding second) ∧
      source.incidence.PrimitivePair source.layers
        (trace.retainedAtomEmbedding first) (trace.retainedAtomEmbedding second)) :
    target.incidence.ActualUniformStrongPairPorts (q1218_actual_prefix_splittingData trace D)
        (trace.stateTransport '' support) first second ∧
      target.incidence.PrimitivePair target.layers first second := by
  obtain ⟨uniform, primitive⟩ := certificate
  obtain ⟨different, originalFirst, originalSecond, ownerFirst, ownerSecond,
    shape, freeFirst, freeSecond, regularFirst, regularSecond, after, nearX, nearV⟩ := uniform
  obtain ⟨firstEnd, readFirst⟩ :=
    (q97_prefix_port_lift_iff_owner_lift trace originalFirst).mpr ⟨first, ownerFirst.symm⟩
  obtain ⟨secondEnd, readSecond⟩ :=
    (q97_prefix_port_lift_iff_owner_lift trace originalSecond).mpr ⟨second, ownerSecond.symm⟩
  have geometry := q97_prefix_pair_raw_strong_geometry_preservation trace full
    first second firstEnd secondEnd
    (by simpa only [readFirst, readSecond] using
      (show source.incidence.portAtom originalFirst = trace.retainedAtomEmbedding first ∧
        source.incidence.portAtom originalSecond = trace.retainedAtomEmbedding second ∧
        (source.incidence.pairPiece (trace.retainedAtomEmbedding first)
          (trace.retainedAtomEmbedding second)).IsFortyFour ∧
        (source.incidence.pairPiece (trace.retainedAtomEmbedding first)
          (trace.retainedAtomEmbedding second)).IsFreePort originalFirst ∧
        (source.incidence.pairPiece (trace.retainedAtomEmbedding first)
          (trace.retainedAtomEmbedding second)).IsFreePort originalSecond ∧
        (source.incidence.IsThirtyThreeAAfterFixing Finset.univ
            (trace.retainedAtomEmbedding first) (trace.retainedAtomEmbedding second) originalSecond ∨
          source.incidence.IsThirtyThreeAAfterFixing Finset.univ
            (trace.retainedAtomEmbedding second) (trace.retainedAtomEmbedding first) originalFirst) ∧
        (source.incidence.pairPiece (trace.retainedAtomEmbedding first)
          (trace.retainedAtomEmbedding second)).RegularAfterFixing originalFirst ∧
        (source.incidence.pairPiece (trace.retainedAtomEmbedding first)
          (trace.retainedAtomEmbedding second)).RegularAfterFixing originalSecond from
        ⟨ownerFirst, ownerSecond, shape, freeFirst, freeSecond, after, regularFirst, regularSecond⟩))
  obtain ⟨nativeOwnerFirst, nativeOwnerSecond, nativeShape, nativeFreeFirst,
    nativeFreeSecond, nativeAfter, nativeRegularFirst, nativeRegularSecond⟩ := geometry
  refine ⟨⟨?_, firstEnd, secondEnd, nativeOwnerFirst, nativeOwnerSecond,
    nativeShape, nativeFreeFirst, nativeFreeSecond, nativeRegularFirst, nativeRegularSecond,
    nativeAfter, ?_, ?_⟩, (q97_prefix_primitive_pair_iff trace first second).mpr primitive⟩
  · intro same
    exact different (congrArg trace.retainedAtomEmbedding same)
  · rintro _ ⟨state, member, rfl⟩
    rw [q1218_actual_prefix_portPhase trace presentations D.eps state (regular state member) firstEnd,
      q1218_actual_prefix_portPhase trace presentations D.eps state (regular state member) secondEnd]
    simpa only [readFirst, readSecond, SplittingData.epsOneMinusUpsilon,
      q1218_actual_prefix_splittingData] using nearX state member
  · rintro _ ⟨state, member, rfl⟩
    rw [q1218_actual_prefix_portPhase trace presentations D.eps state (regular state member) firstEnd,
      q1218_actual_prefix_portPhase trace presentations D.eps state (regular state member) secondEnd]
    simpa only [readFirst, readSecond, SplittingData.epsOneMinusUpsilon,
      q1218_actual_prefix_splittingData] using nearV state member

end
end Boltzmann.HardSphere
