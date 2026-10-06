module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeCurrentCutCForms
public import Boltzmann.Molecule.Definition83GeneralCutRegular
public import Boltzmann.Molecule.Cutting.AtomPorts

/-!
# Degrees in the actual realization of a current cut state

Cutting the complement of the current carrier gives the actual incidence
used here. At C-atoms the fixed-port predicate is preserved pointwise. At
O-atoms the actual endpoint convention can reverse a simple pair, so the
proof counts fixed ports by their original serial pairs instead. A broken
pair has an actual fixed-copy port, including at an inherited-end endpoint;
regularity supplies its free partner. No equality of individual O-port
forms, later deletion correspondence, or DOWN execution is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment OvSegment.AffectedSegmentPorts OvSegment.OriginalPortBridge
open OvSegment.OriginalCutIncidence OvSegment.OriginalCutArity
open OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath OvSegment.GeneralCutRegular
open Definition812OrderedCut

variable {M : RawIncidence}

private theorem currentCut_intact_port_form
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S : Finset M.Atom) {p : M.Port}
    (intact : M.SegmentIntact S (M.portEdge p)) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    N0.edgeForm (N0.portEdge p) = M.edgeForm (M.portEdge p) := by
  classical
  let segment := canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge p))
  have member : M.portEdge p ∈ segment.edges := by
    apply List.mem_toFinset.mp
    change M.portEdge p ∈
      (canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge p))).edges.toFinset
    rw [canonicalOriginalSegment_edges]
    exact M.mem_maximalOvSegmentOf (M.portEdge p)
  have atoms := M.segmentAtoms_congr (segment.sameMaximalOvSegment_firstEdge_of_mem member)
  have untouched : ¬ OriginalPortAffected hpath Sᶜ p := by
    intro affected
    obtain ⟨b, hb, selected⟩ := affected.2.1
    have incident : b ∈ M.segmentAtoms (M.portEdge p) := by
      rw [← atoms]
      exact hb
    exact (Finset.mem_compl.mp selected) (intact incident)
  change (generalCutRaw hpath hacyclic Sᶜ).edgeForm
    ((generalCutRaw hpath hacyclic Sᶜ).portEdge p) = _
  rw [generalCutRaw_portEdge_untouched hpath hacyclic Sᶜ p untouched,
    generalCutRaw_untouched_edgeForm]

private theorem currentCut_broken_pair_has_fixed
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S : Finset M.Atom) {p : M.Port} (hp : M.portAtom p ∈ S)
    (broken : ¬ M.SegmentIntact S (M.portEdge p)) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    N0.edgeForm (N0.portEdge p) = .nonemptyEnd .fixed ∨
      N0.edgeForm (N0.portEdge (M.serialPartner hpath p)) = .nonemptyEnd .fixed := by
  classical
  let segment := canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge p))
  have member : M.portEdge p ∈ segment.edges := by
    apply List.mem_toFinset.mp
    change M.portEdge p ∈
      (canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge p))).edges.toFinset
    rw [canonicalOriginalSegment_edges]
    exact M.mem_maximalOvSegmentOf (M.portEdge p)
  have atoms := M.segmentAtoms_congr (segment.sameMaximalOvSegment_firstEdge_of_mem member)
  have atPort : M.portAtom p ∈ M.segmentAtoms segment.firstEdge := by
    rw [atoms]
    exact M.portAtom_mem_segmentAtoms p
  obtain ⟨b, hb, outside⟩ :
      ∃ b, b ∈ M.segmentAtoms (M.portEdge p) ∧ b ∉ S := by
    by_contra noWitness
    apply broken
    intro b hb
    by_contra outside
    exact noWitness ⟨b, hb, outside⟩
  have affected : OriginalClassAffected hpath Sᶜ
      (M.maximalOvSegmentOf (M.portEdge p)) := by
    refine ⟨⟨b, ?_, Finset.mem_compl.mpr outside⟩,
      ⟨M.portAtom p, atPort, ?_⟩⟩
    · change b ∈ M.segmentAtoms segment.firstEdge
      rw [atoms]
      exact hb
    · intro selected
      exact (Finset.mem_compl.mp selected) hp
  let edgeClass : AffectedOriginalClass hpath Sᶜ :=
    ⟨M.maximalOvSegmentOf (M.portEdge p), affected⟩
  let maximal := canonicalOriginalSegment_isMaximal hpath edgeClass.val
  let nonempty := affectedClass_atoms_nonempty hpath Sᶜ edgeClass
  let selected := affectedClass_selected_nonempty hpath Sᶜ edgeClass
  let coordinates := atomBondCountIndexEquiv hpath hacyclic segment maximal nonempty
  let index := coordinates.symm ⟨M.portAtom p, atPort⟩
  let indices := originalSelectedIndices hpath hacyclic segment maximal nonempty Sᶜ
  let indicesNonempty :=
    originalSelectedIndices_nonempty hpath hacyclic segment maximal nonempty Sᶜ selected
  have indexAtom : (coordinates index).val = M.portAtom p := by
    exact congrArg Subtype.val (coordinates.apply_symm_apply ⟨M.portAtom p, atPort⟩)
  have unselected : index ∉ indices := by
    intro chosen
    have chosenAtom := (mem_originalSelectedIndices hpath hacyclic segment maximal
      nonempty Sᶜ index).mp chosen
    change (coordinates index).val ∈ Sᶜ at chosenAtom
    rw [indexAtom] at chosenAtom
    exact (Finset.mem_compl.mp chosenAtom) hp
  let fixed : Incidence.FixedCopy indices := ⟨index, unselected⟩
  let ordered := Incidence.fixedCopyPort indices indicesNonempty fixed
  let q := orderedOriginalBondPortEquiv hpath segment ordered
  have orderedAtom : ordered.val.1 = index := by
    dsimp only [ordered, Incidence.fixedCopyPort]
    split_ifs <;> rfl
  have qAtom : M.portAtom q.val = M.portAtom p := by
    have owner := orderedOriginalBondPortEquiv_atom hpath hacyclic segment
      maximal nonempty ordered
    change M.portAtom q.val = (coordinates ordered.val.1).val at owner
    rw [orderedAtom, indexAtom] at owner
    exact owner
  have qFixed : (generalCutRaw hpath hacyclic Sᶜ).edgeForm
      ((generalCutRaw hpath hacyclic Sᶜ).portEdge q.val) = .nonemptyEnd .fixed := by
    rw [generalCutRaw_portEdge_affected hpath hacyclic Sᶜ ⟨edgeClass, q⟩,
      generalCutRaw_edgeForm_named]
    change originalBondCutEdgeForm hpath hacyclic segment maximal nonempty Sᶜ selected
      (originalBondCutPortEdge hpath hacyclic segment maximal nonempty Sᶜ selected
        (orderedOriginalBondPortEquiv hpath segment ordered)) = _
    rw [originalBondCutPortEdge_apply_ordered]
    change EdgeFormData.edgeForm indices indicesNonempty
      (Incidence.portEdge indices indicesNonempty
        (Incidence.fixedCopyPort indices indicesNonempty fixed)) = _
    rw [Incidence.portEdge_fixedCopyPort]
    rfl
  have qMember : M.portEdge q.val ∈ segment.edges := by
    obtain ⟨bond, edgeEq⟩ := q.property
    rw [edgeEq]
    exact (OvSegment.mem_bondsInSegment segment bond.val).mp bond.property
  have sameLine : M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q.val) :=
    (segment.lineOfEdge_eq_firstEdge_of_mem member).trans
      (segment.lineOfEdge_eq_firstEdge_of_mem qMember).symm
  by_cases sameSide : M.portSide p = M.portSide q.val
  · have equal : p = q.val :=
      M.port_eq_of_same_atom_side_line hpath hacyclic qAtom.symm sameSide sameLine
    left
    change (generalCutRaw hpath hacyclic Sᶜ).edgeForm
      ((generalCutRaw hpath hacyclic Sᶜ).portEdge p) = _
    rw [equal]
    exact qFixed
  · have serial : M.SerialPortsAt p q.val := ⟨qAtom.symm, sameSide, sameLine⟩
    have equal : M.serialPartner hpath p = q.val :=
      M.serialPartner_unique hpath hacyclic
        (M.serialPortsAt_serialPartner hpath p) serial
    right
    change (generalCutRaw hpath hacyclic Sᶜ).edgeForm
      ((generalCutRaw hpath hacyclic Sᶜ).portEdge (M.serialPartner hpath p)) = _
    rw [equal]
    exact qFixed

/-- Section 14's fixed-end witnesses survive the actual complement cut
as the same original O-serial pair, even when the chosen fixed side flips. -/
theorem section14_currentCut_o_fixed_pair_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S : Finset M.Atom) {p : M.Port} (retained : M.portAtom p ∈ S)
    (kind : M.atomKind (M.portAtom p) = .O) :
    let N := generalCutIncidence hpath hacyclic Sᶜ
    (M.portForm S p = .nonemptyEnd .fixed ∨
      M.portForm S (M.serialPartner hpath p) = .nonemptyEnd .fixed) ↔
    (N.portForm S p = .nonemptyEnd .fixed ∨
      N.portForm S (M.serialPartner hpath p) = .nonemptyEnd .fixed) := by
  classical
  intro N
  let mate := M.serialPartner hpath p
  have serial : M.SerialPortsAt p mate := M.serialPortsAt_serialPartner hpath p
  have mateRetained : M.portAtom mate ∈ S := serial.1 ▸ retained
  have actual (q : M.Port) (hq : M.portAtom q ∈ S) :
      N.portForm S q = N.edgeForm (N.portEdge q) :=
    N.portForm_of_intact (p1218_currentCut_segmentIntact_on_remainder hpath hacyclic S hq)
  have sameSegment := M.sameMaximalOvSegment_of_serialPortsAt kind serial
  by_cases intact : M.SegmentIntact S (M.portEdge p)
  · have mateIntact := (M.segmentIntact_congr S sameSegment).mp intact
    have first : N.portForm S p = M.portForm S p :=
      (actual p retained).trans ((currentCut_intact_port_form hpath hacyclic S intact).trans
        (M.portForm_of_intact intact).symm)
    have second : N.portForm S mate = M.portForm S mate :=
      (actual mate mateRetained).trans ((currentCut_intact_port_form hpath hacyclic S mateIntact).trans
        (M.portForm_of_intact mateIntact).symm)
    change (_ ∨ M.portForm S mate = _) ↔ (_ ∨ N.portForm S mate = _)
    rw [first, second]
  · have mateBroken : ¬ M.SegmentIntact S (M.portEdge mate) :=
      fun h => intact ((M.segmentIntact_congr S sameSegment).mpr h)
    have oldPresent : M.portForm S p = .nonemptyEnd .fixed ∨
        M.portForm S mate = .nonemptyEnd .fixed := by
      cases side : M.portSide p with
      | bottom => exact Or.inl (M.portForm_of_broken_oAtom_bottom intact kind side)
      | top =>
          have mateSide : M.portSide mate = .bottom := by
            cases otherSide : M.portSide mate with
            | bottom => rfl
            | top => exact False.elim (serial.2.1 (side.trans otherSide.symm))
          exact Or.inr (M.portForm_of_broken_oAtom_bottom mateBroken (serial.1 ▸ kind) mateSide)
    have newPresent := currentCut_broken_pair_has_fixed hpath hacyclic S retained intact
    change N.edgeForm (N.portEdge p) = .nonemptyEnd .fixed ∨
      N.edgeForm (N.portEdge mate) = .nonemptyEnd .fixed at newPresent
    rw [← actual p retained, ← actual mate mateRetained] at newPresent
    exact ⟨fun _ => newPresent, fun _ => oldPresent⟩

private theorem currentCut_o_fixed_card
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (S : Finset M.Atom) {a : M.Atom} (ha : a ∈ S) (hO : M.atomKind a = .O) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    (N0.fixedPortsIn S a).card = (M.fixedPortsIn S a).card := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  let F : Finset M.Port := M.fixedPortsIn S a
  let G : Finset M.Port := N0.fixedPortsIn S a
  let partner := M.serialPartner hpath
  have memG (p : M.Port) : p ∈ G ↔
      M.portAtom p = a ∧ N0.portForm S p = .nonemptyEnd .fixed :=
    N0.mem_fixedPortsIn S a p
  have serial (p : M.Port) : M.SerialPortsAt p (partner p) :=
    M.serialPortsAt_serialPartner hpath p
  have involutive (p : M.Port) : partner (partner p) = p :=
    M.serialPartner_unique hpath hacyclic (serial (partner p))
      (M.serialPortsAt_symm (serial p))
  have injective : Function.Injective partner := by
    intro p q equal
    exact M.serialPartner_injective hpath hacyclic equal
  have actualForm (p : M.Port) (owner : M.portAtom p = a) :
      N0.portForm S p = N0.edgeForm (N0.portEdge p) :=
    N0.portForm_of_intact
      (p1218_currentCut_segmentIntact_on_remainder hpath hacyclic S (owner ▸ ha))
  have oldDisjoint : Disjoint F (F.image partner) := by
    apply Finset.disjoint_left.mpr
    intro p hp image
    obtain ⟨q, hq, equal⟩ := Finset.mem_image.mp image
    have fixedP := (M.mem_fixedPortsIn S a p).mp hp
    have fixedQ := (M.mem_fixedPortsIn S a q).mp hq
    have notFixed := M.portForm_serialPartner_ne_fixed hpath hacyclic hreg
      (fixedQ.1 ▸ ha) (fixedQ.1 ▸ hO) fixedQ.2
    apply notFixed
    change M.portForm S (partner q) = _
    rw [equal]
    exact fixedP.2
  have newDisjoint : Disjoint G (G.image partner) := by
    apply Finset.disjoint_left.mpr
    intro p hp image
    obtain ⟨q, hq, equal⟩ := Finset.mem_image.mp image
    have fixedP := (N0.mem_fixedPortsIn S a p).mp hp
    have fixedQ := (N0.mem_fixedPortsIn S a q).mp hq
    have qFixed : (generalCutRaw hpath hacyclic Sᶜ).edgeForm
        ((generalCutRaw hpath hacyclic Sᶜ).portEdge q) = .nonemptyEnd .fixed := by
      change N0.edgeForm (N0.portEdge q) = _
      rw [← actualForm q fixedQ.1]
      exact fixedQ.2
    obtain ⟨r, paired, freeForm⟩ := generalCutRaw_fixed_port_free_partner
      hpath hacyclic Sᶜ hreg q (fixedQ.1 ▸ hO) qFixed
    have partnerEq : partner q = r :=
      M.serialPartner_unique hpath hacyclic (serial q) paired
    have freeP : N0.edgeForm (N0.portEdge p) = .nonemptyEnd .free := by
      rw [← equal, partnerEq]
      exact freeForm
    have fixedEdge : N0.edgeForm (N0.portEdge p) = .nonemptyEnd .fixed := by
      rw [← actualForm p fixedP.1]
      exact fixedP.2
    have impossible := fixedEdge.symm.trans freeP
    cases impossible
  have pairPresence (p : M.Port) (owner : M.portAtom p = a) :
      (p ∈ F ∨ partner p ∈ F) ↔ (p ∈ G ∨ partner p ∈ G) := by
    have mateOwner : M.portAtom (partner p) = a := (serial p).1.symm.trans owner
    have law := section14_currentCut_o_fixed_pair_iff hpath hacyclic S (owner ▸ ha) (owner ▸ hO)
    simpa only [F, memG, M.mem_fixedPortsIn, owner, mateOwner, true_and] using law
  have imageMem (E : Finset M.Port) (p : M.Port) :
      p ∈ E.image partner ↔ partner p ∈ E := by
    constructor
    · intro image
      obtain ⟨q, hq, equal⟩ := Finset.mem_image.mp image
      have inverse : partner p = q := by rw [← equal, involutive]
      rw [inverse]
      exact hq
    · intro member
      exact Finset.mem_image.mpr ⟨partner p, member, involutive p⟩
  have sameUnion : F ∪ F.image partner = G ∪ G.image partner := by
    ext p
    rw [Finset.mem_union, Finset.mem_union, imageMem, imageMem]
    by_cases owner : M.portAtom p = a
    · exact pairPresence p owner
    · have mateOutside : M.portAtom (partner p) ≠ a :=
        fun mateOwner => owner ((serial p).1.trans mateOwner)
      simp only [F, M.mem_fixedPortsIn, memG, owner, mateOutside, false_and,
        or_self]
  have imageCardF : (F.image partner).card = F.card :=
    Finset.card_image_of_injective F injective
  have imageCardG : (G.image partner).card = G.card :=
    Finset.card_image_of_injective G injective
  have doubled := congrArg Finset.card sameUnion
  rw [Finset.card_union_of_disjoint oldDisjoint, Finset.card_union_of_disjoint newDisjoint,
    imageCardF, imageCardG] at doubled
  change G.card = F.card
  omega

/-- The actual cut of the complement realizes every surviving atom's
current degree. O-port orientations are compared by serial-pair counts,
without an equality premise for either individual form or degree. -/
theorem p1218_currentCut_degree
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular)
    (S : Finset M.Atom) {a : M.Atom} (ha : a ∈ S) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    N0.degreeIn S a = M.degreeIn S a := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  have fixedCard : (N0.fixedPortsIn S a).card = (M.fixedPortsIn S a).card := by
    cases kind : M.atomKind a with
    | C =>
        have same : (N0.fixedPortsIn S a : Finset M.Port) = M.fixedPortsIn S a := by
          apply Finset.ext
          intro p
          refine (N0.mem_fixedPortsIn S a p).trans ?_
          refine Iff.trans ?_ (M.mem_fixedPortsIn S a p).symm
          change (M.portAtom p = a ∧ N0.portForm S p = .nonemptyEnd .fixed) ↔
            (M.portAtom p = a ∧ M.portForm S p = .nonemptyEnd .fixed)
          refine and_congr_right fun owner => ?_
          exact p1218_currentCut_cPort_fixed_iff hpath hacyclic S
            (owner ▸ ha) (owner ▸ kind)
        exact congrArg Finset.card same
    | O => exact currentCut_o_fixed_card hpath hacyclic hreg S ha kind
  have oldSplit : (M.fixedPortsIn S a).card + M.degreeIn S a = (M.portsAtAtom a).card := by
    unfold fixedPortsIn degreeIn nonFixedPortsIn
    exact Finset.card_filter_add_card_filter_not (s := M.portsAtAtom a)
      (fun p => M.portForm S p = .nonemptyEnd .fixed)
  have newSplit : (N0.fixedPortsIn S a).card + N0.degreeIn S a =
      (M.portsAtAtom a).card := by
    change (N0.fixedPortsIn S a).card + N0.degreeIn S a = (N0.portsAtAtom a).card
    unfold fixedPortsIn degreeIn nonFixedPortsIn
    exact Finset.card_filter_add_card_filter_not (s := N0.portsAtAtom a)
      (fun p => N0.portForm S p = .nonemptyEnd .fixed)
  change N0.degreeIn S a = M.degreeIn S a
  omega

end Boltzmann.Molecule.RawIncidence
