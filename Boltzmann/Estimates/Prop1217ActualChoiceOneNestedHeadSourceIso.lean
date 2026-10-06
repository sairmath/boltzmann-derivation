module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNestedHeadReaders
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePieceForms
public import Boltzmann.Molecule.EdgeEquivOfPortKernel
public import Boltzmann.Molecule.LocalPortIncidenceEnds
public import Boltzmann.Molecule.Definition73IncidenceIsoRegularJoint
public import Boltzmann.Molecule.Definition73IncidenceIsoEpsilonFactor

/-!
# The same two-atom head under one actual co-singleton free cut

Literal atom and port decoders construct the nested carrier maps. The
two-atom port kernel is proved from the actual incident forms, opposite
bond partners, and uniqueness of an original port at its atom, side and
line. The complete empty carrier is transported separately.

The subsequent line, endpoint-layer and internal-link proofs retain the
same original data. No independent source law, no-links condition, or
old-line injectivity is a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutInheritedEnds
open RawIncidence.OvSegment.GeneralCutLayers
open TerminalFixedLine ActualDeletedFreeCutEdges ActualNativeFreeSpine

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem actual_port_form
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom)
    (port : (generalCutOutputData data wf A true).incidence.Port) :
    (generalCutOutputData data wf A true).incidence.edgeForm
        ((generalCutOutputData data wf A true).incidence.portEdge port) =
      data.incidence.piecePortForm Finset.univ A
        (generalCutOutputPortEquiv data wf A true port).val := by
  obtain ⟨_, _, forms, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  rw [forms]
  exact (p1218_selectedCut_actual_port_form data.incidence wf.linePathWellFormed
    wf.parentAcyclic A (of_decide_eq_true
      (generalCutOutputPortEquiv data wf A true port).property)).trans
        (CutComponent.piece_remainderOf_portForm data.incidence wf.linePathWellFormed
          wf.parentAcyclic regular Finset.univ A (of_decide_eq_true
            (generalCutOutputPortEquiv data wf A true port).property))

private theorem two_atom_edge_transfer
    (original source target : MoleculeData)
    (originalWF : original.WellFormed) (sourceWF : source.WellFormed)
    (targetWF : target.WellFormed)
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (ports : source.incidence.Port ≃ target.incidence.Port)
    (owner : ∀ port, target.incidence.portAtom (ports port) = atoms (source.incidence.portAtom port))
    (side : ∀ port, target.incidence.portSide (ports port) = source.incidence.portSide port)
    (forms : ∀ port, target.incidence.edgeForm (target.incidence.portEdge (ports port)) =
      source.incidence.edgeForm (source.incidence.portEdge port))
    (decode : source.incidence.Port → original.incidence.Port)
    (decodeInjective : Function.Injective decode)
    (decodeOwner : ∀ first second, source.incidence.portAtom first = source.incidence.portAtom second →
      original.incidence.portAtom (decode first) = original.incidence.portAtom (decode second))
    (decodeSide : ∀ port, source.incidence.portSide port = original.incidence.portSide (decode port))
    (sourceLine : ∀ first second, source.incidence.portEdge first = source.incidence.portEdge second →
      original.incidence.lineOfEdge (original.incidence.portEdge (decode first)) =
        original.incidence.lineOfEdge (original.incidence.portEdge (decode second)))
    (targetLine : ∀ first second, target.incidence.portEdge (ports first) = target.incidence.portEdge (ports second) →
      original.incidence.lineOfEdge (original.incidence.portEdge (decode first)) =
        original.incidence.lineOfEdge (original.incidence.portEdge (decode second)))
    (onlyTwo : ∀ first second third : source.incidence.Atom,
      first ≠ second → third ≠ first → third = second)
    (first second : source.incidence.Port)
    (shared : source.incidence.portEdge first = source.incidence.portEdge second) :
    target.incidence.portEdge (ports first) = target.incidence.portEdge (ports second) := by
  by_cases equal : first = second
  · rw [equal]
  have differentOwners : source.incidence.portAtom first ≠ source.incidence.portAtom second := by
    intro same
    exact equal (source.incidence.portEdge_injOn_portsAtAtom sourceWF.linePathWellFormed
      sourceWF.parentAcyclic (source.incidence.portAtom first)
      ((source.incidence.mem_portsAtAtom _ _).mpr rfl)
      ((source.incidence.mem_portsAtAtom _ _).mpr same.symm) shared)
  have differentSides : source.incidence.portSide second ≠ source.incidence.portSide first := by
    intro same
    exact equal (sourceWF.linePathWellFormed.eq_port_of_same_edge_on_side shared rfl same)
  have bond : source.incidence.edgeForm (source.incidence.portEdge first) = .bond := by
    cases form : source.incidence.edgeForm (source.incidence.portEdge first) with
    | bond => rfl
    | emptyEnd => exact (source.incidence.edgeForm_portEdge_ne_emptyEnd sourceWF.linePathWellFormed first form).elim
    | nonemptyEnd status =>
        have count := sourceWF.nonemptyEndsHaveOnePort (source.incidence.portEdge first) status form
        have same : first = second := Finset.card_le_one.mp count.le first
          ((source.incidence.mem_portsOfEdge _ _).mpr rfl) second
          ((source.incidence.mem_portsOfEdge _ _).mpr shared.symm)
        exact (equal same).elim
  have nativeBond : target.incidence.edgeForm (target.incidence.portEdge (ports first)) = .bond :=
    (forms first).trans bond
  obtain ⟨partner, partnerEdge, partnerSide⟩ :=
    target.incidence.exists_other_port_of_bond targetWF.linePathWellFormed nativeBond
  let oldPartner := ports.symm partner
  have partnerRead : ports oldPartner = partner := ports.apply_symm_apply partner
  have partnerOwnerNe : source.incidence.portAtom oldPartner ≠ source.incidence.portAtom first := by
    intro same
    have impossible := target.incidence.portAtom_ne_of_bond_ports targetWF.parentAcyclic
      nativeBond partnerEdge partnerSide
    apply impossible
    rw [← partnerRead, owner, owner, same]
  have partnerOwner : source.incidence.portAtom oldPartner = source.incidence.portAtom second :=
    onlyTwo _ _ _ differentOwners partnerOwnerNe
  have partnerSideEq : source.incidence.portSide oldPartner = source.incidence.portSide second := by
    have different : source.incidence.portSide oldPartner ≠ source.incidence.portSide first := by
      intro same
      apply partnerSide
      rw [← partnerRead, side, side, same]
    cases firstSide : source.incidence.portSide first <;>
      cases secondSide : source.incidence.portSide second <;>
      cases otherSide : source.incidence.portSide oldPartner <;> simp_all
  have oldLine := targetLine oldPartner first (by rw [partnerRead]; exact partnerEdge)
  have decoded : decode oldPartner = decode second :=
    original.incidence.port_eq_of_same_atom_side_line originalWF.linePathWellFormed
      originalWF.parentAcyclic (decodeOwner _ _ partnerOwner)
      ((decodeSide oldPartner).symm.trans (partnerSideEq.trans (decodeSide second)))
      (oldLine.trans (sourceLine first second shared))
  have partnerEq : partner = ports second := by
    rw [← partnerRead, decodeInjective decoded]
  exact partnerEdge.symm.trans (congrArg target.incidence.portEdge partnerEq)

/-- Selection on an original bottom is vacuous precisely on original empty
ends; it is never replaced by a count or by an empty-free assumption. -/
private def originalBottomSelected (data : MoleculeData)
    (A : Finset data.incidence.Atom) (endEdge : data.incidence.BottomEnd) : Prop :=
  ∀ port : data.incidence.Port, data.incidence.portEdge port = endEdge.val →
    data.incidence.portAtom port ∈ A

private theorem bottom_selected_cut_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (endEdge : data.incidence.BottomEnd) :
    GeneralCutEdgeFree data wf A
        (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A endEdge).val ↔
      originalBottomSelected data A endEdge := by
  unfold GeneralCutEdgeFree originalBottomSelected
  apply forall_congr'
  intro port
  exact imp_congr
    (generalCutRetainedEnd_portEdge_iff wf.linePathWellFormed wf.parentAcyclic A
      ⟨endEdge.val, ((data.incidence.isBottomEnd_iff _).mp endEdge.property).1⟩ port) Iff.rfl

private def actualBottomLift
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (endEdge : data.incidence.BottomEnd)
    (selected : originalBottomSelected data A endEdge) :
    (generalCutOutputData data wf A true).incidence.BottomEnd :=
  (generalCutOutputRealization data wf A true).bottomEndEquiv
    ⟨generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A endEdge,
      (generalCutOutput_component_mem_iff data wf A true _).mpr
        (decide_eq_true ((bottom_selected_cut_iff data wf A endEdge).mpr selected))⟩

private theorem actualBottomLift_port_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (endEdge : data.incidence.BottomEnd)
    (selected : originalBottomSelected data A endEdge)
    (port : (generalCutOutputData data wf A true).incidence.Port) :
    (generalCutOutputData data wf A true).incidence.portEdge port =
        (actualBottomLift data wf A endEdge selected).val ↔
      data.incidence.portEdge (generalCutOutputPortEquiv data wf A true port).val = endEdge.val := by
  let r := generalCutOutputRealization data wf A true
  let old := r.portEquiv.symm port
  have read : old.val = (generalCutOutputPortEquiv data wf A true port).val := rfl
  have mapped := r.portEdge_map old
  rw [r.portEquiv.apply_symm_apply] at mapped
  rw [mapped, actualBottomLift, r.bottomEndEquiv_edge,
    r.edgeEquiv.injective.eq_iff, Subtype.ext_iff]
  change (generalCutData data wf A).incidence.portEdge old.val =
      (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A endEdge).val ↔ _
  rw [read]
  exact generalCutRetainedEnd_portEdge_iff wf.linePathWellFormed wf.parentAcyclic A
    ⟨endEdge.val, ((data.incidence.isBottomEnd_iff _).mp endEdge.property).1⟩ _

private theorem actualBottomLift_layer
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (endEdge : data.incidence.BottomEnd)
    (selected : originalBottomSelected data A endEdge) :
    ((generalCutOutputData data wf A true).layers.startLayerOfBottomEnd
      (actualBottomLift data wf A endEdge selected)).val =
      (data.layers.startLayerOfBottomEnd endEdge).val := by
  let r := generalCutOutputRealization data wf A true
  unfold LayerData.startLayerOfBottomEnd
  rw [actualBottomLift, r.bottomEndEquiv_edge, r.lineOfEdge_map, r.startLayer_map]
  simp only [AtomLayer.val_cast, ComponentRestrictionEdge.line]
  exact congrArg Subtype.val (generalCutLayers_start_retained wf.linePathWellFormed
    wf.parentAcyclic A data.layers endEdge)

private def originalLinkSelected (data : MoleculeData)
    (A : Finset data.incidence.Atom) (link : data.incidence.Link) : Prop :=
  ∀ endEdge : data.incidence.BottomEnd, endEdge ∈ data.links.linkEnds link →
    originalBottomSelected data A endEdge

private theorem actual_link_internal_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (link : data.incidence.Link) :
    (generalCutData data wf A).InitialLinkInternalToMoleculeComponents
        (generalCutOutputComponents data wf A true) link ↔
      originalLinkSelected data A link := by
  constructor
  · intro internal endEdge member
    apply (bottom_selected_cut_iff data wf A endEdge).mp
    apply of_decide_eq_true
    apply (generalCutOutput_component_mem_iff data wf A true _).mp
    apply internal
    change generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A endEdge ∈
      (generalCutLinks data wf A).linkEnds link
    rw [generalCutLinks_linkEnds]
    exact Sym2.mem_map.mpr ⟨endEdge, member, rfl⟩
  · intro selected endEdge member
    change endEdge ∈ (generalCutLinks data wf A).linkEnds link at member
    rw [generalCutLinks_linkEnds] at member
    obtain ⟨original, atLink, rfl⟩ := Sym2.mem_map.mp member
    exact (generalCutOutput_component_mem_iff data wf A true _).mpr
      (decide_eq_true ((bottom_selected_cut_iff data wf A original).mpr (selected original atLink)))

private def actualLinkOriginalEquiv
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) :
    (generalCutOutputData data wf A true).incidence.Link ≃
      {link : data.incidence.Link // originalLinkSelected data A link} :=
  (generalCutOutputRealization data wf A true).linkEquiv.symm.trans
    (Equiv.subtypeEquivRight (fun link =>
      ((generalCutData data wf A).mem_initialLinksInternalToMoleculeComponents_iff
        (generalCutOutputComponents data wf A true) link).trans
          (actual_link_internal_iff data wf A link)))

private theorem actualLinkOriginalEquiv_ends
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (link : (generalCutOutputData data wf A true).incidence.Link) :
    (generalCutOutputData data wf A true).links.linkEnds link =
      Sym2.map (fun endEdge : {endEdge : data.incidence.BottomEnd //
        endEdge ∈ data.links.linkEnds (actualLinkOriginalEquiv data wf A link).val} =>
          actualBottomLift data wf A endEdge.val
            ((actualLinkOriginalEquiv data wf A link).property endEdge.val endEdge.property))
        ((data.links.linkEnds (actualLinkOriginalEquiv data wf A link).val).attachWith (fun _ member => member)) := by
  let r := generalCutOutputRealization data wf A true
  let old := r.linkEquiv.symm link
  have mapped := r.linkEnds_map old
  rw [r.linkEquiv.apply_symm_apply] at mapped
  rw [mapped]
  change Sym2.map r.bottomEndEquiv old.linkEnds = _
  have oldEnds : old.linkEnds =
      Sym2.map (fun endEdge : {endEdge : data.incidence.BottomEnd //
        endEdge ∈ data.links.linkEnds old.val} =>
          (⟨generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A endEdge.val,
            (generalCutOutput_component_mem_iff data wf A true _).mpr
              (decide_eq_true ((bottom_selected_cut_iff data wf A endEdge.val).mpr
                ((actualLinkOriginalEquiv data wf A link).property endEdge.val endEdge.property)))⟩ :
              ComponentRestrictionBottomEnd (generalCutData data wf A)
                (generalCutOutputComponents data wf A true)))
        ((data.links.linkEnds old.val).attachWith (fun _ member => member)) := by
    apply Sym2.map.injective (f := fun endEdge :
      ComponentRestrictionBottomEnd (generalCutData data wf A)
        (generalCutOutputComponents data wf A true) => endEdge.val)
      (fun _ _ same => Subtype.ext same)
    rw [ComponentRestrictionLink.linkEnds_map_val, Sym2.map_map]
    change (generalCutLinks data wf A).linkEnds old.val = _
    rw [generalCutLinks_linkEnds]
    have attachedMap (pair : Sym2 data.incidence.BottomEnd) :
        Sym2.map (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A) pair =
          Sym2.map (fun endEdge : {endEdge : data.incidence.BottomEnd // endEdge ∈ pair} =>
            generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A endEdge.val)
              (pair.attachWith (fun _ member => member)) := by
      cases pair
      rfl
    change Sym2.map (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A)
      (data.links.linkEnds old.val) =
        Sym2.map (fun endEdge : {endEdge : data.incidence.BottomEnd //
          endEdge ∈ data.links.linkEnds old.val} =>
            generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A endEdge.val)
              ((data.links.linkEnds old.val).attachWith (fun _ member => member))
    exact attachedMap (data.links.linkEnds old.val)
  rw [oldEnds, Sym2.map_map]
  rfl

private theorem actualLinkOriginalEquiv_endpoint
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (link : (generalCutOutputData data wf A true).incidence.Link)
    (endEdge : (generalCutOutputData data wf A true).incidence.BottomEnd)
    (member : endEdge ∈ (generalCutOutputData data wf A true).links.linkEnds link) :
    ∃ original : data.incidence.BottomEnd,
      ∃ atLink : original ∈ data.links.linkEnds (actualLinkOriginalEquiv data wf A link).val,
        actualBottomLift data wf A original
          ((actualLinkOriginalEquiv data wf A link).property original atLink) = endEdge := by
  rw [actualLinkOriginalEquiv_ends] at member
  obtain ⟨original, atPair, equal⟩ := Sym2.mem_map.mp member
  exact ⟨original.val, original.property, equal⟩

private theorem actualLinkOriginalEquiv_lift_member
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (link : (generalCutOutputData data wf A true).incidence.Link)
    (original : data.incidence.BottomEnd)
    (member : original ∈ data.links.linkEnds (actualLinkOriginalEquiv data wf A link).val) :
    actualBottomLift data wf A original
        ((actualLinkOriginalEquiv data wf A link).property original member) ∈
      (generalCutOutputData data wf A true).links.linkEnds link := by
  rw [actualLinkOriginalEquiv_ends]
  let pair := data.links.linkEnds (actualLinkOriginalEquiv data wf A link).val
  let attached : Sym2 {endEdge : data.incidence.BottomEnd // endEdge ∈ pair} :=
    pair.attachWith (fun _ member => member)
  have atAttach : (⟨original, member⟩ : {endEdge : data.incidence.BottomEnd // endEdge ∈ pair}) ∈ attached := by
    have mapped : original ∈ Sym2.map Subtype.val attached := by
      rw [Sym2.attachWith_map_subtypeVal]
      exact member
    obtain ⟨endEdge, atPair, equal⟩ := Sym2.mem_map.mp mapped
    have same : endEdge = ⟨original, member⟩ := Subtype.ext equal
    rwa [same] at atPair
  exact Sym2.mem_map.mpr ⟨⟨original, member⟩, atAttach, rfl⟩

private abbrev SideEnd (M : RawIncidence) (side : Side) :=
  {edge : M.Edge // M.IsEndOnSide side edge}

private def sideEndLayer (data : MoleculeData) (side : Side)
    (endEdge : SideEnd data.incidence side) : Option ℕ :=
  match side with
  | .bottom => some (data.layers.startLayerOfBottomEnd endEdge).val
  | .top => FinishLayer.exactCode (data.layers.finishLayerOfTopEnd endEdge)

private def sideEndEmbedding (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Side) :
    SideEnd data.incidence side ↪ SideEnd (generalCutData data wf A).incidence side :=
  match side with
  | .bottom => generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A
  | .top => generalCutTopEndEmbedding wf.linePathWellFormed wf.parentAcyclic A

private def originalSideEndSelected (data : MoleculeData)
    (A : Finset data.incidence.Atom) (side : Side) (endEdge : SideEnd data.incidence side) : Prop :=
  ∀ port : data.incidence.Port, data.incidence.portEdge port = endEdge.val →
    data.incidence.portAtom port ∈ A

private theorem side_selected_cut_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Side) (endEdge : SideEnd data.incidence side) :
    GeneralCutEdgeFree data wf A (sideEndEmbedding data wf A side endEdge).val ↔
      originalSideEndSelected data A side endEdge := by
  unfold GeneralCutEdgeFree originalSideEndSelected
  apply forall_congr'
  intro port
  cases side <;> exact imp_congr
    (generalCutRetainedEnd_portEdge_iff wf.linePathWellFormed wf.parentAcyclic A
      ⟨endEdge.val, ((data.incidence.isEndOnSide_iff _ _).mp endEdge.property).1⟩ port) Iff.rfl

private def actualSideEndLift
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Side) (endEdge : SideEnd data.incidence side)
    (selected : originalSideEndSelected data A side endEdge) :
    SideEnd (generalCutOutputData data wf A true).incidence side := by
  cases side
  · exact (generalCutOutputRealization data wf A true).bottomEndEquiv
      ⟨generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A endEdge,
        (generalCutOutput_component_mem_iff data wf A true _).mpr
          (decide_eq_true ((side_selected_cut_iff data wf A .bottom endEdge).mpr selected))⟩
  · exact (generalCutOutputRealization data wf A true).topEndEquiv
      ⟨generalCutTopEndEmbedding wf.linePathWellFormed wf.parentAcyclic A endEdge,
        (generalCutOutput_component_mem_iff data wf A true _).mpr
          (decide_eq_true ((side_selected_cut_iff data wf A .top endEdge).mpr selected))⟩

private theorem actualSideEndLift_decode
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Side) (endEdge : SideEnd data.incidence side)
    (selected : originalSideEndSelected data A side endEdge) :
    (generalCutOutputEdgeEquiv data wf A true (actualSideEndLift data wf A side endEdge selected).val).val =
      (sideEndEmbedding data wf A side endEdge).val := by
  let r := generalCutOutputRealization data wf A true
  cases side
  · change (r.edgeEquiv.symm (r.bottomEndEquiv _).val).val = _
    rw [r.bottomEndEquiv_edge, Equiv.symm_apply_apply]
    rfl
  · change (r.edgeEquiv.symm (r.topEndEquiv _).val).val = _
    rw [r.topEndEquiv_edge, Equiv.symm_apply_apply]
    rfl

private theorem actualSideEndLift_form
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Side) (endEdge : SideEnd data.incidence side)
    (selected : originalSideEndSelected data A side endEdge) :
    (generalCutOutputData data wf A true).incidence.edgeForm
        (actualSideEndLift data wf A side endEdge selected).val = data.incidence.edgeForm endEdge.val := by
  rw [← generalCutOutputEdgeEquiv_edgeForm, actualSideEndLift_decode]
  cases side
  · exact generalCutBottomEndEmbedding_form wf.linePathWellFormed wf.parentAcyclic A endEdge
  · exact generalCutTopEndEmbedding_form wf.linePathWellFormed wf.parentAcyclic A endEdge

private theorem actualSideEndLift_port_iff
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Side) (endEdge : SideEnd data.incidence side)
    (selected : originalSideEndSelected data A side endEdge)
    (port : (generalCutOutputData data wf A true).incidence.Port) :
    (generalCutOutputData data wf A true).incidence.portEdge port =
        (actualSideEndLift data wf A side endEdge selected).val ↔
      data.incidence.portEdge (generalCutOutputPortEquiv data wf A true port).val = endEdge.val := by
  let r := generalCutOutputRealization data wf A true
  let old := r.portEquiv.symm port
  have read : old.val = (generalCutOutputPortEquiv data wf A true port).val := rfl
  have mapped := r.portEdge_map old
  rw [r.portEquiv.apply_symm_apply] at mapped
  have decoded : (r.edgeEquiv.symm (actualSideEndLift data wf A side endEdge selected).val).val =
      (sideEndEmbedding data wf A side endEdge).val := actualSideEndLift_decode data wf A side endEdge selected
  have kernel : (generalCutOutputData data wf A true).incidence.portEdge port =
      (actualSideEndLift data wf A side endEdge selected).val ↔
      (generalCutData data wf A).incidence.portEdge old.val =
        (sideEndEmbedding data wf A side endEdge).val := by
    rw [mapped, ← r.edgeEquiv.apply_symm_apply (actualSideEndLift data wf A side endEdge selected).val,
      r.edgeEquiv.injective.eq_iff]
    exact Subtype.ext_iff.trans (by rw [decoded]; exact Iff.rfl)
  rw [kernel, read]
  cases side <;> exact generalCutRetainedEnd_portEdge_iff wf.linePathWellFormed wf.parentAcyclic A
    ⟨endEdge.val, ((data.incidence.isEndOnSide_iff _ _).mp endEdge.property).1⟩ _

private theorem actualSideEndLift_layer
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Side) (endEdge : SideEnd data.incidence side)
    (selected : originalSideEndSelected data A side endEdge) :
    sideEndLayer (generalCutOutputData data wf A true) side
        (actualSideEndLift data wf A side endEdge selected) = sideEndLayer data side endEdge := by
  let r := generalCutOutputRealization data wf A true
  cases side
  · apply congrArg some
    unfold LayerData.startLayerOfBottomEnd
    rw [actualSideEndLift, r.bottomEndEquiv_edge, r.lineOfEdge_map, r.startLayer_map]
    simp only [AtomLayer.val_cast, ComponentRestrictionEdge.line]
    exact congrArg Subtype.val (generalCutLayers_start_retained wf.linePathWellFormed
      wf.parentAcyclic A data.layers endEdge)
  · change FinishLayer.exactCode _ = FinishLayer.exactCode _
    unfold LayerData.finishLayerOfTopEnd
    rw [actualSideEndLift, r.topEndEquiv_edge, r.lineOfEdge_map, r.finishLayer_map]
    simp only [FinishLayer.exactCode_cast, ComponentRestrictionEdge.line]
    exact congrArg FinishLayer.exactCode (generalCutLayers_finish_retained wf.linePathWellFormed
      wf.parentAcyclic A data.layers endEdge)

private theorem actualSideEndLift_empty_read
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Side) (endEdge : SideEnd data.incidence side)
    (selected : originalSideEndSelected data A side endEdge)
    (empty : data.incidence.edgeForm endEdge.val = .emptyEnd) :
    (freeCutEmptyOriginalEquiv data wf A
      ⟨(actualSideEndLift data wf A side endEdge selected).val,
        (actualSideEndLift_form data wf A side endEdge selected).trans empty⟩).val = endEdge.val := by
  let star : Definition73StarEdge (generalCutOutputData data wf A true).incidence :=
    ⟨(actualSideEndLift data wf A side endEdge selected).val,
      (RawIncidence.mem_starEdges _ _).mpr (Or.inr (Or.inr
        ((actualSideEndLift_form data wf A side endEdge selected).trans empty)))⟩
  change (MoleculeData.GeneralCutOutputVolume.generalCutOutputOriginalStarSumEquiv data wf A
    (Sum.inl star)).val = _
  let untouched := generalCutEndUntouched wf.linePathWellFormed A
    ⟨endEdge.val, ((data.incidence.isEndOnSide_iff _ _).mp endEdge.property).1⟩
  have whole : MoleculeData.GeneralCutOutputCarriers.generalCutOutputStarSumEquiv data wf A
      (Sum.inl star) =
      RawIncidence.OvSegment.GeneralCutStarData.generalCutStarNamedEquiv
        wf.linePathWellFormed wf.parentAcyclic A
          ⟨Sum.inl untouched, by change data.incidence.edgeForm endEdge.val ≠ .nonemptyEnd .fixed; rw [empty]; decide⟩ := by
    apply Subtype.ext
    rw [generalCutOutputStarSumEquiv_inl_val, actualSideEndLift_decode]
    cases side <;> rfl
  change (RawIncidence.OvSegment.GeneralCutStarData.generalCutStarEdgeEquiv
    wf.linePathWellFormed wf.parentAcyclic A
      (MoleculeData.GeneralCutOutputCarriers.generalCutOutputStarSumEquiv data wf A
        (Sum.inl star))).val = _
  rw [whole]
  exact RawIncidence.OvSegment.GeneralCutStarData.generalCutStarEdgeEquiv_untouched
    wf.linePathWellFormed wf.parentAcyclic A untouched
      (by change data.incidence.edgeForm endEdge.val ≠ .nonemptyEnd .fixed; rw [empty]; decide)

private def originalSideEndAtPort
    (data : MoleculeData) (wf : data.WellFormed) (side : Side)
    (port : data.incidence.Port) (atSide : data.incidence.portSide port = side)
    (nonbond : data.incidence.edgeForm (data.incidence.portEdge port) ≠ .bond) :
    SideEnd data.incidence side := by
  refine ⟨data.incidence.portEdge port, (data.incidence.isEndOnSide_iff _ _).mpr ?_⟩
  refine ⟨(data.incidence.mem_endEdges _).mpr ?_, Or.inr ⟨port,
    (data.incidence.mem_portsOfEdge _ _).mpr rfl, atSide⟩⟩
  cases form : data.incidence.edgeForm (data.incidence.portEdge port) with
  | bond => exact (nonbond form).elim
  | emptyEnd => exact (data.incidence.edgeForm_portEdge_ne_emptyEnd wf.linePathWellFormed port form).elim
  | nonemptyEnd status =>
      cases status with
      | free => exact Or.inl rfl
      | fixed => exact Or.inr (Or.inl rfl)

private theorem originalSideEndAtPort_selected
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (side : Side) (port : data.incidence.Port) (atSide : data.incidence.portSide port = side)
    (nonbond : data.incidence.edgeForm (data.incidence.portEdge port) ≠ .bond)
    (selected : data.incidence.portAtom port ∈ A) :
    originalSideEndSelected data A side (originalSideEndAtPort data wf side port atSide nonbond) := by
  intro other incident
  have card := data.incidence.card_portsOfEdge_le_one_of_mem_endEdges wf.linePathWellFormed
    ((data.incidence.isEndOnSide_iff _ _).mp
      (originalSideEndAtPort data wf side port atSide nonbond).property).1
  have same : other = port := Finset.card_le_one.mp card other
    ((data.incidence.mem_portsOfEdge _ _).mpr incident) port
    ((data.incidence.mem_portsOfEdge _ _).mpr rfl)
  rwa [same]

private theorem actualAtomLayer_read
    (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom)
    (atom : (generalCutOutputData data wf A true).incidence.Atom) :
    ((generalCutOutputData data wf A true).layers.atomLayer atom).val =
      (data.layers.atomLayer (generalCutOutputAtomEquiv data wf A true atom).val).val := by
  let r := generalCutOutputRealization data wf A true
  have mapped := r.atomLayer_map (r.atomEquiv.symm atom)
  rw [r.atomEquiv.apply_symm_apply] at mapped
  exact congrArg Subtype.val mapped

private theorem actualSideEnd_layer_of_bond
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (side : Side) (endEdge : SideEnd (generalCutOutputData data wf A true).incidence side)
    (port : (generalCutOutputData data wf A true).incidence.Port)
    (incident : (generalCutOutputData data wf A true).incidence.portEdge port = endEdge.val)
    (atSide : (generalCutOutputData data wf A true).incidence.portSide port = side)
    (bond : data.incidence.edgeForm
      (data.incidence.portEdge (generalCutOutputPortEquiv data wf A true port).val) = .bond) :
    sideEndLayer (generalCutOutputData data wf A true) side endEdge =
      some (data.layers.atomLayer
        (data.incidence.portAtom (generalCutOutputPortEquiv data wf A true port).val)).val := by
  let r := generalCutOutputRealization data wf A true
  let oldPort := r.portEquiv.symm port
  have oldPortRead : oldPort.val = (generalCutOutputPortEquiv data wf A true port).val := rfl
  have portSide := r.portSide_map oldPort
  rw [r.portEquiv.apply_symm_apply, atSide] at portSide
  cases side
  · let oldEnd := r.bottomEndEquiv.symm endEdge
    have edgeDecode := r.bottomEndEquiv_edge oldEnd
    rw [r.bottomEndEquiv.apply_symm_apply] at edgeDecode
    have oldIncident : (generalCutData data wf A).incidence.portEdge oldPort.val = oldEnd.val.val := by
      have mapped := r.portEdge_map oldPort
      rw [r.portEquiv.apply_symm_apply, incident, edgeDecode] at mapped
      exact congrArg Subtype.val (r.edgeEquiv.injective mapped.symm)
    have newEnd : ¬ ∃ original : data.incidence.BottomEnd,
        generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic A original = oldEnd.val := by
      rintro ⟨original, equal⟩
      have originalIncident := (generalCutRetainedEnd_portEdge_iff wf.linePathWellFormed
        wf.parentAcyclic A ⟨original.val, ((data.incidence.isBottomEnd_iff _).mp original.property).1⟩
          oldPort.val).mp (oldIncident.trans (congrArg Subtype.val equal).symm)
      have endForm := (data.incidence.mem_endEdges _).mp
        ((data.incidence.isBottomEnd_iff _).mp original.property).1
      rw [← originalIncident, oldPortRead, bond] at endForm
      rcases endForm with impossible | impossible | impossible <;> cases impossible
    have layer : ((generalCutOutputData data wf A true).layers.startLayerOfBottomEnd endEdge).val =
        ((generalCutData data wf A).layers.startLayerOfBottomEnd oldEnd.val).val := by
      unfold LayerData.startLayerOfBottomEnd
      rw [edgeDecode, r.lineOfEdge_map, r.startLayer_map]
      simp only [AtomLayer.val_cast, ComponentRestrictionEdge.line]
    change some _ = some _
    rw [layer]
    exact congrArg (fun value : AtomLayer data.layers.bounds => some value.val)
      (generalCutLayers_start_new wf.linePathWellFormed wf.parentAcyclic A data.layers oldEnd.val newEnd
        (data.incidence.portAtom oldPort.val)
        ((generalCutData data wf A).incidence.edgeAtAtomOnSide_iff _ _ _ |>.mpr
          ⟨oldPort.val, rfl, portSide.symm, oldIncident⟩))
  · let oldEnd := r.topEndEquiv.symm endEdge
    have edgeDecode := r.topEndEquiv_edge oldEnd
    rw [r.topEndEquiv.apply_symm_apply] at edgeDecode
    have oldIncident : (generalCutData data wf A).incidence.portEdge oldPort.val = oldEnd.val.val := by
      have mapped := r.portEdge_map oldPort
      rw [r.portEquiv.apply_symm_apply, incident, edgeDecode] at mapped
      exact congrArg Subtype.val (r.edgeEquiv.injective mapped.symm)
    have newEnd : ¬ ∃ original : data.incidence.TopEnd,
        generalCutTopEndEmbedding wf.linePathWellFormed wf.parentAcyclic A original = oldEnd.val := by
      rintro ⟨original, equal⟩
      have originalIncident := (generalCutRetainedEnd_portEdge_iff wf.linePathWellFormed
        wf.parentAcyclic A ⟨original.val, ((data.incidence.isTopEnd_iff _).mp original.property).1⟩
          oldPort.val).mp (oldIncident.trans (congrArg Subtype.val equal).symm)
      have endForm := (data.incidence.mem_endEdges _).mp
        ((data.incidence.isTopEnd_iff _).mp original.property).1
      rw [← originalIncident, oldPortRead, bond] at endForm
      rcases endForm with impossible | impossible | impossible <;> cases impossible
    have layer : FinishLayer.exactCode ((generalCutOutputData data wf A true).layers.finishLayerOfTopEnd endEdge) =
        FinishLayer.exactCode ((generalCutData data wf A).layers.finishLayerOfTopEnd oldEnd.val) := by
      unfold LayerData.finishLayerOfTopEnd
      rw [edgeDecode, r.lineOfEdge_map, r.finishLayer_map]
      simp only [FinishLayer.exactCode_cast, ComponentRestrictionEdge.line]
    change FinishLayer.exactCode _ = some _
    rw [layer]
    have assigned := generalCutLayers_finish_new wf.linePathWellFormed wf.parentAcyclic A data.layers
      oldEnd.val newEnd (data.incidence.portAtom oldPort.val)
      ((generalCutData data wf A).incidence.edgeAtAtomOnSide_iff _ _ _ |>.mpr
        ⟨oldPort.val, rfl, portSide.symm, oldIncident⟩)
    change FinishLayer.exactCode
      ((generalCutLayers wf.linePathWellFormed wf.parentAcyclic A data.layers).finishLayerOfTopEnd
        oldEnd.val) = some _
    rw [assigned]
    rfl

private theorem actualSideEnd_eq_lift_of_nonbond
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (side : Side) (endEdge : SideEnd (generalCutOutputData data wf A true).incidence side)
    (port : (generalCutOutputData data wf A true).incidence.Port)
    (incident : (generalCutOutputData data wf A true).incidence.portEdge port = endEdge.val)
    (atSide : (generalCutOutputData data wf A true).incidence.portSide port = side)
    (nonbond : data.incidence.edgeForm
      (data.incidence.portEdge (generalCutOutputPortEquiv data wf A true port).val) ≠ .bond) :
    let oldPort := (generalCutOutputPortEquiv data wf A true port).val
    let oldSide : data.incidence.portSide oldPort = side :=
      (p1218_actual_output_literal_decoders data wf A true).2.2.2.1 port |>.symm.trans atSide
    let oldEnd := originalSideEndAtPort data wf side oldPort oldSide nonbond
    let selected := originalSideEndAtPort_selected data wf A side oldPort oldSide nonbond
      (of_decide_eq_true (generalCutOutputPortEquiv data wf A true port).property)
    endEdge = actualSideEndLift data wf A side oldEnd selected := by
  intro oldPort oldSide oldEnd selected
  apply Subtype.ext
  exact incident.symm.trans ((actualSideEndLift_port_iff data wf A side oldEnd selected port).mpr rfl)

private theorem actualLinkOriginalEquiv_ends_pmap
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (link : (generalCutOutputData data wf A true).incidence.Link) :
    (generalCutOutputData data wf A true).links.linkEnds link =
      (data.links.linkEnds (actualLinkOriginalEquiv data wf A link).val).pmap
        (fun endEdge selected => actualBottomLift data wf A endEdge selected)
        (actualLinkOriginalEquiv data wf A link).property := by
  rw [actualLinkOriginalEquiv_ends]
  have pairMap (pair : Sym2 data.incidence.BottomEnd)
      (allSelected : ∀ endEdge ∈ pair, originalBottomSelected data A endEdge) :
      Sym2.map (fun endEdge : {endEdge : data.incidence.BottomEnd // endEdge ∈ pair} =>
        actualBottomLift data wf A endEdge.val (allSelected endEdge.val endEdge.property))
          (pair.attachWith (fun _ member => member)) =
        pair.pmap (fun endEdge selected => actualBottomLift data wf A endEdge selected)
          allSelected := by
    cases pair
    rfl
  exact pairMap _ (actualLinkOriginalEquiv data wf A link).property

section Pair

variable (data : MoleculeData) (wf : data.WellFormed)
  (site n n' : data.incidence.Atom)

local notation "M" => data.incidence
local notation "U" => (Finset.univ.erase site : Finset data.incidence.Atom)
local notation "H" => insert n (Singleton.singleton n' : Finset data.incidence.Atom)
local notation "Current" => generalCutOutputData data wf U true
local notation "CurrentWF" => generalCutOutputData_wellFormed data wf U true
local notation "Head" => generalCutOutputData data wf H true
local notation "HeadWF" => generalCutOutputData_wellFormed data wf H true
local notation "Nested" => generalCutOutputData Current CurrentWF
  (q1217ActualChoiceOneShortenedAtoms data wf site H) true
local notation "NestedWF" => generalCutOutputData_wellFormed Current CurrentWF
  (q1217ActualChoiceOneShortenedAtoms data wf site H) true

section ShortenedAtomsNotation

local notation "B" => q1217ActualChoiceOneShortenedAtoms data wf site H
local notation "B.image" => fun f => Finset.image f
  (q1217ActualChoiceOneShortenedAtoms data wf site H)

private def originalNestedAtom (atom : (Nested).incidence.Atom) : (M).Atom :=
  (generalCutOutputAtomEquiv data wf U true
    (generalCutOutputAtomEquiv Current CurrentWF B true atom).val).val

private def originalNestedPort (port : (Nested).incidence.Port) : (M).Port :=
  (generalCutOutputPortEquiv data wf U true
    (generalCutOutputPortEquiv Current CurrentWF B true port).val).val

private theorem nested_atom_mem (atom : (Nested).incidence.Atom) :
    originalNestedAtom data wf site n n' atom ∈ H := by
  have member := of_decide_eq_true
    (generalCutOutputAtomEquiv Current CurrentWF B true atom).property
  exact (Finset.mem_filter.mp member).2

private theorem nested_port_owner (port : (Nested).incidence.Port) :
    (M).portAtom (originalNestedPort data wf site n n' port) =
      originalNestedAtom data wf site n n' ((Nested).incidence.portAtom port) := by
  obtain ⟨_, first, _, _, _⟩ := p1218_actual_output_literal_decoders data wf U true
  obtain ⟨_, second, _, _, _⟩ := p1218_actual_output_literal_decoders Current CurrentWF B true
  exact (first _).trans (congrArg
    (fun atom => (generalCutOutputAtomEquiv data wf U true atom).val) (second port))

private theorem nested_port_side (port : (Nested).incidence.Port) :
    (Nested).incidence.portSide port =
      (M).portSide (originalNestedPort data wf site n n' port) := by
  obtain ⟨_, _, _, first, _⟩ := p1218_actual_output_literal_decoders data wf U true
  obtain ⟨_, _, _, second, _⟩ := p1218_actual_output_literal_decoders Current CurrentWF B true
  exact (second port).trans (first _)

private theorem originalNestedAtom_injective :
    Function.Injective (originalNestedAtom data wf site n n') := by
  intro first second same
  apply (generalCutOutputAtomEquiv Current CurrentWF B true).injective
  apply Subtype.ext
  apply (generalCutOutputAtomEquiv data wf U true).injective
  exact Subtype.ext same

private theorem originalNestedPort_injective :
    Function.Injective (originalNestedPort data wf site n n') := by
  intro first second same
  apply (generalCutOutputPortEquiv Current CurrentWF B true).injective
  apply Subtype.ext
  apply (generalCutOutputPortEquiv data wf U true).injective
  exact Subtype.ext same

private def nestedAtomEquiv (inside : H ⊆ U) :
    (Head).incidence.Atom ≃ (Nested).incidence.Atom := by
  let original := generalCutOutputAtomEquiv data wf H true
  let current := generalCutOutputAtomEquiv data wf U true
  let nested := generalCutOutputAtomEquiv Current CurrentWF B true
  let embed (atom : (Head).incidence.Atom) : (Current).incidence.Atom :=
    current.symm ⟨(original atom).val,
      decide_eq_true (inside (of_decide_eq_true (original atom).property))⟩
  have decoded (atom : (Head).incidence.Atom) :
      (current (embed atom)).val = (original atom).val :=
    congrArg Subtype.val (current.apply_symm_apply _)
  let forward (atom : (Head).incidence.Atom) : (Nested).incidence.Atom :=
    nested.symm ⟨embed atom, decide_eq_true (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [decoded]; exact of_decide_eq_true (original atom).property⟩)⟩
  have read (atom : (Head).incidence.Atom) :
      originalNestedAtom data wf site n n' (forward atom) = (original atom).val := by
    dsimp only [originalNestedAtom, forward]
    rw [nested.apply_symm_apply]
    exact decoded atom
  apply Equiv.ofBijective forward
  constructor
  · intro first second same
    apply original.injective
    apply Subtype.ext
    exact (read first).symm.trans ((congrArg
      (originalNestedAtom data wf site n n') same).trans (read second))
  · intro atom
    let old := original.symm ⟨originalNestedAtom data wf site n n' atom,
      decide_eq_true (nested_atom_mem data wf site n n' atom)⟩
    refine ⟨old, originalNestedAtom_injective data wf site n n' ?_⟩
    exact (read old).trans (congrArg Subtype.val (original.apply_symm_apply _))

private theorem nestedAtomEquiv_read (inside : H ⊆ U) (atom : (Head).incidence.Atom) :
    originalNestedAtom data wf site n n' (nestedAtomEquiv data wf site n n' inside atom) =
      (generalCutOutputAtomEquiv data wf H true atom).val := by
  dsimp only [nestedAtomEquiv, Equiv.ofBijective, originalNestedAtom]
  simp only [Equiv.coe_fn_mk, Equiv.apply_symm_apply]

private def nestedPortEquiv (inside : H ⊆ U) :
    (Head).incidence.Port ≃ (Nested).incidence.Port := by
  let original := generalCutOutputPortEquiv data wf H true
  let current := generalCutOutputPortEquiv data wf U true
  let nested := generalCutOutputPortEquiv Current CurrentWF B true
  let embed (port : (Head).incidence.Port) : (Current).incidence.Port :=
    current.symm ⟨(original port).val,
      decide_eq_true (inside (of_decide_eq_true (original port).property))⟩
  have decoded (port : (Head).incidence.Port) :
      (current (embed port)).val = (original port).val :=
    congrArg Subtype.val (current.apply_symm_apply _)
  have member (port : (Head).incidence.Port) : (Current).incidence.portAtom (embed port) ∈ B := by
    obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf U true
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← owners, decoded]
    exact of_decide_eq_true (original port).property
  let forward (port : (Head).incidence.Port) : (Nested).incidence.Port :=
    nested.symm ⟨embed port, decide_eq_true (member port)⟩
  have read (port : (Head).incidence.Port) :
      originalNestedPort data wf site n n' (forward port) = (original port).val := by
    dsimp only [originalNestedPort, forward]
    rw [nested.apply_symm_apply]
    exact decoded port
  apply Equiv.ofBijective forward
  constructor
  · intro first second same
    apply original.injective
    apply Subtype.ext
    exact (read first).symm.trans ((congrArg
      (originalNestedPort data wf site n n') same).trans (read second))
  · intro port
    have selected : (M).portAtom (originalNestedPort data wf site n n' port) ∈ H := by
      rw [nested_port_owner]
      exact nested_atom_mem data wf site n n' _
    let old := original.symm ⟨originalNestedPort data wf site n n' port, decide_eq_true selected⟩
    refine ⟨old, originalNestedPort_injective data wf site n n' ?_⟩
    exact (read old).trans (congrArg Subtype.val (original.apply_symm_apply _))

private theorem nestedPortEquiv_read (inside : H ⊆ U) (port : (Head).incidence.Port) :
    originalNestedPort data wf site n n' (nestedPortEquiv data wf site n n' inside port) =
      (generalCutOutputPortEquiv data wf H true port).val := by
  dsimp only [nestedPortEquiv, Equiv.ofBijective, originalNestedPort]
  simp only [Equiv.coe_fn_mk, Equiv.apply_symm_apply]

private theorem nestedPortEquiv_owner (inside : H ⊆ U) (port : (Head).incidence.Port) :
    (Nested).incidence.portAtom (nestedPortEquiv data wf site n n' inside port) =
      nestedAtomEquiv data wf site n n' inside ((Head).incidence.portAtom port) := by
  obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf H true
  apply originalNestedAtom_injective data wf site n n'
  rw [← nested_port_owner, nestedPortEquiv_read, owners, nestedAtomEquiv_read]

private theorem nestedPortEquiv_side (inside : H ⊆ U) (port : (Head).incidence.Port) :
    (Nested).incidence.portSide (nestedPortEquiv data wf site n n' inside port) =
      (Head).incidence.portSide port := by
  obtain ⟨_, _, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf H true
  rw [nested_port_side, nestedPortEquiv_read]
  exact (sides port).symm

private theorem lifted_atoms_image (inside : H ⊆ U) :
    B.image (fun atom => (generalCutOutputAtomEquiv data wf U true atom).val) = H := by
  change Finset.image (fun atom => (generalCutOutputAtomEquiv data wf U true atom).val) B = H
  apply Finset.ext
  intro atom
  constructor
  · intro imageMember
    obtain ⟨native, member, equal⟩ := Finset.mem_image.mp imageMember
    exact equal ▸ (Finset.mem_filter.mp member).2
  · intro member
    let atoms := generalCutOutputAtomEquiv data wf U true
    let native := atoms.symm ⟨atom, decide_eq_true (inside member)⟩
    have read : (atoms native).val = atom := congrArg Subtype.val (atoms.apply_symm_apply _)
    exact Finset.mem_image.mpr ⟨native, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by change (atoms native).val ∈ H; rwa [read]⟩, read⟩

private theorem nestedPortEquiv_form
    (regular : (M).IsRegular) (inside : H ⊆ U) (port : (Head).incidence.Port) :
    (Nested).incidence.edgeForm ((Nested).incidence.portEdge
        (nestedPortEquiv data wf site n n' inside port)) =
      (Head).incidence.edgeForm ((Head).incidence.portEdge port) := by
  let q := nestedPortEquiv data wf site n n' inside port
  let current := (generalCutOutputPortEquiv Current CurrentWF B true q).val
  have member : (Current).incidence.portAtom current ∈ B :=
    of_decide_eq_true (generalCutOutputPortEquiv Current CurrentWF B true q).property
  have transported := p1218_actual_free_piece_portForm data wf regular U ∅
    (Finset.empty_subset U) B current member
  have all : (Finset.univ.filter (fun atom : (Current).incidence.Atom =>
      (generalCutOutputAtomEquiv data wf U true atom).val ∉ (∅ : Finset (M).Atom))) = Finset.univ := by
    ext atom; simp
  rw [all, Finset.sdiff_empty] at transported
  have imageSame := lifted_atoms_image data wf site n n' inside
  change Finset.image (fun atom => (generalCutOutputAtomEquiv data wf U true atom).val) B = H at imageSame
  rw [imageSame] at transported
  calc
    _ = (Current).incidence.piecePortForm Finset.univ B current :=
      actual_port_form Current CurrentWF
        (GeneralCutOutputRegular.generalCutOutputData_isRegular data wf U regular true) B q
    _ = (M).piecePortForm Finset.univ H
        (originalNestedPort data wf site n n' q) := transported
    _ = (M).piecePortForm Finset.univ H
        (generalCutOutputPortEquiv data wf H true port).val := by rw [nestedPortEquiv_read]
    _ = _ := (actual_port_form data wf regular H port).symm

private def nestedEmptyEquiv :
    {edge : (Head).incidence.Edge // (Head).incidence.edgeForm edge = .emptyEnd} ≃
      {edge : (Nested).incidence.Edge // (Nested).incidence.edgeForm edge = .emptyEnd} :=
  (freeCutEmptyOriginalEquiv data wf H).trans
    ((freeCutEmptyOriginalEquiv data wf U).symm.trans
      (freeCutEmptyOriginalEquiv Current CurrentWF B).symm)

private theorem head_only_two
    (_different : n ≠ n') (first second third : (Head).incidence.Atom)
    (firstNe : first ≠ second) (thirdNe : third ≠ first) : third = second := by
  let decode := fun atom : (Head).incidence.Atom =>
    (generalCutOutputAtomEquiv data wf H true atom).val
  have injective : Function.Injective decode := fun _ _ h =>
    (generalCutOutputAtomEquiv data wf H true).injective (Subtype.ext h)
  have member (atom : (Head).incidence.Atom) : decode atom = n ∨ decode atom = n' := by
    have inside := of_decide_eq_true (generalCutOutputAtomEquiv data wf H true atom).property
    exact Finset.mem_insert.mp inside |>.imp id (Finset.mem_singleton.mp)
  have firstDecodeNe : decode first ≠ decode second := fun same => firstNe (injective same)
  have thirdDecodeNe : decode third ≠ decode first := fun same => thirdNe (injective same)
  apply injective
  rcases member first with firstAt | firstAt <;>
    rcases member second with secondAt | secondAt <;>
    rcases member third with thirdAt | thirdAt <;> simp_all

private theorem head_line_read (first second : (Head).incidence.Port)
    (same : (Head).incidence.portEdge first = (Head).incidence.portEdge second) :
    (M).lineOfEdge ((M).portEdge (generalCutOutputPortEquiv data wf H true first).val) =
      (M).lineOfEdge ((M).portEdge (generalCutOutputPortEquiv data wf H true second).val) := by
  exact (outputOldLine_port data wf H true first).symm.trans
    ((congrArg (fun edge => outputOldLine data wf H true ((Head).incidence.lineOfEdge edge)) same).trans
      (outputOldLine_port data wf H true second))

private theorem nested_line_read (first second : (Nested).incidence.Port)
    (same : (Nested).incidence.portEdge first = (Nested).incidence.portEdge second) :
    (M).lineOfEdge ((M).portEdge (originalNestedPort data wf site n n' first)) =
      (M).lineOfEdge ((M).portEdge (originalNestedPort data wf site n n' second)) := by
  let read := fun line : (Nested).incidence.Line =>
    outputOldLine data wf U true (outputOldLine Current CurrentWF B true line)
  have readPort (port : (Nested).incidence.Port) :
      read ((Nested).incidence.lineOfEdge ((Nested).incidence.portEdge port)) =
        (M).lineOfEdge ((M).portEdge (originalNestedPort data wf site n n' port)) := by
    dsimp only [read]
    rw [outputOldLine_port, outputOldLine_port]
    rfl
  exact (readPort first).symm.trans
    ((congrArg (fun edge => read ((Nested).incidence.lineOfEdge edge)) same).trans (readPort second))

private theorem nested_port_kernel
    (regular : (M).IsRegular) (different : n ≠ n') (inside : H ⊆ U)
    (first second : (Head).incidence.Port) :
    (Head).incidence.portEdge first = (Head).incidence.portEdge second ↔
      (Nested).incidence.portEdge (nestedPortEquiv data wf site n n' inside first) =
        (Nested).incidence.portEdge (nestedPortEquiv data wf site n n' inside second) := by
  let atoms := nestedAtomEquiv data wf site n n' inside
  let ports := nestedPortEquiv data wf site n n' inside
  let decode := fun port : (Head).incidence.Port =>
    (generalCutOutputPortEquiv data wf H true port).val
  obtain ⟨_, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf H true
  have decodeInjective : Function.Injective decode := fun _ _ h =>
    (generalCutOutputPortEquiv data wf H true).injective (Subtype.ext h)
  have decodeOwner (p q : (Head).incidence.Port)
      (same : (Head).incidence.portAtom p = (Head).incidence.portAtom q) :
      (M).portAtom (decode p) = (M).portAtom (decode q) := by rw [owners, owners, same]
  have owner := nestedPortEquiv_owner data wf site n n' inside
  have side := nestedPortEquiv_side data wf site n n' inside
  have forms := nestedPortEquiv_form data wf site n n' regular inside
  have nestedRead (p q : (Head).incidence.Port)
      (same : (Nested).incidence.portEdge (ports p) = (Nested).incidence.portEdge (ports q)) :
      (M).lineOfEdge ((M).portEdge (decode p)) = (M).lineOfEdge ((M).portEdge (decode q)) := by
    have read := nested_line_read data wf site n n' (ports p) (ports q) same
    rwa [nestedPortEquiv_read, nestedPortEquiv_read] at read
  constructor
  · exact two_atom_edge_transfer data Head Nested wf HeadWF NestedWF atoms ports owner side forms
      decode decodeInjective decodeOwner sides (head_line_read data wf n n') nestedRead
      (head_only_two data wf n n' different) first second
  · intro same
    have inverseOwner (port : (Nested).incidence.Port) :
        (Head).incidence.portAtom (ports.symm port) = atoms.symm ((Nested).incidence.portAtom port) := by
      apply atoms.injective
      rw [← owner, ports.apply_symm_apply, atoms.apply_symm_apply]
    have inverseSide (port : (Nested).incidence.Port) :
        (Head).incidence.portSide (ports.symm port) = (Nested).incidence.portSide port := by
      have same := (side (ports.symm port)).symm
      change (Head).incidence.portSide (ports.symm port) =
        (Nested).incidence.portSide (ports (ports.symm port)) at same
      rwa [ports.apply_symm_apply] at same
    have inverseForm (port : (Nested).incidence.Port) :
        (Head).incidence.edgeForm ((Head).incidence.portEdge (ports.symm port)) =
          (Nested).incidence.edgeForm ((Nested).incidence.portEdge port) := by
      have same := (forms (ports.symm port)).symm
      change (Head).incidence.edgeForm ((Head).incidence.portEdge (ports.symm port)) =
        (Nested).incidence.edgeForm ((Nested).incidence.portEdge (ports (ports.symm port))) at same
      rwa [ports.apply_symm_apply] at same
    have inverseDecode (port : (Nested).incidence.Port) :
        decode (ports.symm port) = originalNestedPort data wf site n n' port := by
      have same := (nestedPortEquiv_read data wf site n n' inside (ports.symm port)).symm
      change decode (ports.symm port) =
        originalNestedPort data wf site n n' (ports (ports.symm port)) at same
      rwa [ports.apply_symm_apply] at same
    have inverseOwnerRead (p q : (Nested).incidence.Port)
        (same : (Nested).incidence.portAtom p = (Nested).incidence.portAtom q) :
        (M).portAtom (decode (ports.symm p)) = (M).portAtom (decode (ports.symm q)) :=
      decodeOwner _ _ (by rw [inverseOwner, inverseOwner, same])
    have inverseSourceLine (p q : (Nested).incidence.Port)
        (same : (Nested).incidence.portEdge p = (Nested).incidence.portEdge q) :
        (M).lineOfEdge ((M).portEdge (decode (ports.symm p))) =
          (M).lineOfEdge ((M).portEdge (decode (ports.symm q))) := by
      rw [inverseDecode, inverseDecode]
      exact nested_line_read data wf site n n' p q same
    have inverseTargetLine (p q : (Nested).incidence.Port)
        (same : (Head).incidence.portEdge (ports.symm p) = (Head).incidence.portEdge (ports.symm q)) :=
      head_line_read data wf n n' (ports.symm p) (ports.symm q) same
    have inverseOnlyTwo (a b c : (Nested).incidence.Atom) (ab : a ≠ b) (ca : c ≠ a) : c = b := by
      apply atoms.symm.injective
      exact head_only_two data wf n n' different _ _ _
        (fun equal => ab (atoms.symm.injective equal)) (fun equal => ca (atoms.symm.injective equal))
    have pulled := two_atom_edge_transfer data Nested Head wf NestedWF HeadWF atoms.symm ports.symm
      inverseOwner inverseSide inverseForm (fun port => decode (ports.symm port))
      (decodeInjective.comp ports.symm.injective) inverseOwnerRead
      (fun port => (inverseSide port).symm.trans (sides _))
      inverseSourceLine inverseTargetLine inverseOnlyTwo (ports first) (ports second) same
    simpa only [ports.symm_apply_apply] using pulled

private def nestedEdgeEquiv
    (regular : (M).IsRegular) (different : n ≠ n') (inside : H ⊆ U) :
    (Head).incidence.Edge ≃ (Nested).incidence.Edge :=
  edgeEquivOfPortKernelAndEmptyEdges (Head).incidence (Nested).incidence
    (HeadWF).linePathWellFormed (NestedWF).linePathWellFormed
    (nestedPortEquiv data wf site n n' inside)
    (nested_port_kernel data wf site n n' regular different inside)
    (nestedEmptyEquiv data wf site n n')

private theorem nestedEdgeEquiv_port
    (regular : (M).IsRegular) (different : n ≠ n') (inside : H ⊆ U)
    (port : (Head).incidence.Port) :
    nestedEdgeEquiv data wf site n n' regular different inside ((Head).incidence.portEdge port) =
      (Nested).incidence.portEdge (nestedPortEquiv data wf site n n' inside port) :=
  edgeEquivOfPortKernelAndEmptyEdges_portEdge _ _ _ _ _ _ _ port

private theorem nestedEdgeEquiv_empty
    (regular : (M).IsRegular) (different : n ≠ n') (inside : H ⊆ U)
    (edge : {edge : (Head).incidence.Edge // (Head).incidence.edgeForm edge = .emptyEnd}) :
    nestedEdgeEquiv data wf site n n' regular different inside edge.val =
      (nestedEmptyEquiv data wf site n n' edge).val :=
  edgeEquivOfPortKernelAndEmptyEdges_empty _ _ _ _ _ _ _ edge

private theorem nestedEdgeEquiv_form
    (regular : (M).IsRegular) (different : n ≠ n') (inside : H ⊆ U)
    (edge : (Head).incidence.Edge) :
    (Nested).incidence.edgeForm (nestedEdgeEquiv data wf site n n' regular different inside edge) =
      (Head).incidence.edgeForm edge := by
  by_cases empty : (Head).incidence.edgeForm edge = .emptyEnd
  · rw [nestedEdgeEquiv_empty data wf site n n' regular different inside ⟨edge, empty⟩]
    exact (nestedEmptyEquiv data wf site n n' ⟨edge, empty⟩).property.trans empty.symm
  · obtain ⟨port, rfl⟩ := ((Head).incidence.edge_ne_emptyEnd_iff_exists_port
      (HeadWF).linePathWellFormed edge).mp empty
    rw [nestedEdgeEquiv_port]
    exact nestedPortEquiv_form data wf site n n' regular inside port

private theorem nestedPortEquiv_serial
    (inside : H ⊆ U) (first second : (Head).incidence.Port) :
    (Nested).incidence.SerialPortsAt (nestedPortEquiv data wf site n n' inside first)
        (nestedPortEquiv data wf site n n' inside second) ↔
      (Head).incidence.SerialPortsAt first second := by
  obtain ⟨_, _, _, _, originalSerial⟩ := p1218_actual_output_literal_decoders data wf H true
  obtain ⟨_, _, _, _, currentSerial⟩ := p1218_actual_output_literal_decoders data wf U true
  obtain ⟨_, _, _, _, nestedSerial⟩ := p1218_actual_output_literal_decoders Current CurrentWF B true
  rw [nestedSerial, currentSerial, originalSerial]
  change (M).SerialPortsAt
      (originalNestedPort data wf site n n' (nestedPortEquiv data wf site n n' inside first))
      (originalNestedPort data wf site n n' (nestedPortEquiv data wf site n n' inside second)) ↔ _
  rw [nestedPortEquiv_read, nestedPortEquiv_read]

private theorem nestedPortEquiv_local_line
    (inside : H ⊆ U) (first second : (Head).incidence.Port)
    (owners : (Head).incidence.portAtom first = (Head).incidence.portAtom second) :
    ((Nested).incidence.lineOfEdge ((Nested).incidence.portEdge
        (nestedPortEquiv data wf site n n' inside first)) =
      (Nested).incidence.lineOfEdge ((Nested).incidence.portEdge
        (nestedPortEquiv data wf site n n' inside second)) ↔
      (Head).incidence.lineOfEdge ((Head).incidence.portEdge first) =
        (Head).incidence.lineOfEdge ((Head).incidence.portEdge second)) := by
  by_cases sides : (Head).incidence.portSide first = (Head).incidence.portSide second
  · constructor
    · intro lines
      have nativeOwners : (Nested).incidence.portAtom (nestedPortEquiv data wf site n n' inside first) =
          (Nested).incidence.portAtom (nestedPortEquiv data wf site n n' inside second) := by
        rw [nestedPortEquiv_owner, nestedPortEquiv_owner, owners]
      have nativeSides : (Nested).incidence.portSide (nestedPortEquiv data wf site n n' inside first) =
          (Nested).incidence.portSide (nestedPortEquiv data wf site n n' inside second) := by
        rw [nestedPortEquiv_side, nestedPortEquiv_side, sides]
      have same := (Nested).incidence.port_eq_of_same_atom_side_line
        (NestedWF).linePathWellFormed (NestedWF).parentAcyclic nativeOwners nativeSides lines
      rw [(nestedPortEquiv data wf site n n' inside).injective same]
    · intro lines
      have same := (Head).incidence.port_eq_of_same_atom_side_line
        (HeadWF).linePathWellFormed (HeadWF).parentAcyclic owners sides lines
      rw [same]
  · have serial := nestedPortEquiv_serial data wf site n n' inside first second
    have nativeOwners : (Nested).incidence.portAtom (nestedPortEquiv data wf site n n' inside first) =
        (Nested).incidence.portAtom (nestedPortEquiv data wf site n n' inside second) := by
      rw [nestedPortEquiv_owner, nestedPortEquiv_owner, owners]
    have nativeSides : (Nested).incidence.portSide (nestedPortEquiv data wf site n n' inside first) ≠
        (Nested).incidence.portSide (nestedPortEquiv data wf site n n' inside second) := by
      rw [nestedPortEquiv_side, nestedPortEquiv_side]
      exact sides
    constructor
    · intro lines
      have nativeSerial : (Nested).incidence.SerialPortsAt
          (nestedPortEquiv data wf site n n' inside first)
          (nestedPortEquiv data wf site n n' inside second) :=
        ⟨nativeOwners, nativeSides, lines⟩
      exact (serial.mp nativeSerial).2.2
    · intro lines
      have headSerial : (Head).incidence.SerialPortsAt first second :=
        ⟨owners, sides, lines⟩
      exact (serial.mpr headSerial).2.2

private def nestedLocalIncidence
    (regular : (M).IsRegular) (different : n ≠ n') (inside : H ⊆ U) :
    LocalPortIncidenceEquiv (Head).incidence (Nested).incidence where
  atomEquiv := nestedAtomEquiv data wf site n n' inside
  edgeEquiv := nestedEdgeEquiv data wf site n n' regular different inside
  portEquiv := nestedPortEquiv data wf site n n' inside
  portAtom_map := nestedPortEquiv_owner data wf site n n' inside
  portEdge_map port := (nestedEdgeEquiv_port data wf site n n' regular different inside port).symm
  portSide_map := nestedPortEquiv_side data wf site n n' inside
  sameLineAtAtom := nestedPortEquiv_local_line data wf site n n' inside

private def nestedLineEquiv
    (regular : (M).IsRegular) (different : n ≠ n') (inside : H ⊆ U) :
    (Head).incidence.Line ≃ (Nested).incidence.Line :=
  (nestedLocalIncidence data wf site n n' regular different inside).lineEquiv
    (HeadWF).linePathWellFormed (NestedWF).linePathWellFormed

private def originalNestedLink (link : (Nested).incidence.Link) : (M).Link :=
  (actualLinkOriginalEquiv data wf U
    (actualLinkOriginalEquiv Current CurrentWF B link).val).val

private theorem nested_link_selected (link : (Nested).incidence.Link) :
    originalLinkSelected data H (originalNestedLink data wf site n n' link) := by
  let currentLink := (actualLinkOriginalEquiv Current CurrentWF B link).val
  let original := actualLinkOriginalEquiv data wf U currentLink
  intro endEdge member port incident
  have selectedU := original.property endEdge member
  let currentEnd := actualBottomLift data wf U endEdge selectedU
  have currentAtLink : currentEnd ∈ (Current).links.linkEnds currentLink :=
    actualLinkOriginalEquiv_lift_member data wf U currentLink endEdge member
  let currentPort := (generalCutOutputPortEquiv data wf U true).symm
    ⟨port, decide_eq_true (selectedU port incident)⟩
  have portRead : (generalCutOutputPortEquiv data wf U true currentPort).val = port :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have currentIncident : (Current).incidence.portEdge currentPort = currentEnd.val :=
    (actualBottomLift_port_iff data wf U endEdge selectedU currentPort).mpr (by rw [portRead]; exact incident)
  have selectedB := (actualLinkOriginalEquiv Current CurrentWF B link).property currentEnd currentAtLink
    currentPort currentIncident
  have selectedH := (Finset.mem_filter.mp selectedB).2
  obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf U true
  change (generalCutOutputAtomEquiv data wf U true ((Current).incidence.portAtom currentPort)).val ∈ H at selectedH
  rw [← owners, portRead] at selectedH
  exact selectedH

private def nestedLinkOriginalEquiv (inside : H ⊆ U) :
    (Nested).incidence.Link ≃ {link : (M).Link // originalLinkSelected data H link} := by
  let forward (link : (Nested).incidence.Link) : {link : (M).Link // originalLinkSelected data H link} :=
    ⟨originalNestedLink data wf site n n' link, nested_link_selected data wf site n n' link⟩
  apply Equiv.ofBijective forward
  constructor
  · intro first second same
    apply (actualLinkOriginalEquiv Current CurrentWF B).injective
    apply Subtype.ext
    apply (actualLinkOriginalEquiv data wf U).injective
    have decoded : originalNestedLink data wf site n n' first =
        originalNestedLink data wf site n n' second :=
      congrArg (fun original : {link : (M).Link // originalLinkSelected data H link} =>
        original.val) same
    exact Subtype.ext decoded
  · intro original
    have selectedU : originalLinkSelected data U original.val :=
      fun endEdge member port incident => inside (original.property endEdge member port incident)
    let currentLink := (actualLinkOriginalEquiv data wf U).symm ⟨original.val, selectedU⟩
    have currentRead : (actualLinkOriginalEquiv data wf U currentLink).val = original.val :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have selectedB : originalLinkSelected Current B currentLink := by
      intro currentEnd atLink currentPort incident
      obtain ⟨endEdge, member, equal⟩ := actualLinkOriginalEquiv_endpoint data wf U
        currentLink currentEnd atLink
      have oldIncident := (actualBottomLift_port_iff data wf U endEdge
        ((actualLinkOriginalEquiv data wf U currentLink).property endEdge member) currentPort).mp
          (by rw [equal]; exact incident)
      have oldMember : endEdge ∈ data.links.linkEnds original.val := by rwa [currentRead] at member
      have selectedH := original.property endEdge oldMember
        (generalCutOutputPortEquiv data wf U true currentPort).val oldIncident
      obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf U true
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← owners]
      exact selectedH
    let nestedLink := (actualLinkOriginalEquiv Current CurrentWF B).symm ⟨currentLink, selectedB⟩
    refine ⟨nestedLink, Subtype.ext ?_⟩
    change originalNestedLink data wf site n n' nestedLink = original.val
    unfold originalNestedLink
    rw [Equiv.apply_symm_apply]
    exact currentRead

private def nestedLinkEquiv (inside : H ⊆ U) :
    (Head).incidence.Link ≃ (Nested).incidence.Link :=
  (actualLinkOriginalEquiv data wf H).trans (nestedLinkOriginalEquiv data wf site n n' inside).symm

private def nestedSideEndMap
    (regular : (M).IsRegular) (different : n ≠ n') (inside : H ⊆ U)
    (side : Side) (endEdge : SideEnd (Head).incidence side) : SideEnd (Nested).incidence side :=
  ⟨nestedEdgeEquiv data wf site n n' regular different inside endEdge.val,
    ((nestedLocalIncidence data wf site n n' regular different inside).isEndOnSide_iff
      (nestedEdgeEquiv_form data wf site n n' regular different inside) side endEdge.val).mpr endEdge.property⟩

private theorem nestedSideEndSelected
    (inside : H ⊆ U) (side : Side) (endEdge : SideEnd (M) side)
    (selected : originalSideEndSelected data H side endEdge) :
    originalSideEndSelected Current B side
      (actualSideEndLift data wf U side endEdge (fun port incident => inside (selected port incident))) := by
  intro port incident
  have oldIncident := (actualSideEndLift_port_iff data wf U side endEdge
    (fun port incident => inside (selected port incident)) port).mp incident
  obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf U true
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [← owners]
  exact selected _ oldIncident

private def nestedOriginalSideEndLift
    (inside : H ⊆ U) (side : Side) (endEdge : SideEnd (M) side)
    (selected : originalSideEndSelected data H side endEdge) : SideEnd (Nested).incidence side :=
  actualSideEndLift Current CurrentWF B side
    (actualSideEndLift data wf U side endEdge (fun port incident => inside (selected port incident)))
    (nestedSideEndSelected data wf site n n' inside side endEdge selected)

private theorem nestedOriginalSideEndLift_port_iff
    (inside : H ⊆ U) (side : Side) (endEdge : SideEnd (M) side)
    (selected : originalSideEndSelected data H side endEdge) (port : (Nested).incidence.Port) :
    (Nested).incidence.portEdge port =
        (nestedOriginalSideEndLift data wf site n n' inside side endEdge selected).val ↔
      (M).portEdge (originalNestedPort data wf site n n' port) = endEdge.val := by
  rw [nestedOriginalSideEndLift, actualSideEndLift_port_iff, actualSideEndLift_port_iff]
  rfl

private theorem nestedOriginalSideEndLift_empty_read
    (inside : H ⊆ U) (side : Side) (endEdge : SideEnd (M) side)
    (selected : originalSideEndSelected data H side endEdge)
    (empty : (M).edgeForm endEdge.val = .emptyEnd) :
    (freeCutEmptyOriginalEquiv data wf U
      (freeCutEmptyOriginalEquiv Current CurrentWF B
        ⟨(nestedOriginalSideEndLift data wf site n n' inside side endEdge selected).val,
          (actualSideEndLift_form Current CurrentWF B side _ _).trans
            ((actualSideEndLift_form data wf U side endEdge _).trans empty)⟩)).val = endEdge.val := by
  have nestedRead := actualSideEndLift_empty_read Current CurrentWF B side
    (actualSideEndLift data wf U side endEdge (fun port incident => inside (selected port incident)))
    (nestedSideEndSelected data wf site n n' inside side endEdge selected)
    ((actualSideEndLift_form data wf U side endEdge _).trans empty)
  have nestedEq : freeCutEmptyOriginalEquiv Current CurrentWF B
      ⟨(nestedOriginalSideEndLift data wf site n n' inside side endEdge selected).val, _⟩ =
        ⟨(actualSideEndLift data wf U side endEdge (fun port incident => inside (selected port incident))).val,
          (actualSideEndLift_form data wf U side endEdge _).trans empty⟩ := Subtype.ext nestedRead
  rw [nestedEq]
  exact actualSideEndLift_empty_read data wf U side endEdge _ empty

private theorem nestedSideEndMap_lift
    (regular : (M).IsRegular) (different : n ≠ n') (inside : H ⊆ U)
    (side : Side) (endEdge : SideEnd (M) side)
    (selected : originalSideEndSelected data H side endEdge) :
    nestedSideEndMap data wf site n n' regular different inside side
        (actualSideEndLift data wf H side endEdge selected) =
      nestedOriginalSideEndLift data wf site n n' inside side endEdge selected := by
  apply Subtype.ext
  by_cases empty : (M).edgeForm endEdge.val = .emptyEnd
  · let original : {edge : (M).Edge // (M).edgeForm edge = .emptyEnd} := ⟨endEdge.val, empty⟩
    let headEmpty : {edge : (Head).incidence.Edge //
        (Head).incidence.edgeForm edge = .emptyEnd} :=
      ⟨(actualSideEndLift data wf H side endEdge selected).val,
      (actualSideEndLift_form data wf H side endEdge selected).trans empty⟩
    have headRead : freeCutEmptyOriginalEquiv data wf H headEmpty = original :=
      Subtype.ext (actualSideEndLift_empty_read data wf H side endEdge selected empty)
    let nestedEmpty : {edge : (Nested).incidence.Edge //
        (Nested).incidence.edgeForm edge = .emptyEnd} :=
      ⟨(nestedOriginalSideEndLift data wf site n n' inside side endEdge selected).val,
        (actualSideEndLift_form Current CurrentWF B side _ _).trans
          ((actualSideEndLift_form data wf U side endEdge _).trans empty)⟩
    have nestedRead : freeCutEmptyOriginalEquiv data wf U
        (freeCutEmptyOriginalEquiv Current CurrentWF B nestedEmpty) = original :=
      Subtype.ext (nestedOriginalSideEndLift_empty_read data wf site n n' inside side endEdge selected empty)
    have mapped := nestedEdgeEquiv_empty data wf site n n' regular different inside headEmpty
    change nestedEdgeEquiv data wf site n n' regular different inside headEmpty.val = _
    rw [mapped]
    have emptyEqual : nestedEmptyEquiv data wf site n n' headEmpty = nestedEmpty := by
      apply (freeCutEmptyOriginalEquiv Current CurrentWF B).injective
      apply (freeCutEmptyOriginalEquiv data wf U).injective
      change freeCutEmptyOriginalEquiv data wf U
        (freeCutEmptyOriginalEquiv Current CurrentWF B
          ((freeCutEmptyOriginalEquiv data wf H).trans
            ((freeCutEmptyOriginalEquiv data wf U).symm.trans
              (freeCutEmptyOriginalEquiv Current CurrentWF B).symm) headEmpty)) = _
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      exact headRead.trans nestedRead.symm
    exact congrArg (fun edge : {edge : (Nested).incidence.Edge //
      (Nested).incidence.edgeForm edge = .emptyEnd} => edge.val) emptyEqual
  · obtain ⟨oldPort, incident⟩ := ((M).edge_ne_emptyEnd_iff_exists_port wf.linePathWellFormed endEdge.val).mp empty
    let port := (generalCutOutputPortEquiv data wf H true).symm
      ⟨oldPort, decide_eq_true (selected oldPort incident)⟩
    have portRead : (generalCutOutputPortEquiv data wf H true port).val = oldPort :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have headIncident : (Head).incidence.portEdge port =
        (actualSideEndLift data wf H side endEdge selected).val :=
      (actualSideEndLift_port_iff data wf H side endEdge selected port).mpr (by rw [portRead]; exact incident)
    have nestedIncident : (Nested).incidence.portEdge (nestedPortEquiv data wf site n n' inside port) =
        (nestedOriginalSideEndLift data wf site n n' inside side endEdge selected).val :=
      (nestedOriginalSideEndLift_port_iff data wf site n n' inside side endEdge selected _).mpr
        (by rw [nestedPortEquiv_read, portRead]; exact incident)
    change nestedEdgeEquiv data wf site n n' regular different inside _ = _
    rw [← headIncident, nestedEdgeEquiv_port]
    exact nestedIncident

private theorem nestedLinkEquiv_original
    (inside : H ⊆ U) (link : (Head).incidence.Link) :
    originalNestedLink data wf site n n' (nestedLinkEquiv data wf site n n' inside link) =
      (actualLinkOriginalEquiv data wf H link).val := by
  exact congrArg Subtype.val ((nestedLinkOriginalEquiv data wf site n n' inside).apply_symm_apply _)

private theorem nestedSideEndMap_layer
    (regular : (M).IsRegular) (different : n ≠ n') (inside : H ⊆ U)
    (side : Side) (endEdge : SideEnd (Head).incidence side) :
    sideEndLayer Nested side (nestedSideEndMap data wf site n n' regular different inside side endEdge) =
      sideEndLayer Head side endEdge := by
  let nativeEnd := nestedSideEndMap data wf site n n' regular different inside side endEdge
  by_cases empty : (Head).incidence.edgeForm endEdge.val = .emptyEnd
  · let oldEmpty := freeCutEmptyOriginalEquiv data wf H ⟨endEdge.val, empty⟩
    let oldEnd : SideEnd (M) side := ⟨oldEmpty.val,
      ((M).isEndOnSide_iff side oldEmpty.val).mpr
        ⟨((M).mem_endEdges _).mpr (Or.inr (Or.inr oldEmpty.property)), Or.inl oldEmpty.property⟩⟩
    have selected : originalSideEndSelected data H side oldEnd := by
      intro port incident
      have member := ((M).mem_portsOfEdge _ _).mpr incident
      rw [(M).portsOfEdge_eq_empty_of_emptyEnd wf.emptyEndsHaveNoPorts oldEmpty.property] at member
      exact (Finset.notMem_empty port member).elim
    have liftedRead := actualSideEndLift_empty_read data wf H side oldEnd selected oldEmpty.property
    have headEqual : actualSideEndLift data wf H side oldEnd selected = endEdge := by
      apply Subtype.ext
      have emptyEqual :
          (⟨(actualSideEndLift data wf H side oldEnd selected).val,
            (actualSideEndLift_form data wf H side oldEnd selected).trans oldEmpty.property⟩ :
              {edge : (Head).incidence.Edge // (Head).incidence.edgeForm edge = .emptyEnd}) =
            ⟨endEdge.val, empty⟩ :=
        (freeCutEmptyOriginalEquiv data wf H).injective (Subtype.ext liftedRead)
      exact congrArg (fun edge : {edge : (Head).incidence.Edge //
        (Head).incidence.edgeForm edge = .emptyEnd} => edge.val) emptyEqual
    rw [← headEqual, nestedSideEndMap_lift]
    rw [nestedOriginalSideEndLift, actualSideEndLift_layer, actualSideEndLift_layer, actualSideEndLift_layer]
  · obtain ⟨port, incident⟩ := ((Head).incidence.edge_ne_emptyEnd_iff_exists_port
      (HeadWF).linePathWellFormed endEdge.val).mp empty
    have atSide : (Head).incidence.portSide port = side := by
      rcases ((Head).incidence.isEndOnSide_iff side endEdge.val).mp endEdge.property with ⟨_, emptyEnd | ⟨other, member, onSide⟩⟩
      · exact (empty emptyEnd).elim
      · have same : port = other := Finset.card_le_one.mp
          ((Head).incidence.card_portsOfEdge_le_one_of_mem_endEdges (HeadWF).linePathWellFormed
            ((Head).incidence.isEndOnSide_iff _ _ |>.mp endEdge.property).1)
          port ((Head).incidence.mem_portsOfEdge _ _ |>.mpr incident) other member
        exact (congrArg (Head).incidence.portSide same).trans onSide
    let nativePort := nestedPortEquiv data wf site n n' inside port
    let currentPort := (generalCutOutputPortEquiv Current CurrentWF B true nativePort).val
    let oldPort := (generalCutOutputPortEquiv data wf H true port).val
    have nativeIncident : (Nested).incidence.portEdge nativePort = nativeEnd.val := by
      change (Nested).incidence.portEdge (nestedPortEquiv data wf site n n' inside port) =
        nestedEdgeEquiv data wf site n n' regular different inside endEdge.val
      rw [← nestedEdgeEquiv_port, incident]
    have nativeSide : (Nested).incidence.portSide nativePort = side :=
      (nestedPortEquiv_side data wf site n n' inside port).trans atSide
    obtain ⟨_, currentOwners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf U true
    obtain ⟨_, _, _, headSides, _⟩ := p1218_actual_output_literal_decoders data wf H true
    obtain ⟨_, _, _, nestedSides, _⟩ := p1218_actual_output_literal_decoders Current CurrentWF B true
    have originalRead : (generalCutOutputPortEquiv data wf U true currentPort).val = oldPort :=
      nestedPortEquiv_read data wf site n n' inside port
    have currentSide : (Current).incidence.portSide currentPort = side :=
      (nestedSides nativePort).symm.trans nativeSide
    have originalSide : (M).portSide oldPort = side := (headSides port).symm.trans atSide
    have currentAtomRead : ((Current).layers.atomLayer ((Current).incidence.portAtom currentPort)).val =
        (data.layers.atomLayer ((M).portAtom oldPort)).val := by
      rw [actualAtomLayer_read, ← currentOwners, originalRead]
    by_cases oldBond : (M).edgeForm ((M).portEdge oldPort) = .bond
    · have headLayer := actualSideEnd_layer_of_bond data wf H side endEdge port incident atSide oldBond
      rw [headLayer]
      change sideEndLayer Nested side nativeEnd =
        some (data.layers.atomLayer ((M).portAtom oldPort)).val
      by_cases currentBond : (Current).incidence.edgeForm ((Current).incidence.portEdge currentPort) = .bond
      · have nativeLayer := actualSideEnd_layer_of_bond Current CurrentWF B side nativeEnd nativePort
          nativeIncident nativeSide currentBond
        rw [nativeLayer, currentAtomRead]
      · let currentEnd := originalSideEndAtPort Current CurrentWF side currentPort currentSide currentBond
        have nativeEqual := actualSideEnd_eq_lift_of_nonbond Current CurrentWF B side nativeEnd nativePort
          nativeIncident nativeSide currentBond
        change nativeEnd = actualSideEndLift Current CurrentWF B side currentEnd _ at nativeEqual
        rw [nativeEqual, actualSideEndLift_layer]
        have currentLayer := actualSideEnd_layer_of_bond data wf U side currentEnd currentPort rfl currentSide
          (by rw [originalRead]; exact oldBond)
        simpa only [originalRead] using currentLayer
    · let oldEnd := originalSideEndAtPort data wf side oldPort originalSide oldBond
      let selected := originalSideEndAtPort_selected data wf H side oldPort originalSide oldBond
        (of_decide_eq_true (generalCutOutputPortEquiv data wf H true port).property)
      have headEqual := actualSideEnd_eq_lift_of_nonbond data wf H side endEdge port incident atSide oldBond
      change endEdge = actualSideEndLift data wf H side oldEnd selected at headEqual
      rw [headEqual, nestedSideEndMap_lift, nestedOriginalSideEndLift,
        actualSideEndLift_layer, actualSideEndLift_layer, actualSideEndLift_layer]

private theorem nestedLinkEquiv_ends
    (regular : (M).IsRegular) (different : n ≠ n') (inside : H ⊆ U)
    (link : (Head).incidence.Link) :
    (Nested).links.linkEnds (nestedLinkEquiv data wf site n n' inside link) =
      Sym2.map (nestedSideEndMap data wf site n n' regular different inside .bottom)
        ((Head).links.linkEnds link) := by
  let nativeLink := nestedLinkEquiv data wf site n n' inside link
  let currentLink := (actualLinkOriginalEquiv Current CurrentWF B nativeLink).val
  let oldLink := (actualLinkOriginalEquiv data wf H link).val
  have oldRead : (actualLinkOriginalEquiv data wf U currentLink).val = oldLink :=
    nestedLinkEquiv_original data wf site n n' inside link
  have headEnds := actualLinkOriginalEquiv_ends_pmap data wf H link
  have currentEnds := actualLinkOriginalEquiv_ends_pmap data wf U currentLink
  have nativeEnds := actualLinkOriginalEquiv_ends_pmap Current CurrentWF B nativeLink
  have selectedH : originalLinkSelected data H oldLink := (actualLinkOriginalEquiv data wf H link).property
  have selectedU : originalLinkSelected data U oldLink :=
    fun endEdge member port incident => inside (selectedH endEdge member port incident)
  have currentEndsRead : (Current).links.linkEnds currentLink =
      (data.links.linkEnds oldLink).pmap
        (fun endEdge selected => actualBottomLift data wf U endEdge selected) selectedU := by
    simpa only [oldRead] using currentEnds
  have pairMap (pair : Sym2 (M).BottomEnd)
      (allH : ∀ endEdge ∈ pair, originalBottomSelected data H endEdge)
      (allU : ∀ endEdge ∈ pair, originalBottomSelected data U endEdge)
      (currentPair : Sym2 (Current).incidence.BottomEnd)
      (samePair : currentPair = pair.pmap
        (fun endEdge selected => actualBottomLift data wf U endEdge selected) allU)
      (allB : ∀ endEdge ∈ currentPair, originalBottomSelected Current B endEdge) :
      currentPair.pmap
          (fun endEdge selected => actualBottomLift Current CurrentWF B endEdge selected) allB =
        Sym2.map (nestedSideEndMap data wf site n n' regular different inside .bottom)
          (pair.pmap (fun endEdge selected => actualBottomLift data wf H endEdge selected) allH) := by
    subst currentPair
    obtain ⟨first, second⟩ := pair
    simp only [Sym2.pmap_pair, Sym2.map_mk]
    congr 1
    · exact (nestedSideEndMap_lift data wf site n n' regular different inside .bottom first
        (allH first (Sym2.mem_mk_left _ _))).symm
    · exact (nestedSideEndMap_lift data wf site n n' regular different inside .bottom second
        (allH second (Sym2.mem_mk_right _ _))).symm
  change (Nested).links.linkEnds nativeLink = _
  exact nativeEnds.trans ((pairMap (data.links.linkEnds oldLink) selectedH selectedU
    ((Current).links.linkEnds currentLink) currentEndsRead
    (actualLinkOriginalEquiv Current CurrentWF B nativeLink).property).trans
      (congrArg (Sym2.map (nestedSideEndMap data wf site n n' regular different inside .bottom))
        headEnds.symm))

private def nestedRawIso
    (regular : (M).IsRegular) (different : n ≠ n') (inside : H ⊆ U) :
    RawIncidenceIso (Head).incidence (Nested).incidence where
  atomEquiv := nestedAtomEquiv data wf site n n' inside
  edgeEquiv := nestedEdgeEquiv data wf site n n' regular different inside
  portEquiv := nestedPortEquiv data wf site n n' inside
  lineEquiv := nestedLineEquiv data wf site n n' regular different inside
  linkEquiv := nestedLinkEquiv data wf site n n' inside
  atomKind_map atom := by
    obtain ⟨headKind, _, _, _, _⟩ := p1218_actual_output_literal_decoders data wf H true
    obtain ⟨currentKind, _, _, _, _⟩ := p1218_actual_output_literal_decoders data wf U true
    obtain ⟨nestedKind, _, _, _, _⟩ := p1218_actual_output_literal_decoders Current CurrentWF B true
    rw [nestedKind, currentKind]
    change (M).atomKind (originalNestedAtom data wf site n n' (nestedAtomEquiv data wf site n n' inside atom)) = _
    rw [nestedAtomEquiv_read, headKind]
  edgeForm_map := nestedEdgeEquiv_form data wf site n n' regular different inside
  portEdge_map port := (nestedEdgeEquiv_port data wf site n n' regular different inside port).symm
  portAtom_map := nestedPortEquiv_owner data wf site n n' inside
  portSide_map := nestedPortEquiv_side data wf site n n' inside
  lineOfEdge_map edge := ((nestedLocalIncidence data wf site n n' regular different inside).lineEquiv_lineOfEdge
    (HeadWF).linePathWellFormed (NestedWF).linePathWellFormed edge).symm

end ShortenedAtomsNotation

end Pair

/-- One actual co-singleton free cut followed by the literal two-atom
selection retains the SAME once-cut head data, every empty identity,
physical endpoint layer, root sentinel and internally retained link. -/
def q1217ActualChoiceOneNestedHeadDataIso
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (site n n' : data.incidence.Atom) (different : n ≠ n')
    (inside : ({n, n'} : Finset data.incidence.Atom) ⊆ Finset.univ.erase site) :
    MoleculeDataIso (generalCutOutputData data wf {n, n'} true)
      (generalCutOutputData (generalCutOutputData data wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
        (q1217ActualChoiceOneShortenedAtoms data wf site {n, n'}) true) where
  incidenceIso := nestedRawIso data wf site n n' regular different inside
  bounds_eq := rfl
  atomLayer_map atom := by
    rw [actualAtomLayer_read, actualAtomLayer_read, actualAtomLayer_read]
    change (data.layers.atomLayer
      (originalNestedAtom data wf site n n' (nestedAtomEquiv data wf site n n' inside atom))).val = _
    rw [nestedAtomEquiv_read]
  startLayer_map line := by
    let current := generalCutOutputData data wf (Finset.univ.erase site) true
    let currentWF := generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
    let selected := q1217ActualChoiceOneShortenedAtoms data wf site {n, n'}
    let head := generalCutOutputData data wf {n, n'} true
    let headWF := generalCutOutputData_wellFormed data wf {n, n'} true
    let nested := generalCutOutputData current currentWF selected true
    let nestedWF := generalCutOutputData_wellFormed current currentWF selected true
    let maps := nestedLocalIncidence data wf site n n' regular different inside
    let oldEnd := headWF.linePathWellFormed.lineEnds.bottomEndOf line
    have endEdge := maps.bottomEndOf_map (nestedEdgeEquiv_form data wf site n n' regular different inside)
      headWF.linePathWellFormed nestedWF.linePathWellFormed line
    have endMap : nestedSideEndMap data wf site n n' regular different inside .bottom oldEnd =
        nestedWF.linePathWellFormed.lineEnds.bottomEndOf
          (nestedLineEquiv data wf site n n' regular different inside line) := Subtype.ext endEdge
    have layer := nestedSideEndMap_layer data wf site n n' regular different inside .bottom oldEnd
    rw [endMap] at layer
    change some (nested.layers.startLayerOfBottomEnd _).val = some (head.layers.startLayerOfBottomEnd _).val at layer
    change (nested.layers.startLayer (nestedLineEquiv data wf site n n' regular different inside line)).val =
      (head.layers.startLayer line).val
    simpa only [oldEnd, LayerData.startLayerOfBottomEnd_bottomEndOf] using Option.some.inj layer
  finishLayer_map line := by
    let current := generalCutOutputData data wf (Finset.univ.erase site) true
    let currentWF := generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
    let selected := q1217ActualChoiceOneShortenedAtoms data wf site {n, n'}
    let head := generalCutOutputData data wf {n, n'} true
    let headWF := generalCutOutputData_wellFormed data wf {n, n'} true
    let nested := generalCutOutputData current currentWF selected true
    let nestedWF := generalCutOutputData_wellFormed current currentWF selected true
    let maps := nestedLocalIncidence data wf site n n' regular different inside
    let oldEnd := headWF.linePathWellFormed.lineEnds.topEndOf line
    have endEdge := maps.topEndOf_map (nestedEdgeEquiv_form data wf site n n' regular different inside)
      headWF.linePathWellFormed nestedWF.linePathWellFormed line
    have endMap : nestedSideEndMap data wf site n n' regular different inside .top oldEnd =
        nestedWF.linePathWellFormed.lineEnds.topEndOf
          (nestedLineEquiv data wf site n n' regular different inside line) := Subtype.ext endEdge
    have layer := nestedSideEndMap_layer data wf site n n' regular different inside .top oldEnd
    rw [endMap] at layer
    change FinishLayer.exactCode (nested.layers.finishLayerOfTopEnd _) =
      FinishLayer.exactCode (head.layers.finishLayerOfTopEnd _) at layer
    change FinishLayer.exactCode
        (nested.layers.finishLayer (nestedLineEquiv data wf site n n' regular different inside line)) =
      FinishLayer.exactCode (head.layers.finishLayer line)
    simpa only [oldEnd, LayerData.finishLayerOfTopEnd_topEndOf] using layer
  linkEnds_map link := nestedLinkEquiv_ends data wf site n n' regular different inside link

/-- Complete literal compatibility, used to identify the already constructed
nested reader with this isomorphism's inverse real-state chart. -/
theorem q1217_actual_choice_one_nested_head_dataIso_literal_readers
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (site n n' : data.incidence.Atom) (different : n ≠ n')
    (inside : ({n, n'} : Finset data.incidence.Atom) ⊆ Finset.univ.erase site) :
    let current := generalCutOutputData data wf (Finset.univ.erase site) true
    let currentWF := generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
    let B := q1217ActualChoiceOneShortenedAtoms data wf site {n, n'}
    let head := generalCutOutputData data wf {n, n'} true
    let iso := q1217ActualChoiceOneNestedHeadDataIso data wf regular site n n' different inside
    (∀ atom : head.incidence.Atom,
      (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true
        (generalCutOutputAtomEquiv current currentWF B true (iso.incidenceIso.atomEquiv atom)).val).val =
          (generalCutOutputAtomEquiv data wf {n, n'} true atom).val) ∧
    (∀ port : head.incidence.Port,
      (generalCutOutputPortEquiv data wf (Finset.univ.erase site) true
        (generalCutOutputPortEquiv current currentWF B true (iso.incidenceIso.portEquiv port)).val).val =
          (generalCutOutputPortEquiv data wf {n, n'} true port).val) ∧
    (∀ edge : {edge : head.incidence.Edge // head.incidence.edgeForm edge = .emptyEnd},
      freeCutEmptyOriginalEquiv data wf (Finset.univ.erase site)
        (freeCutEmptyOriginalEquiv current currentWF B
          ⟨iso.incidenceIso.edgeEquiv edge.val,
            (iso.incidenceIso.edgeForm_map edge.val).trans edge.property⟩) =
              freeCutEmptyOriginalEquiv data wf {n, n'} edge) := by
  intro current currentWF selected head iso
  refine ⟨nestedAtomEquiv_read data wf site n n' inside,
    nestedPortEquiv_read data wf site n n' inside, ?_⟩
  intro edge
  have mapped := nestedEdgeEquiv_empty data wf site n n' regular different inside edge
  let nativeEmpty : {nativeEdge : (generalCutOutputData current currentWF selected true).incidence.Edge //
      (generalCutOutputData current currentWF selected true).incidence.edgeForm nativeEdge = .emptyEnd} :=
    ⟨iso.incidenceIso.edgeEquiv edge.val,
      (iso.incidenceIso.edgeForm_map edge.val).trans edge.property⟩
  have nativeEqual : nativeEmpty = nestedEmptyEquiv data wf site n n' edge := by
    apply Subtype.ext
    change nestedEdgeEquiv data wf site n n' regular different inside edge.val =
      (nestedEmptyEquiv data wf site n n' edge).val
    exact mapped
  change freeCutEmptyOriginalEquiv data wf (Finset.univ.erase site)
    (freeCutEmptyOriginalEquiv current currentWF selected
      nativeEmpty) = freeCutEmptyOriginalEquiv data wf {n, n'} edge
  rw [nativeEqual]
  dsimp only [current, currentWF, selected]
  simp only [nestedEmptyEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Canonical actual sources are transported as complete measures, including
all empty phases and all signed real atom clocks. This is an isomorphism
law and makes no assertion of a separately independent cut source. -/
theorem q1217_actual_choice_one_nested_head_source_map
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (site n n' : data.incidence.Atom) (different : n ≠ n')
    (inside : ({n, n'} : Finset data.incidence.Atom) ⊆ Finset.univ.erase site)
    (d : ℕ) (epsilon : ℝ) :
    let current := generalCutOutputData data wf (Finset.univ.erase site) true
    let currentWF := generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
    let selected := q1217ActualChoiceOneShortenedAtoms data wf site {n, n'}
    let head := generalCutOutputData data wf {n, n'} true
    let headWF := generalCutOutputData_wellFormed data wf {n, n'} true
    let nested := generalCutOutputData current currentWF selected true
    let nestedWF := generalCutOutputData_wellFormed current currentWF selected true
    let iso := q1217ActualChoiceOneNestedHeadDataIso data wf regular site n n' different inside
    (actualSource head headWF d epsilon).map
        (iso.incidenceIso.definition73RealStateMeasurableEquiv d) =
      actualSource nested nestedWF d epsilon := by
  intro current currentWF selected head headWF nested nestedWF iso
  exact iso.incidenceIso.definition73ScheduledRegularJointMeasure_map_realStateMeasurableEquiv_eq
    headWF.linePathWellFormed (canonicalSchedule headWF) (canonicalSchedule nestedWF)
    (canonicalFamily headWF) (canonicalFamily nestedWF) epsilon

/-- The SAME original epsilon normalization is preserved exactly; no loss
or empty-component mass is inferred from a carrier count. -/
theorem q1217_actual_choice_one_nested_head_epsilon_factor
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (site n n' : data.incidence.Atom) (different : n ≠ n')
    (inside : ({n, n'} : Finset data.incidence.Atom) ⊆ Finset.univ.erase site)
    (d : ℕ) (epsilon : ℝ) :
    let current := generalCutOutputData data wf (Finset.univ.erase site) true
    let currentWF := generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
    let selected := q1217ActualChoiceOneShortenedAtoms data wf site {n, n'}
    definition73AssociatedEpsilonFactor d
        (generalCutOutputData data wf {n, n'} true).incidence epsilon =
      definition73AssociatedEpsilonFactor d
        (generalCutOutputData current currentWF selected true).incidence epsilon := by
  intro current currentWF selected
  exact (q1217ActualChoiceOneNestedHeadDataIso data wf regular site n n' different inside).incidenceIso.definition73AssociatedEpsilonFactor_eq
    d epsilon

end
end Boltzmann.HardSphere
