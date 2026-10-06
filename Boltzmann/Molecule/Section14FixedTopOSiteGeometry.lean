module

public import Boltzmann.Molecule.Section14FixedTopBottomPeelGeometry

/-!
# Geometry of a single-site fixed cut, port by port (node B4)

Locked arXiv:2408.07818v3, Definition 8.3(2) and Definition 8.12 (printed
pp. 68--72). Cut every atom but one `site` as free. In every affected maximal
ov-segment the site is the only unselected atom, at its own ordered index
`siteIndex`. Port by port, the actual ordered cut routes the site's ports:

* an end (not a bond) is inherited unchanged (`Definition83GeneralCutRaw`);
* a bond at a BOTTOM port becomes the class's fixed copy
  (`site_bottomBond_copy`);
* a bond at a TOP port becomes the internal simple-pair free end when the
  serial bottom port is also a bond (`site_topBond_internal`, the serial case),
  and the fixed copy otherwise (`site_topBond_copy`, the site is the lowest
  atom of the class).

The site's ordered index is the bottom endpoint exactly when its serial bottom
port is not a bond, and the top endpoint exactly when its serial top port is
not a bond (for an O-atom site, whose two serial ports lie on one maximal
ov-segment).

No measure, contact or source identity is assumed or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopOSite

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutPhaseReader RawIncidence.OvSegment.GeneralCutPhaseEmbedding
open RawIncidence.OvSegment.GeneralCutStarData RawIncidence.OvSegment.GeneralCutFixedData
open RawIncidence.OvSegment.GeneralCutArity RawIncidence.OvSegment.GeneralCutInheritedEnds
open RawIncidence.OvSegment.OriginalPortBridge RawIncidence.OvSegment.OriginalCutIncidence
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery ActualCutStarVectorSplit
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalOutputComplementTop
open TerminalOutputTopVolume TerminalFreeFixedEndsAreTop
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open Section14FixedTopBottomPeel
open Definition812OrderedCut
open scoped ENNReal

noncomputable section

section Site

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf (Finset.univ.erase site))

/-! ## The site in every affected class -/

/-- The site is the only unselected atom, so it lies in every affected class. -/
theorem site_mem_affectedClass (edgeClass : AffectedOriginalClass hp S) :
    site ∈ data.incidence.segmentAtoms (canonicalOriginalSegment hp edgeClass.val).firstEdge := by
  obtain ⟨atom, member, notSelected⟩ := edgeClass.property.2
  have same : atom = site := by
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using notSelected
  exact same ▸ member

/-- The ordered index of the site in an affected class. -/
def siteIndex (edgeClass : AffectedOriginalClass hp S) :
    Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1) :=
  (atomBondCountIndexEquiv hp ha (canonicalOriginalSegment hp edgeClass.val)
    (canonicalOriginalSegment_isMaximal hp edgeClass.val)
    (affectedClass_atoms_nonempty hp S edgeClass)).symm
    ⟨site, site_mem_affectedClass data wf site edgeClass⟩

theorem siteIndex_atom (edgeClass : AffectedOriginalClass hp S) :
    (atomBondCountIndexEquiv hp ha (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) (siteIndex data wf site edgeClass)).val = site := by
  simp only [siteIndex, Equiv.apply_symm_apply]

/-- An ordered index is selected exactly when it is not the site's. -/
theorem selected_iff (edgeClass : AffectedOriginalClass hp S)
    (index : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1)) :
    index ∈ originalSelectedIndices hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp S edgeClass) S ↔
      index ≠ siteIndex data wf site edgeClass := by
  rw [mem_originalSelectedIndices]
  constructor
  · intro selected same
    rw [same, siteIndex_atom] at selected
    exact (Finset.mem_erase.mp selected).1 rfl
  · intro different
    apply Finset.mem_erase.mpr
    refine ⟨fun atSite => different ?_, Finset.mem_univ _⟩
    apply (atomBondCountIndexEquiv hp ha (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass)).injective
    apply Subtype.ext
    rw [atSite, siteIndex_atom]

/-- An ordered index whose original atom is the site is the site's index. -/
theorem eq_siteIndex_of_atom (edgeClass : AffectedOriginalClass hp S)
    (index : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1))
    (atSite : (atomBondCountIndexEquiv hp ha (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) index).val = site) :
    index = siteIndex data wf site edgeClass := by
  by_contra different
  have selected := (selected_iff data wf site edgeClass index).mpr different
  rw [mem_originalSelectedIndices, atSite] at selected
  exact (Finset.mem_erase.mp selected).1 rfl

/-! ## Bond ports of the site and their classes -/

/-- A bond port at the site is affected: its class contains the site and the
other atom of the bond. -/
theorem site_bond_affected {port : data.incidence.Port} (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond) :
    OriginalPortAffected hp S port := by
  have member : data.incidence.portEdge port ∈ (canonicalOriginalSegment hp
      (data.incidence.maximalOvSegmentOf (data.incidence.portEdge port))).edges := by
    rw [← List.mem_toFinset, canonicalOriginalSegment_edges]
    exact data.incidence.mem_maximalOvSegmentOf _
  have atoms := data.incidence.segmentAtoms_congr ((canonicalOriginalSegment hp
    (data.incidence.maximalOvSegmentOf (data.incidence.portEdge port))).sameMaximalOvSegment_firstEdge_of_mem
      member)
  refine ⟨bond, ?_, ?_⟩
  · obtain ⟨other, sameEdge, otherSide⟩ := data.incidence.exists_other_port_of_bond hp bond
    have different : data.incidence.portAtom other ≠ site := by
      rw [← atSite]
      exact data.incidence.portAtom_ne_of_bond_ports ha bond sameEdge otherSide
    refine ⟨data.incidence.portAtom other, ?_, Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩⟩
    rw [atoms, ← sameEdge]
    exact data.incidence.portAtom_mem_segmentAtoms other
  · refine ⟨site, ?_, fun member => (Finset.mem_erase.mp member).1 rfl⟩
    rw [atoms, ← atSite]
    exact data.incidence.portAtom_mem_segmentAtoms port

/-- The affected class of a bond port at the site. -/
def portClass {port : data.incidence.Port} (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond) :
    AffectedOriginalClass hp S :=
  ⟨data.incidence.maximalOvSegmentOf (data.incidence.portEdge port),
    (site_bond_affected data wf site atSite bond).2⟩

/-- The bond port at the site, as an original bond port of its class. -/
def portInClass {port : data.incidence.Port} (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond) :
    OriginalBondPort (canonicalOriginalSegment hp (portClass data wf site atSite bond).val) :=
  affectedPortInCanonicalSegment hp S port (site_bond_affected data wf site atSite bond)

theorem portInClass_val {port : data.incidence.Port} (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond) :
    (portInClass data wf site atSite bond).val = port := rfl

/-- The whole-cut edge of a bond port at the site is its class's local edge. -/
theorem site_bond_portEdge {port : data.incidence.Port} (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond) :
    (Whole).portEdge port = generalCutEdgeNaming hp ha S (Sum.inr ⟨portClass data wf site atSite bond,
      affectedClassPortEdge hp ha S (portClass data wf site atSite bond)
        (portInClass data wf site atSite bond)⟩) :=
  generalCutRaw_portEdge_affected hp ha S ⟨portClass data wf site atSite bond,
    portInClass data wf site atSite bond⟩

/-- The ordered port of a bond port at the site has the site's index and the
port's side. -/
theorem site_ordered_port {port : data.incidence.Port} (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond) :
    ((orderedOriginalBondPortEquiv hp
        (canonicalOriginalSegment hp (portClass data wf site atSite bond).val)).symm
        (portInClass data wf site atSite bond)).val =
      (siteIndex data wf site (portClass data wf site atSite bond), data.incidence.portSide port) := by
  let edgeClass := portClass data wf site atSite bond
  let segment := canonicalOriginalSegment hp edgeClass.val
  have index := orderedOriginalBondPortEquiv_symm_atom hp ha segment
    (canonicalOriginalSegment_isMaximal hp edgeClass.val)
    (affectedClass_atoms_nonempty hp S edgeClass) (portInClass data wf site atSite bond)
  rw [portInClass_val, atSite] at index
  have side := orderedOriginalBondPortEquiv_symm_side hp segment (portInClass data wf site atSite bond)
  rw [portInClass_val] at side
  exact Prod.ext (eq_siteIndex_of_atom data wf site edgeClass _ index) side

/-! ## Routing of the site's bond ports -/

/-- The fixed copy of the site in an affected class. -/
def siteCopy (edgeClass : AffectedOriginalClass hp S) : AffectedFixedCopy hp ha S edgeClass :=
  ⟨siteIndex data wf site edgeClass,
    fun selected => (selected_iff data wf site edgeClass _).mp selected rfl⟩

/-- **A bond at a bottom port of the site is its class's fixed copy.** -/
theorem site_bottomBond_copy {port : data.incidence.Port} (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (bottom : data.incidence.portSide port = .bottom) :
    affectedClassPortEdge hp ha S (portClass data wf site atSite bond)
        (portInClass data wf site atSite bond) =
      Sum.inr (siteCopy data wf site (portClass data wf site atSite bond)) := by
  let edgeClass := portClass data wf site atSite bond
  let segment := canonicalOriginalSegment hp edgeClass.val
  let ordered := (orderedOriginalBondPortEquiv hp segment).symm (portInClass data wf site atSite bond)
  have value := site_ordered_port data wf site atSite bond
  have side : ordered.val.2 = .bottom := by
    change ((orderedOriginalBondPortEquiv hp segment).symm
      (portInClass data wf site atSite bond)).val.2 = _
    rw [value]
    exact bottom
  have unselected : ordered.val.1 ∉ originalSelectedIndices hp ha segment
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) S := by
    change ((orderedOriginalBondPortEquiv hp segment).symm
      (portInClass data wf site atSite bond)).val.1 ∉ _
    rw [value]
    exact (siteCopy data wf site edgeClass).property
  change Incidence.portEdge _ _ ordered = _
  rw [ordered_bottom_fixed _ _ ordered side unselected]
  apply congrArg Sum.inr
  apply Subtype.ext
  exact congrArg Prod.fst value

/-- Two serial bond ports at an O-site lie in one affected class. -/
theorem portClass_eq_of_serial (kind : data.incidence.atomKind site = .O)
    {top bottom : data.incidence.Port} (atTop : data.incidence.portAtom top = site)
    (bondTop : data.incidence.edgeForm (data.incidence.portEdge top) = .bond)
    (atBottom : data.incidence.portAtom bottom = site)
    (bondBottom : data.incidence.edgeForm (data.incidence.portEdge bottom) = .bond)
    (serial : data.incidence.SerialPortsAt top bottom) :
    portClass data wf site atTop bondTop = portClass data wf site atBottom bondBottom := by
  have same := data.incidence.sameMaximalOvSegment_of_serialPortsAt (by rw [atTop]; exact kind) serial
  apply Subtype.ext
  apply Subtype.ext
  exact (data.incidence.maximalOvSegmentEdges_eq_iff _ _).mpr same

/-- The site's index is below the bottom endpoint of the class of a bottom
bond. -/
theorem siteIndex_lt_of_bottomBond {port : data.incidence.Port}
    (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (bottom : data.incidence.portSide port = .bottom) :
    (siteIndex data wf site (portClass data wf site atSite bond)).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hp
        (portClass data wf site atSite bond).val)).length := by
  let segment := canonicalOriginalSegment hp (portClass data wf site atSite bond).val
  let ordered := (orderedOriginalBondPortEquiv hp segment).symm (portInClass data wf site atSite bond)
  have value := site_ordered_port data wf site atSite bond
  have valid := ordered.property
  have side : ordered.val.2 = .bottom := by
    change ((orderedOriginalBondPortEquiv hp segment).symm
      (portInClass data wf site atSite bond)).val.2 = _
    rw [value]
    exact bottom
  have index : ordered.val.1 = siteIndex data wf site (portClass data wf site atSite bond) :=
    congrArg Prod.fst value
  rcases ordered with ⟨⟨atom, orderedSide⟩, valid'⟩
  change orderedSide = .bottom at side
  change atom = _ at index
  subst side
  rw [← index]
  exact valid'

/-- The site's index is above the top endpoint of the class of a top bond. -/
theorem siteIndex_pos_of_topBond {port : data.incidence.Port}
    (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (top : data.incidence.portSide port = .top) :
    0 < (siteIndex data wf site (portClass data wf site atSite bond)).val := by
  let segment := canonicalOriginalSegment hp (portClass data wf site atSite bond).val
  let ordered := (orderedOriginalBondPortEquiv hp segment).symm (portInClass data wf site atSite bond)
  have value := site_ordered_port data wf site atSite bond
  have side : ordered.val.2 = .top := by
    change ((orderedOriginalBondPortEquiv hp segment).symm
      (portInClass data wf site atSite bond)).val.2 = _
    rw [value]
    exact top
  have index : ordered.val.1 = siteIndex data wf site (portClass data wf site atSite bond) :=
    congrArg Prod.fst value
  rcases ordered with ⟨⟨atom, orderedSide⟩, valid'⟩
  change orderedSide = .top at side
  change atom = _ at index
  subst side
  rw [← index]
  exact valid'

/-- The ordered port of a top bond at the site is the ordered top port at the
site's index. -/
theorem site_ordered_topPort {port : data.incidence.Port} (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (top : data.incidence.portSide port = .top) :
    (orderedOriginalBondPortEquiv hp
        (canonicalOriginalSegment hp (portClass data wf site atSite bond).val)).symm
        (portInClass data wf site atSite bond) =
      Incidence.topPort (siteIndex data wf site (portClass data wf site atSite bond))
        (siteIndex_pos_of_topBond data wf site atSite bond top) := by
  apply Subtype.ext
  rw [site_ordered_port, top]
  rfl

/-- **A top bond at the site over a bottom bond is the internal simple-pair
free end** (the serial case). -/
theorem site_topBond_internal {port : data.incidence.Port} (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (top : data.incidence.portSide port = .top)
    (lt : (siteIndex data wf site (portClass data wf site atSite bond)).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hp
        (portClass data wf site atSite bond).val)).length) :
    affectedClassPortEdge hp ha S (portClass data wf site atSite bond)
        (portInClass data wf site atSite bond) =
      Sum.inl (Sum.inr (Sum.inr ⟨siteIndex data wf site (portClass data wf site atSite bond),
        siteIndex_pos_of_topBond data wf site atSite bond top, lt,
        (siteCopy data wf site (portClass data wf site atSite bond)).property⟩)) := by
  change Incidence.portEdge _ _ ((orderedOriginalBondPortEquiv hp
    (canonicalOriginalSegment hp (portClass data wf site atSite bond).val)).symm
      (portInClass data wf site atSite bond)) = _
  rw [site_ordered_topPort data wf site atSite bond top]
  exact Incidence.portEdge_unselected_internal_top _ _ _
    (siteCopy data wf site (portClass data wf site atSite bond)).property _ lt

/-- **A top bond at the site with no bond below is the class's fixed copy**
(the site is the lowest atom of its class). -/
theorem site_topBond_copy {port : data.incidence.Port} (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (top : data.incidence.portSide port = .top)
    (endpoint : ¬ (siteIndex data wf site (portClass data wf site atSite bond)).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hp
        (portClass data wf site atSite bond).val)).length) :
    affectedClassPortEdge hp ha S (portClass data wf site atSite bond)
        (portInClass data wf site atSite bond) =
      Sum.inr (siteCopy data wf site (portClass data wf site atSite bond)) := by
  change Incidence.portEdge _ _ ((orderedOriginalBondPortEquiv hp
    (canonicalOriginalSegment hp (portClass data wf site atSite bond).val)).symm
      (portInClass data wf site atSite bond)) = _
  rw [site_ordered_topPort data wf site atSite bond top]
  exact Incidence.portEdge_unselected_bottom_endpoint_top _ _ _
    (siteCopy data wf site (portClass data wf site atSite bond)).property _ endpoint

/-- A top port and its serial bottom port at the same atom form the atom's
serial pair. -/
theorem serialPair_of_serialPortsAt {top bottom : data.incidence.Port}
    (serial : data.incidence.SerialPortsAt top bottom)
    (topSide : data.incidence.portSide top = .top) :
    data.incidence.Definition73SerialPairAt (data.incidence.portAtom top) bottom top := by
  obtain ⟨sameAtom, sides, line⟩ := serial
  have bottomSide : data.incidence.portSide bottom = .bottom := by
    cases hb : data.incidence.portSide bottom with
    | bottom => rfl
    | top => exact absurd (topSide.trans hb.symm) sides
  exact ⟨(data.incidence.mem_bottomPortsAt _ _).mpr ⟨sameAtom.symm, bottomSide⟩,
    (data.incidence.mem_topPortsAt _ _).mpr ⟨rfl, topSide⟩, line.symm⟩

/-- **The site is internal to the class of a top bond exactly when the serial
bottom port is a bond** (O-site: both serial ports lie on one maximal
ov-segment). -/
theorem siteIndex_lt_iff_serial_bond (kind : data.incidence.atomKind site = .O)
    {port partner : data.incidence.Port} (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (top : data.incidence.portSide port = .top)
    (serial : data.incidence.SerialPortsAt port partner) :
    (siteIndex data wf site (portClass data wf site atSite bond)).val <
        (bondEdgesHighToLow (canonicalOriginalSegment hp
          (portClass data wf site atSite bond).val)).length ↔
      data.incidence.edgeForm (data.incidence.portEdge partner) = .bond := by
  have partnerAt : data.incidence.portAtom partner = site := serial.1.symm.trans atSite
  have partnerBottom : data.incidence.portSide partner = .bottom := by
    cases hb : data.incidence.portSide partner with
    | bottom => rfl
    | top => exact absurd (top.trans hb.symm) serial.2.1
  constructor
  · intro lt
    let edgeClass := portClass data wf site atSite bond
    let segment := canonicalOriginalSegment hp edgeClass.val
    let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
    let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
    let lower := orderedOriginalBondPortEquiv hp segment
      (Incidence.bottomPort (siteIndex data wf site edgeClass) lt)
    have lowerAtom : data.incidence.portAtom lower.val = site := by
      rw [orderedOriginalBondPortEquiv_atom hp ha segment hmax atomsNonempty]
      exact siteIndex_atom data wf site edgeClass
    have lowerSide : data.incidence.portSide lower.val = .bottom :=
      orderedOriginalBondPortEquiv_side hp segment _
    obtain ⟨lowerBond, lowerEdge⟩ := lower.property
    obtain ⟨upperBond, upperEdge⟩ := (portInClass data wf site atSite bond).property
    have lowerMember : (lowerBond.val.val) ∈ segment.edges :=
      (mem_bondsInSegment segment lowerBond.val).mp lowerBond.property
    have upperMember : (upperBond.val.val) ∈ segment.edges :=
      (mem_bondsInSegment segment upperBond.val).mp upperBond.property
    have lowerPair : data.incidence.Definition73SerialPairAt site lower.val port := by
      refine ⟨(data.incidence.mem_bottomPortsAt _ _).mpr ⟨lowerAtom, lowerSide⟩,
        (data.incidence.mem_topPortsAt _ _).mpr ⟨atSite, top⟩, ?_⟩
      rw [lowerEdge, segment.lineOfEdge_eq_firstEdge_of_mem lowerMember]
      change _ = data.incidence.lineOfEdge
        (data.incidence.portEdge (portInClass data wf site atSite bond).val)
      rw [upperEdge, segment.lineOfEdge_eq_firstEdge_of_mem upperMember]
    have partnerPair : data.incidence.Definition73SerialPairAt site partner port := by
      have pair := serialPair_of_serialPortsAt data serial top
      rw [atSite] at pair
      exact pair
    have unique := data.incidence.existsUnique_definition73BottomPort_of_topPort hp
      ((data.incidence.mem_topPortsAt _ _).mpr ⟨atSite, top⟩)
    have same : lower.val = partner := unique.unique lowerPair partnerPair
    rw [← same, lowerEdge]
    exact lowerBond.val.property
  · intro partnerBond
    have equal := portClass_eq_of_serial data wf site kind atSite bond partnerAt partnerBond serial
    have lt := siteIndex_lt_of_bottomBond data wf site partnerAt partnerBond partnerBottom
    rw [← equal] at lt
    exact lt

/-! ## The ports of the two outputs and their whole-cut edges -/

/-- An output port's edge is the whole-cut edge of its original port. -/
theorem outputPort_whole (side : Bool)
    (port : (generalCutOutputData data wf S side).incidence.Port) :
    (generalCutOutputEdgeEquiv data wf S side
        ((generalCutOutputData data wf S side).incidence.portEdge port)).val =
      (Whole).portEdge (generalCutOutputPortEquiv data wf S side port).val := by
  let R := generalCutOutputRealization data wf S side
  have portEdge : (generalCutOutputData data wf S side).incidence.portEdge port =
      R.edgeEquiv (R.portEquiv.symm port).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm port)
  rw [generalCutOutputEdgeEquiv_val, portEdge, Equiv.symm_apply_apply]
  rfl

/-- An output port's edge form is the whole-cut edge form of its original port. -/
theorem outputPort_edgeForm (side : Bool)
    (port : (generalCutOutputData data wf S side).incidence.Port) :
    (generalCutOutputData data wf S side).incidence.edgeForm
        ((generalCutOutputData data wf S side).incidence.portEdge port) =
      (Whole).edgeForm ((Whole).portEdge (generalCutOutputPortEquiv data wf S side port).val) := by
  rw [← outputPort_whole data wf site side port, generalCutOutputEdgeEquiv_edgeForm]

/-- The phase of a cut state at an output port is the whole-cut reading of its
original port. -/
theorem outputPort_phase_of_cut (side : Bool) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (port : (generalCutOutputData data wf S side).incidence.Port) :
    (generalCutOutputState data wf S side (generalCutOriginalState hp ha S state)).1
        ((generalCutOutputData data wf S side).incidence.portEdge port) =
      generalCutPhaseReader hp ha S d state.1
        ((Whole).portEdge (generalCutOutputPortEquiv data wf S side port).val) := by
  rw [generalCutOutputState_phase, outputPort_whole]
  rfl

/-- **On the original bond diagonal, a cut state reads at every output port
the original phase of its original port.** -/
theorem outputPort_phase_of_diagonal (side : Bool) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal hp S d state.1)
    (port : (generalCutOutputData data wf S side).incidence.Port) :
    (generalCutOutputState data wf S side (generalCutOriginalState hp ha S state)).1
        ((generalCutOutputData data wf S side).incidence.portEdge port) =
      state.1 (data.incidence.portEdge (generalCutOutputPortEquiv data wf S side port).val) := by
  rw [outputPort_phase_of_cut]
  exact generalCutPhaseReader_port hp ha S d state.1 diagonal _

/-- Output ports keep their sides. -/
theorem outputPort_side (side : Bool) (port : (generalCutOutputData data wf S side).incidence.Port) :
    (generalCutOutputData data wf S side).incidence.portSide port =
      data.incidence.portSide (generalCutOutputPortEquiv data wf S side port).val :=
  (RawIncidence.p1218_actual_output_literal_decoders data wf S side).2.2.2.1 port

/-- Output ports keep their serial pairs. -/
theorem outputPort_serial (side : Bool) (first second : (generalCutOutputData data wf S side).incidence.Port) :
    (generalCutOutputData data wf S side).incidence.SerialPortsAt first second ↔
      data.incidence.SerialPortsAt (generalCutOutputPortEquiv data wf S side first).val
        (generalCutOutputPortEquiv data wf S side second).val :=
  (RawIncidence.p1218_actual_output_literal_decoders data wf S side).2.2.2.2 first second

/-! ## The leaf: the fixed output at the site -/

/-- The leaf port of a port of the site. -/
def leafPort (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site) :
    (generalCutOutputData data wf S false).incidence.Port :=
  (generalCutOutputPortEquiv data wf S false).symm
    ⟨port, decide_eq_false fun member => (Finset.mem_erase.mp member).1 atSite⟩

theorem leafPort_original (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site) :
    (generalCutOutputPortEquiv data wf S false (leafPort data wf site port atSite)).val = port := by
  simp only [leafPort, Equiv.apply_symm_apply]

/-- Every leaf port is at the site. -/
theorem leaf_port_atSite (port : (generalCutOutputData data wf S false).incidence.Port) :
    data.incidence.portAtom (generalCutOutputPortEquiv data wf S false port).val = site := by
  have outside := of_decide_eq_false (generalCutOutputPortEquiv data wf S false port).property
  simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using outside

theorem leafPort_of_original (port : (generalCutOutputData data wf S false).incidence.Port) :
    leafPort data wf site (generalCutOutputPortEquiv data wf S false port).val
        (leaf_port_atSite data wf site port) = port := by
  apply (generalCutOutputPortEquiv data wf S false).injective
  rw [leafPort, Equiv.apply_symm_apply]

/-- A leaf port's edge form is the whole-cut edge form of the site port. -/
theorem leafPort_edgeForm (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site) :
    (generalCutOutputData data wf S false).incidence.edgeForm
        ((generalCutOutputData data wf S false).incidence.portEdge (leafPort data wf site port atSite)) =
      (Whole).edgeForm ((Whole).portEdge port) := by
  rw [outputPort_edgeForm, leafPort_original]

/-- A leaf port at an end of the site keeps the end's form. -/
theorem leafPort_edgeForm_end (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (notBond : data.incidence.edgeForm (data.incidence.portEdge port) ≠ .bond) :
    (generalCutOutputData data wf S false).incidence.edgeForm
        ((generalCutOutputData data wf S false).incidence.portEdge (leafPort data wf site port atSite)) =
      data.incidence.edgeForm (data.incidence.portEdge port) := by
  rw [leafPort_edgeForm]
  exact generalCutRaw_inherited_portForm hp ha S port notBond

/-- The whole-cut edge of a fixed copy is fixed. -/
theorem siteCopy_edgeForm (edgeClass : AffectedOriginalClass hp S) :
    (Whole).edgeForm (generalCutEdgeNaming hp ha S
      (Sum.inr ⟨edgeClass, Sum.inr (siteCopy data wf site edgeClass)⟩)) = .nonemptyEnd .fixed := by
  change (generalCutRaw hp ha S).edgeForm _ = _
  rw [generalCutRaw_edgeForm_named]
  rfl

/-- A leaf port at a bottom bond of the site is a fixed copy. -/
theorem leafPort_edgeForm_bottomBond (port : data.incidence.Port)
    (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (bottom : data.incidence.portSide port = .bottom) :
    (generalCutOutputData data wf S false).incidence.edgeForm
        ((generalCutOutputData data wf S false).incidence.portEdge (leafPort data wf site port atSite)) =
      .nonemptyEnd .fixed := by
  rw [leafPort_edgeForm, site_bond_portEdge data wf site atSite bond,
    site_bottomBond_copy data wf site atSite bond bottom]
  exact siteCopy_edgeForm data wf site _

/-- A leaf port at a top bond of the site over a bottom bond is a free end
(the internal simple pair). -/
theorem leafPort_edgeForm_internal (port : data.incidence.Port)
    (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (top : data.incidence.portSide port = .top)
    (lt : (siteIndex data wf site (portClass data wf site atSite bond)).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hp
        (portClass data wf site atSite bond).val)).length) :
    (generalCutOutputData data wf S false).incidence.edgeForm
        ((generalCutOutputData data wf S false).incidence.portEdge (leafPort data wf site port atSite)) =
      .nonemptyEnd .free := by
  rw [leafPort_edgeForm, site_bond_portEdge data wf site atSite bond,
    site_topBond_internal data wf site atSite bond top lt]
  change (generalCutRaw hp ha S).edgeForm _ = _
  rw [generalCutRaw_edgeForm_named]
  rfl

/-- A leaf port at a top bond of the lowest site of its class is a fixed copy. -/
theorem leafPort_edgeForm_topCopy (port : data.incidence.Port)
    (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (top : data.incidence.portSide port = .top)
    (endpoint : ¬ (siteIndex data wf site (portClass data wf site atSite bond)).val <
      (bondEdgesHighToLow (canonicalOriginalSegment hp
        (portClass data wf site atSite bond).val)).length) :
    (generalCutOutputData data wf S false).incidence.edgeForm
        ((generalCutOutputData data wf S false).incidence.portEdge (leafPort data wf site port atSite)) =
      .nonemptyEnd .fixed := by
  rw [leafPort_edgeForm, site_bond_portEdge data wf site atSite bond,
    site_topBond_copy data wf site atSite bond top endpoint]
  exact siteCopy_edgeForm data wf site _

end Site

end

end Boltzmann.Molecule.Section14FixedTopOSite
