module

public import Boltzmann.Molecule.Section14FixedTopOSiteTops

/-!
# The single-atom leaf of a single-site fixed cut (node B4)

Locked arXiv:2408.07818v3, Definition 8.3(2) and Definition 8.12 (printed
pp. 68--72). Cut every atom but one `site` as free. The fixed output (the leaf)
has the site as its only atom; every leaf edge is an end carrying exactly one
port of the site (`leafEdge`). Bottom ends of the leaf are the leaf edges of
the site's bottom ports, top ends those of its top ports.

The leaf's free bottom ends that are not under a fixed top are indexed by the
complementary lines of the source allocated to the leaf whose bottom port at
the site is not a bond (`ULine`, `uBottomEdge`).

No measure, contact or source identity is assumed or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopOSite

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutInheritedEnds
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration TerminalCutTopCoordinates
open TerminalOutputComplementTop TerminalOutputTopVolume
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open scoped ENNReal

noncomputable section

section Leaf

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf (Finset.univ.erase site))
local notation "OutF" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) false)
local notation "lwf" => generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false

/-! ## The atom and the edges of the leaf -/

/-- The site, as the atom of the leaf. -/
def leafAtom : (OutF).Atom :=
  (generalCutOutputAtomEquiv data wf S false).symm
    ⟨site, decide_eq_false fun member => (Finset.mem_erase.mp member).1 rfl⟩

theorem leafAtom_unique (atom : (OutF).Atom) : atom = leafAtom data wf site := by
  apply (generalCutOutputAtomEquiv data wf S false).injective
  rw [leafAtom, Equiv.apply_symm_apply]
  apply Subtype.ext
  have outside := of_decide_eq_false (generalCutOutputAtomEquiv data wf S false atom).property
  simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using outside

/-- The leaf edge of a port of the site. -/
abbrev leafEdge (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site) :
    (OutF).Edge :=
  (OutF).portEdge (leafPort data wf site port atSite)

theorem leafPort_side' (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site) :
    (OutF).portSide (leafPort data wf site port atSite) = data.incidence.portSide port := by
  rw [outputPort_side, leafPort_original]

theorem leafPort_injective {first second : data.incidence.Port}
    (firstAt : data.incidence.portAtom first = site) (secondAt : data.incidence.portAtom second = site)
    (same : leafPort data wf site first firstAt = leafPort data wf site second secondAt) :
    first = second := by
  have read := congrArg (fun port => (generalCutOutputPortEquiv data wf S false port).val) same
  simpa only [leafPort_original] using read

/-- Distinct ports of the site have distinct leaf edges. -/
theorem leafEdge_injective {first second : data.incidence.Port}
    (firstAt : data.incidence.portAtom first = site) (secondAt : data.incidence.portAtom second = site)
    (same : leafEdge data wf site first firstAt = leafEdge data wf site second secondAt) :
    first = second := by
  apply leafPort_injective data wf site firstAt secondAt
  apply (OutF).portEdge_injOn_portsAtAtom (lwf).linePathWellFormed (lwf).parentAcyclic
    (leafAtom data wf site)
  · exact ((OutF).mem_portsAtAtom _ _).mpr (leafAtom_unique data wf site _)
  · exact ((OutF).mem_portsAtAtom _ _).mpr (leafAtom_unique data wf site _)
  · exact same

/-- The leaf has no empty edge: empty whole-cut edges are allocated free. -/
theorem leaf_noEmpty (edge : (OutF).Edge) : (OutF).edgeForm edge ≠ .emptyEnd := by
  intro empty
  have emptyWhole : (Whole).edgeForm (generalCutOutputEdgeEquiv data wf S false edge).val = .emptyEnd :=
    (generalCutOutputEdgeEquiv_edgeForm data wf S false edge).trans empty
  have free := generalCutEdgeFree_of_emptyEnd data wf S
    (generalCutOutputEdgeEquiv data wf S false edge).val emptyWhole
  have fixed := generalCutOutputEdgeEquiv_allocation data wf S false edge
  rw [decide_eq_true free] at fixed
  cases fixed

/-- Every leaf edge is the leaf edge of a port of the site. -/
theorem exists_leafEdge (edge : (OutF).Edge) :
    ∃ (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site),
      leafEdge data wf site port atSite = edge := by
  obtain ⟨leaf, incident⟩ := ((OutF).edge_ne_emptyEnd_iff_exists_port (lwf).linePathWellFormed edge).mp
    (leaf_noEmpty data wf site edge)
  refine ⟨(generalCutOutputPortEquiv data wf S false leaf).val, leaf_port_atSite data wf site leaf, ?_⟩
  change (OutF).portEdge (leafPort data wf site _ _) = edge
  rw [leafPort_of_original]
  exact incident

/-- Every leaf edge is an end: the leaf has one atom and no loop. -/
theorem leafEdge_not_bond (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site) :
    (OutF).edgeForm (leafEdge data wf site port atSite) ≠ .bond := by
  intro bond
  obtain ⟨other, sameEdge, otherSide⟩ :=
    (OutF).exists_other_port_of_bond (lwf).linePathWellFormed bond
  exact (OutF).portAtom_ne_of_bond_ports (lwf).parentAcyclic bond sameEdge otherSide
    ((leafAtom_unique data wf site _).trans (leafAtom_unique data wf site _).symm)

/-- The leaf edge of a bottom port of the site is a bottom end. -/
theorem leafEdge_isBottomEnd (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bottom : data.incidence.portSide port = .bottom) :
    (OutF).IsBottomEnd (leafEdge data wf site port atSite) := by
  rw [RawIncidence.isBottomEnd_iff]
  refine ⟨?_, Or.inr ⟨leafPort data wf site port atSite, ((OutF).mem_portsOfEdge _ _).mpr rfl, ?_⟩⟩
  · rw [RawIncidence.mem_endEdges]
    cases form : (OutF).edgeForm (leafEdge data wf site port atSite) with
    | bond => exact absurd form (leafEdge_not_bond data wf site port atSite)
    | nonemptyEnd status =>
        cases status with
        | free => exact Or.inl rfl
        | fixed => exact Or.inr (Or.inl rfl)
    | emptyEnd => exact Or.inr (Or.inr rfl)
  · rw [leafPort_side']
    exact bottom

/-- The leaf edge of a top port of the site is a top end. -/
theorem leafEdge_isTopEnd (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (top : data.incidence.portSide port = .top) :
    (OutF).IsTopEnd (leafEdge data wf site port atSite) := by
  rw [RawIncidence.isTopEnd_iff]
  refine ⟨?_, Or.inr ⟨leafPort data wf site port atSite, ((OutF).mem_portsOfEdge _ _).mpr rfl, ?_⟩⟩
  · rw [RawIncidence.mem_endEdges]
    cases form : (OutF).edgeForm (leafEdge data wf site port atSite) with
    | bond => exact absurd form (leafEdge_not_bond data wf site port atSite)
    | nonemptyEnd status =>
        cases status with
        | free => exact Or.inl rfl
        | fixed => exact Or.inr (Or.inl rfl)
    | emptyEnd => exact Or.inr (Or.inr rfl)
  · rw [leafPort_side']
    exact top

/-- Every leaf bottom end is the leaf edge of a bottom port of the site. -/
theorem exists_leafEdge_bottom (edge : (OutF).BottomEnd) :
    ∃ (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site),
      data.incidence.portSide port = .bottom ∧ leafEdge data wf site port atSite = edge.val := by
  obtain ⟨port, atSite, same⟩ := exists_leafEdge data wf site edge.val
  refine ⟨port, atSite, ?_, same⟩
  have bottom := edge.property
  rw [RawIncidence.isBottomEnd_iff] at bottom
  rcases bottom.2 with empty | ⟨other, member, otherSide⟩
  · exact absurd empty (leaf_noEmpty data wf site _)
  · obtain ⟨status, form⟩ : ∃ status, (OutF).edgeForm edge.val = .nonemptyEnd status := by
      cases form : (OutF).edgeForm edge.val with
      | bond => exact absurd (same ▸ form) (leafEdge_not_bond data wf site port atSite)
      | nonemptyEnd status => exact ⟨status, rfl⟩
      | emptyEnd => exact absurd form (leaf_noEmpty data wf site _)
    have card := (lwf).linePathWellFormed.nonemptyEndArity _ status form
    have memberSelf : leafPort data wf site port atSite ∈ (OutF).portsOfEdge edge.val :=
      ((OutF).mem_portsOfEdge _ _).mpr same
    rw [← leafPort_side' data wf site port atSite, Finset.card_le_one.mp card.le _ memberSelf _ member]
    exact otherSide

/-- Every leaf top end is the leaf edge of a top port of the site. -/
theorem exists_leafEdge_top (edge : (OutF).TopEnd) :
    ∃ (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site),
      data.incidence.portSide port = .top ∧ leafEdge data wf site port atSite = edge.val := by
  obtain ⟨port, atSite, same⟩ := exists_leafEdge data wf site edge.val
  refine ⟨port, atSite, ?_, same⟩
  have top := edge.property
  rw [RawIncidence.isTopEnd_iff] at top
  rcases top.2 with empty | ⟨other, member, otherSide⟩
  · exact absurd empty (leaf_noEmpty data wf site _)
  · obtain ⟨status, form⟩ : ∃ status, (OutF).edgeForm edge.val = .nonemptyEnd status := by
      cases form : (OutF).edgeForm edge.val with
      | bond => exact absurd (same ▸ form) (leafEdge_not_bond data wf site port atSite)
      | nonemptyEnd status => exact ⟨status, rfl⟩
      | emptyEnd => exact absurd form (leaf_noEmpty data wf site _)
    have card := (lwf).linePathWellFormed.nonemptyEndArity _ status form
    have memberSelf : leafPort data wf site port atSite ∈ (OutF).portsOfEdge edge.val :=
      ((OutF).mem_portsOfEdge _ _).mpr same
    rw [← leafPort_side' data wf site port atSite, Finset.card_le_one.mp card.le _ memberSelf _ member]
    exact otherSide

/-! ## Which leaf ends are fixed -/

/-- A bottom end of the source at the site stays a non-fixed leaf end
(fixed-top source). -/
theorem leafEdge_bottomEnd_not_fixed (fixedAreTop : FixedEndsAreTop data)
    (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bottom : data.incidence.portSide port = .bottom)
    (notBond : data.incidence.edgeForm (data.incidence.portEdge port) ≠ .bond) :
    (OutF).edgeForm (leafEdge data wf site port atSite) ≠ .nonemptyEnd .fixed := by
  rw [leafPort_edgeForm_end data wf site port atSite notBond]
  intro fixed
  have top := fixedAreTop _ ((data.incidence.mem_fixedEndEdges _).mpr fixed)
  rw [RawIncidence.isTopEnd_iff] at top
  rcases top.2 with empty | ⟨other, member, otherSide⟩
  · rw [fixed] at empty
    cases empty
  · have card := wf.linePathWellFormed.nonemptyEndArity _ .fixed fixed
    have memberSelf : port ∈ data.incidence.portsOfEdge (data.incidence.portEdge port) :=
      (data.incidence.mem_portsOfEdge _ _).mpr rfl
    rw [Finset.card_le_one.mp card.le _ memberSelf _ member, otherSide] at bottom
    cases bottom

/-- The serial top port of a bottom port of the site. -/
def serialTopPort (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bottom : data.incidence.portSide port = .bottom) : data.incidence.Port :=
  Classical.choose (data.incidence.existsUnique_definition73TopPort_of_bottomPort hp
    ((data.incidence.mem_bottomPortsAt _ _).mpr ⟨atSite, bottom⟩)).exists

theorem serialTopPort_pair (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bottom : data.incidence.portSide port = .bottom) :
    data.incidence.Definition73SerialPairAt site port (serialTopPort data wf site port atSite bottom) :=
  Classical.choose_spec (data.incidence.existsUnique_definition73TopPort_of_bottomPort hp
    ((data.incidence.mem_bottomPortsAt _ _).mpr ⟨atSite, bottom⟩)).exists

theorem serialTopPort_atom (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bottom : data.incidence.portSide port = .bottom) :
    data.incidence.portAtom (serialTopPort data wf site port atSite bottom) = site :=
  ((data.incidence.mem_topPortsAt _ _).mp (serialTopPort_pair data wf site port atSite bottom).2.1).1

theorem serialTopPort_side (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bottom : data.incidence.portSide port = .bottom) :
    data.incidence.portSide (serialTopPort data wf site port atSite bottom) = .top :=
  ((data.incidence.mem_topPortsAt _ _).mp (serialTopPort_pair data wf site port atSite bottom).2.1).2

theorem serialTopPort_serial (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bottom : data.incidence.portSide port = .bottom) :
    data.incidence.SerialPortsAt (serialTopPort data wf site port atSite bottom) port := by
  refine ⟨(serialTopPort_atom data wf site port atSite bottom).trans atSite.symm, ?_,
    (serialTopPort_pair data wf site port atSite bottom).2.2.symm⟩
  rw [serialTopPort_side, bottom]
  exact fun same => by cases same

/-- **A fixed-allocated complementary line through a free top end.** A top
port of the site carrying a non-fixed end is the top port of a complementary
line allocated to the leaf. -/
theorem exists_fixedLine_of_topPort {port : data.incidence.Port}
    (atSite : data.incidence.portAtom port = site) (top : data.incidence.portSide port = .top)
    (notBond : data.incidence.edgeForm (data.incidence.portEdge port) ≠ .bond)
    (notFixed : data.incidence.edgeForm (data.incidence.portEdge port) ≠ .nonemptyEnd .fixed) :
    ∃ line : FixedOriginalComplementTop data wf S, fixedLineTopPort data wf site line = port := by
  have isTop : data.incidence.IsTopEnd (data.incidence.portEdge port) := by
    rw [RawIncidence.isTopEnd_iff]
    refine ⟨?_, Or.inr ⟨port, (data.incidence.mem_portsOfEdge _ _).mpr rfl, top⟩⟩
    rw [RawIncidence.mem_endEdges]
    cases form : data.incidence.edgeForm (data.incidence.portEdge port) with
    | bond => exact absurd form notBond
    | nonemptyEnd status =>
        cases status with
        | free => exact Or.inl rfl
        | fixed => exact Or.inr (Or.inl rfl)
    | emptyEnd => exact Or.inr (Or.inr rfl)
  let topEnd : data.incidence.TopEnd := ⟨data.incidence.portEdge port, isTop⟩
  have topOfLine : wf.linePathWellFormed.lineEnds.topEndOf
      (data.incidence.lineOfEdge (data.incidence.portEdge port)) = topEnd :=
    wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge topEnd
  let complement : ComplementTopLine hp := ⟨data.incidence.lineOfEdge (data.incidence.portEdge port), by
    rw [topOfLine]
    intro fixed
    exact notFixed ((data.incidence.mem_fixedEndEdges _).mp fixed)⟩
  have allocatedFixed : ¬ OriginalComplementTopFree data wf S complement := by
    intro free
    unfold OriginalComplementTopFree GeneralCutEdgeFree at free
    have incident := free port (by
      rw [generalCutTopEndEmbedding_edge]
      apply (generalCutRetainedEnd_portEdge_iff hp ha S _ port).mpr
      change data.incidence.portEdge port = (wf.linePathWellFormed.lineEnds.topEndOf
        (data.incidence.lineOfEdge (data.incidence.portEdge port))).val
      rw [topOfLine])
    exact (Finset.mem_erase.mp incident).1 atSite
  refine ⟨⟨complement, allocatedFixed⟩, ?_⟩
  apply wf.linePathWellFormed.eq_port_of_same_edge_on_side _
    (fixedLineTopPort_side data wf site _) top
  rw [fixedLineTopPort_edge]
  change (wf.linePathWellFormed.lineEnds.topEndOf
    (data.incidence.lineOfEdge (data.incidence.portEdge port))).val = _
  rw [topOfLine]

/-- The bottom port of a fixed-allocated line whose top port is the serial top
of a bottom port `port` is `port` itself. -/
theorem fixedLineBottomPort_eq (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bottom : data.incidence.portSide port = .bottom) (line : FixedOriginalComplementTop data wf S)
    (same : fixedLineTopPort data wf site line = serialTopPort data wf site port atSite bottom) :
    fixedLineBottomPort data wf site line = port := by
  have unique := data.incidence.existsUnique_definition73BottomPort_of_topPort hp
    ((data.incidence.mem_topPortsAt _ _).mpr ⟨fixedLineTopPort_atom data wf site line,
      fixedLineTopPort_side data wf site line⟩)
  have pair := serialTopPort_pair data wf site port atSite bottom
  rw [← same] at pair
  exact unique.unique (fixedLineBottomPort_pair data wf site line) pair

/-! ## The free leaf bottoms under a free top -/

/-- A fixed-allocated complementary line whose bottom port at the site is not a
bond (its line is untouched by the cut at the site). -/
abbrev ULine := {line : FixedOriginalComplementTop data wf S //
  data.incidence.edgeForm (data.incidence.portEdge (fixedLineBottomPort data wf site line)) ≠ .bond}

/-- The leaf bottom end of a `ULine`. -/
def uBottomEdge (line : ULine data wf site) : (OutF).BottomEnd :=
  ⟨leafEdge data wf site (fixedLineBottomPort data wf site line.val)
      (fixedLineBottomPort_atom data wf site line.val),
    leafEdge_isBottomEnd data wf site _ _ (fixedLineBottomPort_side data wf site line.val)⟩

theorem uBottomEdge_injective : Function.Injective (uBottomEdge data wf site) := by
  intro first second same
  have ports := leafEdge_injective data wf site _ _ (congrArg Subtype.val same)
  apply Subtype.ext
  apply fixedLine_eq_of_bottom_line data wf site
  rw [ports]

theorem uBottomEdge_not_fixed (fixedAreTop : FixedEndsAreTop data) (line : ULine data wf site) :
    (uBottomEdge data wf site line).val ∉ (OutF).fixedEndEdges := by
  intro fixed
  exact leafEdge_bottomEnd_not_fixed data wf site fixedAreTop _ _
    (fixedLineBottomPort_side data wf site line.val) line.property
    (((OutF).mem_fixedEndEdges _).mp fixed)

theorem leafEdge_congr {first second : data.incidence.Port} (same : first = second)
    (firstAt : data.incidence.portAtom first = site) (secondAt : data.incidence.portAtom second = site) :
    leafEdge data wf site first firstAt = leafEdge data wf site second secondAt := by
  subst same
  rfl

/-! ## The O-site in the leaf: kind, serial ports, transparency -/

theorem leafAtom_kind (kind : data.incidence.atomKind site = .O) (atom : (OutF).Atom) :
    (OutF).atomKind atom = .O := by
  rw [(RawIncidence.p1218_actual_output_literal_decoders data wf S false).1 atom]
  have outside := of_decide_eq_false (generalCutOutputAtomEquiv data wf S false atom).property
  have same : (generalCutOutputAtomEquiv data wf S false atom).val = site := by
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using outside
  rw [same]
  exact kind

theorem leafPort_serial_iff {first second : data.incidence.Port}
    (firstAt : data.incidence.portAtom first = site) (secondAt : data.incidence.portAtom second = site) :
    (OutF).SerialPortsAt (leafPort data wf site first firstAt) (leafPort data wf site second secondAt) ↔
      data.incidence.SerialPortsAt first second := by
  rw [outputPort_serial, leafPort_original, leafPort_original]

/-- **Transparency of the leaf**: a regular leaf state carries one phase on two
serial ports of the O-site. -/
theorem leaf_transparent (kind : data.incidence.atomKind site = .O) {d : ℕ}
    (pB : (OutF).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (regular : ∀ atom, leaf ∈ (pB atom).definition73RegularContactStateSet epsilon)
    {first second : data.incidence.Port} (firstAt : data.incidence.portAtom first = site)
    (secondAt : data.incidence.portAtom second = site)
    (serial : data.incidence.SerialPortsAt first second) :
    leaf.1 (leafEdge data wf site first firstAt) = leaf.1 (leafEdge data wf site second secondAt) := by
  have leafSerial := (leafPort_serial_iff data wf site firstAt secondAt).mpr serial
  have same := (OutF).sameMaximalOvSegment_of_serialPortsAt
    (leafAtom_kind data wf site kind _) leafSerial
  exact (lwf).linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    pB epsilon leaf regular same

include wf in
/-- **Transparency of the source at the O-site.** -/
theorem source_transparent (kind : data.incidence.atomKind site = .O) {d : ℕ}
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    {first second : data.incidence.Port} (firstAt : data.incidence.portAtom first = site)
    (serial : data.incidence.SerialPortsAt first second) :
    state.1 (data.incidence.portEdge first) = state.1 (data.incidence.portEdge second) :=
  wf.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment presentations
    epsilon state regular
    (data.incidence.sameMaximalOvSegment_of_serialPortsAt (by rw [firstAt]; exact kind) serial)

/-! ## Serial partners at the site -/

/-- The serial bottom port of a top port of the site. -/
def serialBottomPort (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (top : data.incidence.portSide port = .top) : data.incidence.Port :=
  Classical.choose (data.incidence.existsUnique_definition73BottomPort_of_topPort wf.linePathWellFormed
    ((data.incidence.mem_topPortsAt _ _).mpr ⟨atSite, top⟩)).exists

theorem serialBottomPort_pair (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (top : data.incidence.portSide port = .top) :
    data.incidence.Definition73SerialPairAt site (serialBottomPort data wf site port atSite top) port :=
  Classical.choose_spec (data.incidence.existsUnique_definition73BottomPort_of_topPort
    wf.linePathWellFormed ((data.incidence.mem_topPortsAt _ _).mpr ⟨atSite, top⟩)).exists

theorem serialBottomPort_atom (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (top : data.incidence.portSide port = .top) :
    data.incidence.portAtom (serialBottomPort data wf site port atSite top) = site :=
  ((data.incidence.mem_bottomPortsAt _ _).mp (serialBottomPort_pair data wf site port atSite top).1).1

theorem serialBottomPort_side (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (top : data.incidence.portSide port = .top) :
    data.incidence.portSide (serialBottomPort data wf site port atSite top) = .bottom :=
  ((data.incidence.mem_bottomPortsAt _ _).mp (serialBottomPort_pair data wf site port atSite top).1).2

theorem serialBottomPort_serial (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (top : data.incidence.portSide port = .top) :
    data.incidence.SerialPortsAt port (serialBottomPort data wf site port atSite top) := by
  refine ⟨atSite.trans (serialBottomPort_atom data wf site port atSite top).symm, ?_,
    (serialBottomPort_pair data wf site port atSite top).2.2.symm⟩
  rw [top, serialBottomPort_side]
  exact fun same => by cases same

/-- The serial top port of the serial bottom port of a top port is that port. -/
theorem serialTopPort_serialBottomPort (port : data.incidence.Port)
    (atSite : data.incidence.portAtom port = site) (top : data.incidence.portSide port = .top) :
    serialTopPort data wf site (serialBottomPort data wf site port atSite top)
        (serialBottomPort_atom data wf site port atSite top)
        (serialBottomPort_side data wf site port atSite top) = port := by
  have unique := data.incidence.existsUnique_definition73TopPort_of_bottomPort wf.linePathWellFormed
    (serialBottomPort_pair data wf site port atSite top).1
  exact unique.unique (serialTopPort_pair data wf site _ _ _) (serialBottomPort_pair data wf site port atSite top)

/-- A bottom port of the site serial to a top port `port` is its serial bottom port. -/
theorem eq_serialBottomPort (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (top : data.incidence.portSide port = .top) {other : data.incidence.Port}
    (serial : data.incidence.SerialPortsAt port other) :
    other = serialBottomPort data wf site port atSite top := by
  have unique := data.incidence.existsUnique_definition73BottomPort_of_topPort wf.linePathWellFormed
    ((data.incidence.mem_topPortsAt _ _).mpr ⟨atSite, top⟩)
  have pair := serialPair_of_serialPortsAt data serial top
  rw [atSite] at pair
  exact unique.unique pair (serialBottomPort_pair data wf site port atSite top)

/-! ## Leaf ends at the top ports of the site -/

/-- A top bond of the site over a bottom bond gives a free leaf end (the
internal simple pair). -/
theorem leafEdge_topBond_internal (kind : data.incidence.atomKind site = .O)
    (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (top : data.incidence.portSide port = .top)
    (partnerBond : data.incidence.edgeForm
      (data.incidence.portEdge (serialBottomPort data wf site port atSite top)) = .bond) :
    (OutF).edgeForm (leafEdge data wf site port atSite) = .nonemptyEnd .free :=
  leafPort_edgeForm_internal data wf site port atSite bond top
    ((siteIndex_lt_iff_serial_bond data wf site kind atSite bond top
      (serialBottomPort_serial data wf site port atSite top)).mpr partnerBond)

/-- A top bond of the site over a bottom end gives a fixed leaf end (the
class's copy). -/
theorem leafEdge_topBond_copy (kind : data.incidence.atomKind site = .O)
    (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (top : data.incidence.portSide port = .top)
    (partnerNotBond : data.incidence.edgeForm
      (data.incidence.portEdge (serialBottomPort data wf site port atSite top)) ≠ .bond) :
    (OutF).edgeForm (leafEdge data wf site port atSite) = .nonemptyEnd .fixed :=
  leafPort_edgeForm_topCopy data wf site port atSite bond top
    (fun lt => partnerNotBond ((siteIndex_lt_iff_serial_bond data wf site kind atSite bond top
      (serialBottomPort_serial data wf site port atSite top)).mp lt))

/-- A fixed top end of the leaf sits over a bottom port of the site that is not
a bond. -/
theorem leafTop_fixed_partner_notBond (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (top : data.incidence.portSide port = .top)
    (fixed : (OutF).edgeForm (leafEdge data wf site port atSite) = .nonemptyEnd .fixed) :
    data.incidence.edgeForm
      (data.incidence.portEdge (serialBottomPort data wf site port atSite top)) ≠ .bond := by
  intro partnerBond
  by_cases bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond
  · rw [leafEdge_topBond_internal data wf site kind port atSite bond top partnerBond] at fixed
    cases fixed
  · rw [leafPort_edgeForm_end data wf site port atSite bond] at fixed
    exact pins port _ atSite (serialBottomPort_serial data wf site port atSite top)
      (serialBottomPort_side data wf site port atSite top) partnerBond fixed

/-! ## Serial edges in the leaf and the pinned bottom value -/

/-- The leaf edges of a top port of the site and of its serial bottom port are
serial at the leaf atom. -/
theorem leaf_serialAt (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (top : data.incidence.portSide port = .top) :
    (OutF).SerialAt (leafAtom data wf site)
      (leafEdge data wf site (serialBottomPort data wf site port atSite top)
        (serialBottomPort_atom data wf site port atSite top))
      (leafEdge data wf site port atSite) := by
  have leafSerial := (leafPort_serial_iff data wf site atSite
    (serialBottomPort_atom data wf site port atSite top)).mpr
      (serialBottomPort_serial data wf site port atSite top)
  refine ⟨?_, ?_, leafSerial.2.2.symm⟩
  · exact ((OutF).edgeAtAtomOnSide_iff _ _ _).mpr ⟨_, leafAtom_unique data wf site _,
      (leafPort_side' data wf site _ _).trans (serialBottomPort_side data wf site port atSite top), rfl⟩
  · exact ((OutF).edgeAtAtomOnSide_iff _ _ _).mpr ⟨_, leafAtom_unique data wf site _,
      (leafPort_side' data wf site _ _).trans top, rfl⟩

/-- The only leaf edge serial above the leaf edge of the serial bottom port of
`port` is the leaf edge of `port`. -/
theorem leaf_serialAt_unique (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (top : data.incidence.portSide port = .top) {atom : (OutF).Atom} {upper : (OutF).Edge}
    (serial : (OutF).SerialAt atom
      (leafEdge data wf site (serialBottomPort data wf site port atSite top)
        (serialBottomPort_atom data wf site port atSite top)) upper) :
    upper = leafEdge data wf site port atSite := by
  rw [leafAtom_unique data wf site atom] at serial
  exact ((OutF).serialAt_edges_eq_of_same_atom_line (lwf).linePathWellFormed rfl rfl serial
    (leaf_serialAt data wf site port atSite top)).2

/-- **The pinned value of a leaf bottom end under a fixed top end** is the value
of that top end. -/
theorem pinnedBottom_leaf {d : ℕ}
    (fixedValues : Definition73FixedPhaseConfiguration d (OutF))
    (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (top : data.incidence.portSide port = .top)
    (topFixed : leafEdge data wf site port atSite ∈ (OutF).fixedEndEdges)
    (bottomNotFixed : leafEdge data wf site (serialBottomPort data wf site port atSite top)
      (serialBottomPort_atom data wf site port atSite top) ∉ (OutF).fixedEndEdges) :
    pinnedBottom (generalCutOutputData data wf S false) d fixedValues
        ⟨leafEdge data wf site (serialBottomPort data wf site port atSite top)
          (serialBottomPort_atom data wf site port atSite top),
          leafEdge_isBottomEnd data wf site _ _ (serialBottomPort_side data wf site port atSite top)⟩ =
      fixedValues ⟨leafEdge data wf site port atSite, topFixed⟩ := by
  unfold pinnedBottom
  rw [dite_eq_right bottomNotFixed]
  apply Finset.sum_eq_single_of_mem
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨leafAtom data wf site, leaf_serialAt data wf site port atSite top⟩⟩
  · intro other member different
    exfalso
    apply different
    obtain ⟨atom, serial⟩ := (Finset.mem_filter.mp member).2
    exact Subtype.ext (leaf_serialAt_unique data wf site port atSite top serial)

/-! ## Leaf bottoms: copies, U-line bottoms and pinned bottoms -/

theorem uBottomEdge_val (line : ULine data wf site) :
    (uBottomEdge data wf site line).val = leafEdge data wf site (fixedLineBottomPort data wf site line.val)
      (fixedLineBottomPort_atom data wf site line.val) := rfl

/-- A U-line bottom has a non-fixed top end over it. -/
theorem uLine_top_notFixed (line : ULine data wf site) :
    (OutF).edgeForm (leafEdge data wf site (fixedLineTopPort data wf site line.val)
      (fixedLineTopPort_atom data wf site line.val)) ≠ .nonemptyEnd .fixed := by
  rw [leafPort_edgeForm_end data wf site _ _ (fixedLineTopPort_notBond data wf site line.val)]
  exact fixedLineTopPort_notFixed data wf site line.val

/-- A bottom end of the site that is not a bond, under a top end of the leaf
that is not fixed, is a U-line bottom. -/
theorem exists_uLine_of_topNotFixed (kind : data.incidence.atomKind site = .O)
    (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (bottom : data.incidence.portSide port = .bottom)
    (notBond : data.incidence.edgeForm (data.incidence.portEdge port) ≠ .bond)
    (topNotFixed : (OutF).edgeForm (leafEdge data wf site (serialTopPort data wf site port atSite bottom)
      (serialTopPort_atom data wf site port atSite bottom)) ≠ .nonemptyEnd .fixed) :
    ∃ line : ULine data wf site, (uBottomEdge data wf site line).val = leafEdge data wf site port atSite := by
  let upper := serialTopPort data wf site port atSite bottom
  have upperAt : data.incidence.portAtom upper = site := serialTopPort_atom data wf site port atSite bottom
  have upperTop : data.incidence.portSide upper = .top := serialTopPort_side data wf site port atSite bottom
  have upperNotBond : data.incidence.edgeForm (data.incidence.portEdge upper) ≠ .bond := by
    intro upperBond
    apply topNotFixed
    have partner : serialBottomPort data wf site upper upperAt upperTop = port :=
      (eq_serialBottomPort data wf site upper upperAt upperTop
        (serialTopPort_serial data wf site port atSite bottom)).symm
    apply leafEdge_topBond_copy data wf site kind upper upperAt upperBond upperTop
    rw [partner]
    exact notBond
  have upperNotFixed : data.incidence.edgeForm (data.incidence.portEdge upper) ≠ .nonemptyEnd .fixed := by
    rw [← leafPort_edgeForm_end data wf site upper upperAt upperNotBond]
    exact topNotFixed
  obtain ⟨line, topSame⟩ := exists_fixedLine_of_topPort data wf site upperAt upperTop upperNotBond
    upperNotFixed
  have bottomSame : fixedLineBottomPort data wf site line = port :=
    fixedLineBottomPort_eq data wf site port atSite bottom line topSame
  have lineNotBond : data.incidence.edgeForm
      (data.incidence.portEdge (fixedLineBottomPort data wf site line)) ≠ .bond := by
    rw [bottomSame]
    exact notBond
  exact ⟨⟨line, lineNotBond⟩, leafEdge_congr data wf site bottomSame _ _⟩

/-- **The three kinds of leaf bottom end.** A leaf bottom end is a fixed copy,
a U-line bottom, or a non-fixed end under a fixed top end. -/
theorem leafBottom_cases (kind : data.incidence.atomKind site = .O) (fixedAreTop : FixedEndsAreTop data)
    (edge : (OutF).BottomEnd) :
    edge.val ∈ (OutF).fixedEndEdges ∨
      (∃ line : ULine data wf site, uBottomEdge data wf site line = edge) ∨
      ∃ (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
        (top : data.incidence.portSide port = .top),
        leafEdge data wf site port atSite ∈ (OutF).fixedEndEdges ∧
          leafEdge data wf site (serialBottomPort data wf site port atSite top)
            (serialBottomPort_atom data wf site port atSite top) = edge.val ∧
          leafEdge data wf site (serialBottomPort data wf site port atSite top)
            (serialBottomPort_atom data wf site port atSite top) ∉ (OutF).fixedEndEdges := by
  obtain ⟨lower, lowerAt, lowerBottom, same⟩ := exists_leafEdge_bottom data wf site edge
  by_cases lowerBond : data.incidence.edgeForm (data.incidence.portEdge lower) = .bond
  · left
    rw [← same, RawIncidence.mem_fixedEndEdges]
    exact leafPort_edgeForm_bottomBond data wf site lower lowerAt lowerBond lowerBottom
  · right
    let upper := serialTopPort data wf site lower lowerAt lowerBottom
    have upperAt : data.incidence.portAtom upper = site :=
      serialTopPort_atom data wf site lower lowerAt lowerBottom
    have upperTop : data.incidence.portSide upper = .top :=
      serialTopPort_side data wf site lower lowerAt lowerBottom
    have partner : serialBottomPort data wf site upper upperAt upperTop = lower :=
      (eq_serialBottomPort data wf site upper upperAt upperTop
        (serialTopPort_serial data wf site lower lowerAt lowerBottom)).symm
    by_cases upperFixed : (OutF).edgeForm (leafEdge data wf site upper upperAt) = .nonemptyEnd .fixed
    · right
      have lowerNotFixed := leafEdge_bottomEnd_not_fixed data wf site fixedAreTop lower lowerAt
        lowerBottom lowerBond
      refine ⟨upper, upperAt, upperTop, ((OutF).mem_fixedEndEdges _).mpr upperFixed, ?_, ?_⟩
      · rw [← same]
        exact leafEdge_congr data wf site partner _ _
      · rw [leafEdge_congr data wf site partner _ lowerAt, RawIncidence.mem_fixedEndEdges]
        exact lowerNotFixed
    · left
      obtain ⟨line, lineSame⟩ := exists_uLine_of_topNotFixed data wf site kind lower lowerAt lowerBottom
        lowerBond upperFixed
      exact ⟨line, Subtype.ext (lineSame.trans same)⟩

/-! ## The bottom boundary of the leaf -/

/-- **The bottom boundary of the leaf**: each U-line bottom reads `w`, every
other bottom end its pinned value. -/
def leafBottom {d : ℕ} (fixedValues : Definition73FixedPhaseConfiguration d (OutF))
    (w : ULine data wf site → PhasePoint d) : Definition73BottomEndPhaseConfiguration d (OutF) :=
  fun edge => if h : ∃ line, uBottomEdge data wf site line = edge then w (Classical.choose h)
    else pinnedBottom (generalCutOutputData data wf S false) d fixedValues edge

theorem leafBottom_uLine {d : ℕ} (fixedValues : Definition73FixedPhaseConfiguration d (OutF))
    (w : ULine data wf site → PhasePoint d) (line : ULine data wf site) :
    leafBottom data wf site fixedValues w (uBottomEdge data wf site line) = w line := by
  have h : ∃ other, uBottomEdge data wf site other = uBottomEdge data wf site line := ⟨line, rfl⟩
  unfold leafBottom
  rw [dite_eq_left h, uBottomEdge_injective data wf site (Classical.choose_spec h)]

theorem leafBottom_of_not_uLine {d : ℕ} (fixedValues : Definition73FixedPhaseConfiguration d (OutF))
    (w : ULine data wf site → PhasePoint d) (edge : (OutF).BottomEnd)
    (notU : ¬ ∃ line, uBottomEdge data wf site line = edge) :
    leafBottom data wf site fixedValues w edge =
      pinnedBottom (generalCutOutputData data wf S false) d fixedValues edge := by
  unfold leafBottom
  rw [dite_eq_right notU]

theorem leafBottom_fixed (fixedAreTop : FixedEndsAreTop data) {d : ℕ}
    (fixedValues : Definition73FixedPhaseConfiguration d (OutF))
    (w : ULine data wf site → PhasePoint d) (edge : (OutF).BottomEnd)
    (fixed : edge.val ∈ (OutF).fixedEndEdges) :
    leafBottom data wf site fixedValues w edge = fixedValues ⟨edge.val, fixed⟩ := by
  have notU : ¬ ∃ line, uBottomEdge data wf site line = edge := by
    rintro ⟨line, same⟩
    apply uBottomEdge_not_fixed data wf site fixedAreTop line
    rw [same]
    exact fixed
  rw [leafBottom_of_not_uLine data wf site fixedValues w edge notU]
  unfold pinnedBottom
  rw [dite_eq_left fixed]

theorem measurable_leafBottom {d : ℕ} :
    Measurable (fun pair : Definition73FixedPhaseConfiguration d (OutF) × (ULine data wf site → PhasePoint d) =>
      leafBottom data wf site pair.1 pair.2) := by
  apply Measurable.of_eval
  intro edge
  unfold leafBottom
  by_cases h : ∃ line, uBottomEdge data wf site line = edge
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [dite_eq_right h]
    exact (measurable_pi_apply edge).comp ((measurable_pinnedBottom _ d).comp measurable_fst)

/-! ## U-lines in the pinned and unpinned cases -/

/-- If the leaf has a fixed top end, there is no U-line: the other line through
the site carries the bottom bond of the O-site peel. -/
theorem isEmpty_uLine (kind : data.incidence.atomKind site = .O)
    (bottomBond : ∃ port : data.incidence.Port, data.incidence.portAtom port = site ∧
      data.incidence.portSide port = .bottom ∧
      data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (fixedTop : ∃ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ∧ (OutF).IsTopEnd edge) :
    IsEmpty (ULine data wf site) := by
  constructor
  intro line
  obtain ⟨edge, edgeFixed, edgeTop⟩ := fixedTop
  obtain ⟨pinned, pinnedAt, pinnedTop, pinnedSame⟩ := exists_leafEdge_top data wf site ⟨edge, edgeTop⟩
  have pinnedFixed : (OutF).edgeForm (leafEdge data wf site pinned pinnedAt) = .nonemptyEnd .fixed := by
    rw [pinnedSame]
    exact ((OutF).mem_fixedEndEdges _).mp edgeFixed
  let pinnedBottomPort := serialBottomPort data wf site pinned pinnedAt pinnedTop
  have pinnedBottomNotBond := leafTop_fixed_partner_notBond data wf site kind pins pinned pinnedAt
    pinnedTop pinnedFixed
  let upper := fixedLineTopPort data wf site line.val
  let lower := fixedLineBottomPort data wf site line.val
  have different : lower ≠ pinnedBottomPort := by
    intro same
    have upperSame : upper = pinned := by
      have unique := data.incidence.existsUnique_definition73TopPort_of_bottomPort
        wf.linePathWellFormed (serialBottomPort_pair data wf site pinned pinnedAt pinnedTop).1
      have pair : data.incidence.Definition73SerialPairAt site pinnedBottomPort upper := by
        have original := fixedLineBottomPort_pair data wf site line.val
        change data.incidence.Definition73SerialPairAt site lower upper at original
        rw [same] at original
        exact original
      exact unique.unique pair (serialBottomPort_pair data wf site pinned pinnedAt pinnedTop)
    apply uLine_top_notFixed data wf site line
    change (OutF).edgeForm (leafEdge data wf site upper _) = _
    rw [leafEdge_congr data wf site upperSame _ pinnedAt]
    exact pinnedFixed
  obtain ⟨bond, bondAt, bondBottom, bondIsBond⟩ := bottomBond
  have members : ({lower, pinnedBottomPort, bond} : Finset data.incidence.Port) ⊆
      data.incidence.bottomPortsAt site := by
    intro port member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact (data.incidence.mem_bottomPortsAt _ _).mpr ⟨fixedLineBottomPort_atom data wf site line.val,
        fixedLineBottomPort_side data wf site line.val⟩
    · exact (data.incidence.mem_bottomPortsAt _ _).mpr ⟨serialBottomPort_atom data wf site pinned
        pinnedAt pinnedTop, serialBottomPort_side data wf site pinned pinnedAt pinnedTop⟩
    · exact (data.incidence.mem_bottomPortsAt _ _).mpr ⟨bondAt, bondBottom⟩
  have bondNotLower : bond ≠ lower := by
    intro same
    apply line.property
    change data.incidence.edgeForm (data.incidence.portEdge lower) = .bond
    rw [← same]
    exact bondIsBond
  have bondNotPinned : bond ≠ pinnedBottomPort := by
    intro same
    apply pinnedBottomNotBond
    change data.incidence.edgeForm (data.incidence.portEdge pinnedBottomPort) = .bond
    rw [← same]
    exact bondIsBond
  have card := Finset.card_le_card members
  rw [wf.atomsHaveTwoBottomPorts site, Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨different, bondNotLower.symm⟩),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton]
      exact bondNotPinned.symm), Finset.card_singleton] at card
  omega

/-- If the leaf has no fixed top end, its non-fixed bottom ends are exactly the
U-line bottoms. -/
def uEquiv (kind : data.incidence.atomKind site = .O) (fixedAreTop : FixedEndsAreTop data)
    (noFixedTop : ¬ ∃ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ∧ (OutF).IsTopEnd edge) :
    ULine data wf site ≃ RetainedFixedBottomDisintegration.ComplementBottomEdge (OutF) :=
  Equiv.ofBijective (fun line => ⟨uBottomEdge data wf site line,
      uBottomEdge_not_fixed data wf site fixedAreTop line⟩) (by
    constructor
    · intro first second same
      exact uBottomEdge_injective data wf site (congrArg Subtype.val same)
    · intro edge
      rcases leafBottom_cases data wf site kind fixedAreTop edge.val with
        fixed | ⟨line, same⟩ | ⟨port, atSite, top, topFixed, _, _⟩
      · exact absurd fixed edge.property
      · exact ⟨line, Subtype.ext same⟩
      · exact absurd ⟨_, topFixed, leafEdge_isTopEnd data wf site port atSite top⟩ noFixedTop)

theorem uEquiv_apply (kind : data.incidence.atomKind site = .O) (fixedAreTop : FixedEndsAreTop data)
    (noFixedTop : ¬ ∃ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ∧ (OutF).IsTopEnd edge)
    (line : ULine data wf site) :
    (uEquiv data wf site kind fixedAreTop noFixedTop line).val = uBottomEdge data wf site line := rfl

end Leaf

end

end Boltzmann.Molecule.Section14FixedTopOSite
