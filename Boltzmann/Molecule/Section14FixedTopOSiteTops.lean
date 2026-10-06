module

public import Boltzmann.Molecule.Section14FixedTopOSiteGeometry

/-!
# The complementary tops of a single-site fixed cut (node B4)

Locked arXiv:2408.07818v3, Definition 8.3(2) and Definition 8.12 (printed
pp. 68--72). Cut every atom but one `site` as free.

* A complementary top line of the source whose top end is allocated to the
  fixed output has its top end at a TOP port of the site
  (`fixedLineTopPort`); its serial BOTTOM port at the site is
  `fixedLineBottomPort`.
* When that bottom port is a bond, the site is the HIGHEST atom of the class of
  the bond (`fixedLine_siteIndex_zero`): the free output gets the class's top
  boundary.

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

section Tops

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf (Finset.univ.erase site))

/-! ## The site's top end on a fixed-allocated complementary line -/

/-- The top end of a complementary line allocated to the fixed output has a
port at the site. -/
theorem fixedLine_top_port (line : FixedOriginalComplementTop data wf S) :
    ∃ port : data.incidence.Port,
      data.incidence.portEdge port = (wf.linePathWellFormed.lineEnds.topEndOf line.val.val).val ∧
        data.incidence.portAtom port = site := by
  have notFree := line.property
  unfold OriginalComplementTopFree GeneralCutEdgeFree at notFree
  push Not at notFree
  obtain ⟨port, incident, outside⟩ := notFree
  refine ⟨port, ?_, ?_⟩
  · rw [generalCutTopEndEmbedding_edge] at incident
    exact (generalCutRetainedEnd_portEdge_iff hp ha S _ port).mp incident
  · simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using outside

/-- The site's port carrying the top end of a fixed-allocated complementary
line. -/
def fixedLineTopPort (line : FixedOriginalComplementTop data wf S) : data.incidence.Port :=
  Classical.choose (fixedLine_top_port data wf site line)

theorem fixedLineTopPort_edge (line : FixedOriginalComplementTop data wf S) :
    data.incidence.portEdge (fixedLineTopPort data wf site line) =
      (wf.linePathWellFormed.lineEnds.topEndOf line.val.val).val :=
  (Classical.choose_spec (fixedLine_top_port data wf site line)).1

theorem fixedLineTopPort_atom (line : FixedOriginalComplementTop data wf S) :
    data.incidence.portAtom (fixedLineTopPort data wf site line) = site :=
  (Classical.choose_spec (fixedLine_top_port data wf site line)).2

theorem fixedLineTopPort_notFixed (line : FixedOriginalComplementTop data wf S) :
    data.incidence.edgeForm (data.incidence.portEdge (fixedLineTopPort data wf site line)) ≠
      .nonemptyEnd .fixed := by
  rw [fixedLineTopPort_edge]
  intro fixed
  exact line.val.property ((data.incidence.mem_fixedEndEdges _).mpr fixed)

theorem fixedLineTopPort_notBond (line : FixedOriginalComplementTop data wf S) :
    data.incidence.edgeForm (data.incidence.portEdge (fixedLineTopPort data wf site line)) ≠ .bond := by
  rw [fixedLineTopPort_edge]
  have endEdge := ((data.incidence.isTopEnd_iff _).mp (wf.linePathWellFormed.lineEnds.topEndOf line.val.val).property).1
  rw [RawIncidence.mem_endEdges] at endEdge
  intro bond
  rw [bond] at endEdge
  rcases endEdge with impossible | impossible | impossible <;> cases impossible

theorem fixedLineTopPort_side (line : FixedOriginalComplementTop data wf S) :
    data.incidence.portSide (fixedLineTopPort data wf site line) = .top := by
  have top := (wf.linePathWellFormed.lineEnds.topEndOf line.val.val).property
  rw [data.incidence.isTopEnd_iff] at top
  rcases top with ⟨endEdge, empty | ⟨other, member, otherSide⟩⟩
  · exfalso
    have zero := wf.linePathWellFormed.emptyEndArity _ empty
    have present : fixedLineTopPort data wf site line ∈
        data.incidence.portsOfEdge (wf.linePathWellFormed.lineEnds.topEndOf line.val.val).val :=
      (data.incidence.mem_portsOfEdge _ _).mpr (fixedLineTopPort_edge data wf site line)
    rw [Finset.card_eq_zero] at zero
    rw [zero] at present
    exact Finset.notMem_empty _ present
  · have nonempty : data.incidence.edgeForm (wf.linePathWellFormed.lineEnds.topEndOf line.val.val).val ≠ .emptyEnd := by
      intro empty
      have zero := wf.linePathWellFormed.emptyEndArity _ empty
      rw [Finset.card_eq_zero] at zero
      rw [zero] at member
      exact Finset.notMem_empty _ member
    obtain ⟨status, form⟩ : ∃ status, data.incidence.edgeForm
        (wf.linePathWellFormed.lineEnds.topEndOf line.val.val).val = .nonemptyEnd status := by
      rw [RawIncidence.mem_endEdges] at endEdge
      rcases endEdge with free | fixed | empty
      · exact ⟨.free, free⟩
      · exact ⟨.fixed, fixed⟩
      · exact absurd empty nonempty
    have card := wf.linePathWellFormed.nonemptyEndArity _ status form
    have present : fixedLineTopPort data wf site line ∈
        data.incidence.portsOfEdge (wf.linePathWellFormed.lineEnds.topEndOf line.val.val).val :=
      (data.incidence.mem_portsOfEdge _ _).mpr (fixedLineTopPort_edge data wf site line)
    rw [Finset.card_le_one.mp card.le _ present _ member]
    exact otherSide

/-- The site's bottom port serial to the top end of a fixed-allocated
complementary line. -/
def fixedLineBottomPort (line : FixedOriginalComplementTop data wf S) : data.incidence.Port :=
  Classical.choose (data.incidence.existsUnique_definition73BottomPort_of_topPort hp
    ((data.incidence.mem_topPortsAt _ _).mpr
      ⟨fixedLineTopPort_atom data wf site line, fixedLineTopPort_side data wf site line⟩)).exists

theorem fixedLineBottomPort_pair (line : FixedOriginalComplementTop data wf S) :
    data.incidence.Definition73SerialPairAt site (fixedLineBottomPort data wf site line)
      (fixedLineTopPort data wf site line) :=
  Classical.choose_spec (data.incidence.existsUnique_definition73BottomPort_of_topPort hp
    ((data.incidence.mem_topPortsAt _ _).mpr
      ⟨fixedLineTopPort_atom data wf site line, fixedLineTopPort_side data wf site line⟩)).exists

theorem fixedLineBottomPort_atom (line : FixedOriginalComplementTop data wf S) :
    data.incidence.portAtom (fixedLineBottomPort data wf site line) = site :=
  ((data.incidence.mem_bottomPortsAt _ _).mp (fixedLineBottomPort_pair data wf site line).1).1

theorem fixedLineBottomPort_side (line : FixedOriginalComplementTop data wf S) :
    data.incidence.portSide (fixedLineBottomPort data wf site line) = .bottom :=
  ((data.incidence.mem_bottomPortsAt _ _).mp (fixedLineBottomPort_pair data wf site line).1).2

theorem fixedLine_serial (line : FixedOriginalComplementTop data wf S) :
    data.incidence.SerialPortsAt (fixedLineTopPort data wf site line)
      (fixedLineBottomPort data wf site line) := by
  refine ⟨(fixedLineTopPort_atom data wf site line).trans
    (fixedLineBottomPort_atom data wf site line).symm, ?_,
    (fixedLineBottomPort_pair data wf site line).2.2.symm⟩
  rw [fixedLineTopPort_side, fixedLineBottomPort_side]
  exact fun same => by cases same

/-! ## The site is the highest atom of the class of a bottom bond under a top end -/

/-- If the bottom port under the top end of a fixed-allocated complementary
line is a bond, the site is the highest atom of the bond's class. -/
theorem fixedLine_siteIndex_zero (line : FixedOriginalComplementTop data wf S)
    (bond : data.incidence.edgeForm (data.incidence.portEdge (fixedLineBottomPort data wf site line)) =
      .bond) :
    (siteIndex data wf site (portClass data wf site (fixedLineBottomPort_atom data wf site line)
      bond)).val = 0 := by
  by_contra nonzero
  let edgeClass := portClass data wf site (fixedLineBottomPort_atom data wf site line) bond
  let segment := canonicalOriginalSegment hp edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
  have positive : 0 < (siteIndex data wf site edgeClass).val := Nat.pos_of_ne_zero nonzero
  let upper := orderedOriginalBondPortEquiv hp segment (Incidence.topPort _ positive)
  have upperAtom : data.incidence.portAtom upper.val = site := by
    rw [orderedOriginalBondPortEquiv_atom hp ha segment hmax atomsNonempty]
    exact siteIndex_atom data wf site edgeClass
  have upperSide : data.incidence.portSide upper.val = .top :=
    orderedOriginalBondPortEquiv_side hp segment _
  obtain ⟨upperBond, upperEdge⟩ := upper.property
  obtain ⟨lowerBond, lowerEdge⟩ := (portInClass data wf site
    (fixedLineBottomPort_atom data wf site line) bond).property
  have upperMember : upperBond.val.val ∈ segment.edges :=
    (mem_bondsInSegment segment upperBond.val).mp upperBond.property
  have lowerMember : lowerBond.val.val ∈ segment.edges :=
    (mem_bondsInSegment segment lowerBond.val).mp lowerBond.property
  have upperPair : data.incidence.Definition73SerialPairAt site
      (fixedLineBottomPort data wf site line) upper.val := by
    refine ⟨(fixedLineBottomPort_pair data wf site line).1,
      (data.incidence.mem_topPortsAt _ _).mpr ⟨upperAtom, upperSide⟩, ?_⟩
    change data.incidence.lineOfEdge (data.incidence.portEdge (portInClass data wf site
      (fixedLineBottomPort_atom data wf site line) bond).val) = _
    rw [lowerEdge, upperEdge, segment.lineOfEdge_eq_firstEdge_of_mem lowerMember,
      segment.lineOfEdge_eq_firstEdge_of_mem upperMember]
  have unique := data.incidence.existsUnique_definition73TopPort_of_bottomPort hp
    (fixedLineBottomPort_pair data wf site line).1
  have same : upper.val = fixedLineTopPort data wf site line :=
    unique.unique upperPair (fixedLineBottomPort_pair data wf site line)
  apply fixedLineTopPort_notBond data wf site line
  rw [← same, upperEdge]
  exact upperBond.val.property

/-! ## The top boundary of a class whose highest atom is the site -/

local notation "OutT" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) true)

/-- If the site is the highest atom of a class, the highest selected atom is
strictly below it. -/
theorem anchor_positive_of_zero (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) :
    0 < (anchor (originalSelectedIndices hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp S edgeClass) S)
      (originalSelectedIndices_nonempty hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp S edgeClass) S
        (affectedClass_selected_nonempty hp S edgeClass))).val := by
  by_contra notPositive
  have member := anchor_mem (originalSelectedIndices hp ha (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) S)
    (originalSelectedIndices_nonempty hp ha (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) S
      (affectedClass_selected_nonempty hp S edgeClass))
  apply (selected_iff data wf site edgeClass _).mp member
  apply Fin.ext
  omega

/-- The top boundary local edge of such a class. -/
def topBoundaryLocalOf (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) : AffectedClassCutEdge hp ha S edgeClass :=
  Sum.inl (Sum.inr (Sum.inl ⟨(), anchor_positive_of_zero data wf site edgeClass zero⟩))

/-- The top boundary whole-cut edge of such a class. -/
def topBoundaryWholeOf (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) : (Whole).Edge :=
  generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, topBoundaryLocalOf data wf site edgeClass zero⟩)

theorem topBoundaryWholeOf_form (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) :
    (Whole).edgeForm (topBoundaryWholeOf data wf site edgeClass zero) = .nonemptyEnd .free := by
  change (generalCutRaw hp ha S).edgeForm (generalCutEdgeNaming hp ha S _) = _
  rw [generalCutRaw_edgeForm_named]
  rfl

/-- The original port carrying the top boundary: the top port of the highest
selected atom. -/
def topBoundaryPortOf (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) : data.incidence.Port :=
  (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val)
    (Incidence.topPort _ (anchor_positive_of_zero data wf site edgeClass zero))).val

theorem topBoundaryPortOf_edge (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) :
    (Whole).portEdge (topBoundaryPortOf data wf site edgeClass zero) =
      topBoundaryWholeOf data wf site edgeClass zero := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
  let selected := affectedClass_selected_nonempty hp S edgeClass
  let original := orderedOriginalBondPortEquiv hp segment
    (Incidence.topPort _ (anchor_positive_of_zero data wf site edgeClass zero))
  change (generalCutRaw hp ha S).portEdge original.val = _
  rw [generalCutRaw_portEdge_affected hp ha S ⟨edgeClass, original⟩]
  apply congrArg (generalCutEdgeNaming hp ha S)
  apply congrArg Sum.inr
  apply congrArg (fun edge => Sigma.mk edgeClass edge)
  change originalBondCutPortEdge hp ha segment hmax atomsNonempty S selected
    (orderedOriginalBondPortEquiv hp segment _) = _
  rw [originalBondCutPortEdge_apply_ordered]
  exact Incidence.portEdge_anchor_top _ _ _

theorem topBoundaryPortOf_side (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) :
    data.incidence.portSide (topBoundaryPortOf data wf site edgeClass zero) = .top :=
  orderedOriginalBondPortEquiv_side hp _ _

theorem topBoundaryWholeOf_isTopEnd (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) :
    (Whole).IsTopEnd (topBoundaryWholeOf data wf site edgeClass zero) := by
  rw [RawIncidence.isTopEnd_iff]
  refine ⟨?_, Or.inr ⟨topBoundaryPortOf data wf site edgeClass zero,
    ((Whole).mem_portsOfEdge _ _).mpr (topBoundaryPortOf_edge data wf site edgeClass zero),
    topBoundaryPortOf_side data wf site edgeClass zero⟩⟩
  rw [RawIncidence.mem_endEdges]
  exact Or.inl (topBoundaryWholeOf_form data wf site edgeClass zero)

/-- The top boundary is allocated to the free output: its only port is the top
port of the selected anchor. -/
theorem topBoundaryWholeOf_free (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) :
    GeneralCutEdgeFree data wf S (topBoundaryWholeOf data wf site edgeClass zero) := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
  let selected := affectedClass_selected_nonempty hp S edgeClass
  let A := originalSelectedIndices hp ha segment hmax atomsNonempty S
  let nonempty := originalSelectedIndices_nonempty hp ha segment hmax atomsNonempty S selected
  intro port incident
  obtain ⟨localPort, samePort, localIncident⟩ :=
    (generalCutRaw_affected_fiber hp ha S edgeClass _ port).mp incident
  have orderedIncident : Incidence.portEdge A nonempty
      ((orderedOriginalBondPortEquiv hp segment).symm localPort) =
        Sum.inl (Sum.inr (Sum.inl ⟨(), anchor_positive_of_zero data wf site edgeClass zero⟩)) :=
    localIncident
  have orderedPort := (Incidence.portEdge_eq_topBoundary_iff A nonempty _ _).mp orderedIncident
  have atom := orderedOriginalBondPortEquiv_symm_atom hp ha segment hmax atomsNonempty localPort
  rw [orderedPort, samePort] at atom
  rw [← atom]
  exact (mem_originalSelectedIndices hp ha segment hmax atomsNonempty S _).mp (anchor_mem A nonempty)

/-- The top boundary as a top end of the free output. -/
def newOutputTopOf (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) : (OutT).TopEnd :=
  (generalCutOutputRealization data wf S true).topEndEquiv
    ⟨⟨topBoundaryWholeOf data wf site edgeClass zero,
      topBoundaryWholeOf_isTopEnd data wf site edgeClass zero⟩,
      (generalCutOutput_component_mem_iff data wf S true _).mpr
        (decide_eq_true (topBoundaryWholeOf_free data wf site edgeClass zero))⟩

theorem newOutputTopOf_readback (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) :
    ((generalCutOutputRealization data wf S true).topEndEquiv.symm
      (newOutputTopOf data wf site edgeClass zero)).val.val =
      topBoundaryWholeOf data wf site edgeClass zero := by
  rw [newOutputTopOf, Equiv.symm_apply_apply]

theorem newOutputTopOf_whole (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) :
    (generalCutOutputEdgeEquiv data wf S true (newOutputTopOf data wf site edgeClass zero).val).val =
      topBoundaryWholeOf data wf site edgeClass zero := by
  change ((generalCutOutputRealization data wf S true).edgeEquiv.symm
    ((generalCutOutputRealization data wf S true).topEndEquiv _).val).val = _
  rw [(generalCutOutputRealization data wf S true).topEndEquiv_edge, Equiv.symm_apply_apply]

theorem newOutputTopOf_form (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) :
    (OutT).edgeForm (newOutputTopOf data wf site edgeClass zero).val = .nonemptyEnd .free := by
  change (OutT).edgeForm ((generalCutOutputRealization data wf S true).topEndEquiv _).val = _
  rw [(generalCutOutputRealization data wf S true).topEndEquiv_edge,
    (generalCutOutputRealization data wf S true).edgeForm_map]
  exact topBoundaryWholeOf_form data wf site edgeClass zero

theorem newOutputTopOf_class_eq {first second : AffectedOriginalClass hp S}
    (firstZero : (siteIndex data wf site first).val = 0)
    (secondZero : (siteIndex data wf site second).val = 0)
    (same : newOutputTopOf data wf site first firstZero = newOutputTopOf data wf site second secondZero) :
    first = second := by
  have whole := congrArg (fun top : (OutT).TopEnd =>
    ((generalCutOutputRealization data wf S true).topEndEquiv.symm top).val.val) same
  simp only [newOutputTopOf_readback] at whole
  have tagged := Sum.inr.inj ((generalCutEdgeNaming hp ha S).injective whole)
  exact congrArg Sigma.fst tagged

/-! ## The nonfixed tops of the free output -/

/-- An internal simple-pair free end is allocated to the fixed output: its
port is at the unselected site. -/
theorem internal_not_free (edgeClass : AffectedOriginalClass hp S)
    (internal : InternalUnselected (originalSelectedIndices hp ha
      (canonicalOriginalSegment hp edgeClass.val) (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) S)) :
    ¬ GeneralCutEdgeFree data wf S
      (generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inl (Sum.inr (Sum.inr internal))⟩)) := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
  let selected := affectedClass_selected_nonempty hp S edgeClass
  let original := orderedOriginalBondPortEquiv hp segment (Incidence.topPort internal.val internal.property.1)
  intro free
  apply internal.property.2.2
  apply (mem_originalSelectedIndices hp ha segment hmax atomsNonempty S _).mpr
  have atom := orderedOriginalBondPortEquiv_atom hp ha segment hmax atomsNonempty
    (Incidence.topPort internal.val internal.property.1)
  change data.incidence.portAtom original.val =
    (atomBondCountIndexEquiv hp ha segment hmax atomsNonempty internal.val).val at atom
  rw [← atom]
  apply free original.val
  change (generalCutRaw hp ha S).portEdge original.val = _
  rw [generalCutRaw_portEdge_affected hp ha S ⟨edgeClass, original⟩]
  apply congrArg (generalCutEdgeNaming hp ha S)
  apply congrArg Sum.inr
  apply congrArg (fun edge => Sigma.mk edgeClass edge)
  change originalBondCutPortEdge hp ha segment hmax atomsNonempty S selected
    (orderedOriginalBondPortEquiv hp segment _) = _
  rw [originalBondCutPortEdge_apply_ordered]
  exact Incidence.portEdge_unselected_internal_top _ _ _ internal.property.2.2
    internal.property.1 internal.property.2.1

/-- **The nonfixed tops of the free output** are the inherited original tops
allocated free and the top boundaries of the classes whose highest atom is the
site. -/
theorem freeNonfixedTop_classification (top : (OutT).TopEnd)
    (nonfixed : top.val ∉ (OutT).fixedEndEdges) :
    (∃ original : AllocatedOriginalTop data wf S true,
      inheritedOutputTop data wf S true original = top) ∨
    ∃ (edgeClass : AffectedOriginalClass hp S) (zero : (siteIndex data wf site edgeClass).val = 0),
      newOutputTopOf data wf site edgeClass zero = top := by
  let restriction := generalCutOutputRealization data wf S true
  let retained := restriction.topEndEquiv.symm top
  have allocated : decide (GeneralCutEdgeFree data wf S retained.val.val) = true :=
    (generalCutOutput_component_mem_iff data wf S true retained.val.val).mp retained.property
  have formEq : (OutT).edgeForm top.val = (Whole).edgeForm retained.val.val := by
    calc
      _ = (OutT).edgeForm (restriction.topEndEquiv retained).val := by
        rw [Equiv.apply_symm_apply]
      _ = _ := by
        rw [restriction.topEndEquiv_edge]
        exact restriction.edgeForm_map _
  have nonfixedWhole : retained.val.val ∉ (Whole).fixedEndEdges := by
    intro fixed
    apply nonfixed
    rw [RawIncidence.mem_fixedEndEdges, formEq]
    exact ((Whole).mem_fixedEndEdges retained.val.val).mp fixed
  have topWhole : (Whole).IsTopEnd retained.val.val := retained.val.property
  have back : restriction.topEndEquiv retained = top := Equiv.apply_symm_apply _ top
  obtain ⟨wholeLabel, wholeEq⟩ := (generalCutEdgeNaming hp ha S).surjective retained.val.val
  rcases wholeLabel with untouched | ⟨edgeClass, localEdge⟩
  · left
    have originalTop : data.incidence.IsTopEnd untouched.val := by
      rw [data.incidence.isTopEnd_iff, data.incidence.mem_endEdges]
      rw [← wholeEq] at topWhole
      change (generalCutRaw hp ha S).IsTopEnd (generalCutEdgeNaming hp ha S (Sum.inl untouched))
        at topWhole
      rw [RawIncidence.isTopEnd_iff, RawIncidence.mem_endEdges,
        generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at topWhole
      exact topWhole
    let original : data.incidence.TopEnd := ⟨untouched.val, originalTop⟩
    have embedding : (generalCutTopEndEmbedding hp ha S original).val = retained.val.val :=
      wholeEq
    refine ⟨⟨original, by rw [embedding]; exact allocated⟩, ?_⟩
    rw [← back]
    apply congrArg restriction.topEndEquiv
    apply Subtype.ext
    exact Subtype.ext embedding
  · rcases localEdge with (down | boundary | internal) | copy
    · exfalso
      rw [← wholeEq] at topWhole
      exact selectedDown_not_isTopEnd data wf site edgeClass down topWhole
    · right
      have zero : (siteIndex data wf site edgeClass).val = 0 := by
        by_contra nonzero
        have notBelow : siteIndex data wf site edgeClass ≠ ⟨0, Nat.succ_pos _⟩ := by
          intro same
          apply nonzero
          rw [same]
        have selectedZero := (selected_iff data wf site edgeClass _).mpr notBelow.symm
        have minimum := anchor_le _ (originalSelectedIndices_nonempty hp ha
          (canonicalOriginalSegment hp edgeClass.val)
          (canonicalOriginalSegment_isMaximal hp edgeClass.val)
          (affectedClass_atoms_nonempty hp S edgeClass) S
          (affectedClass_selected_nonempty hp S edgeClass)) selectedZero
        have positive := boundary.property
        change _ ≤ 0 at minimum
        omega
      refine ⟨edgeClass, zero, ?_⟩
      rw [← back]
      apply congrArg restriction.topEndEquiv
      apply Subtype.ext
      apply Subtype.ext
      change generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass,
        topBoundaryLocalOf data wf site edgeClass zero⟩) = retained.val.val
      rw [← wholeEq]
      rfl
    · exfalso
      apply internal_not_free data wf site edgeClass internal
      rw [wholeEq]
      exact of_decide_eq_true allocated
    · exfalso
      apply nonfixedWhole
      rw [← wholeEq, RawIncidence.mem_fixedEndEdges]
      exact copy_edgeForm data wf site edgeClass copy

/-! ## Lines whose bottom port at the site is a bond -/

/-- The edge-level serial pair at the site of a fixed-allocated complementary
line. -/
theorem fixedLine_serialAt (line : FixedOriginalComplementTop data wf S) :
    data.incidence.SerialAt site (data.incidence.portEdge (fixedLineBottomPort data wf site line))
      (data.incidence.portEdge (fixedLineTopPort data wf site line)) :=
  ⟨(data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨_, fixedLineBottomPort_atom data wf site line,
      fixedLineBottomPort_side data wf site line, rfl⟩,
    (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨_, fixedLineTopPort_atom data wf site line,
      fixedLineTopPort_side data wf site line, rfl⟩,
    (fixedLineBottomPort_pair data wf site line).2.2⟩

/-- The line of a fixed-allocated complementary line is the line of its top
port's edge. -/
theorem fixedLine_line (line : FixedOriginalComplementTop data wf S) :
    line.val.val = data.incidence.lineOfEdge
      (data.incidence.portEdge (fixedLineTopPort data wf site line)) := by
  rw [fixedLineTopPort_edge, RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf]

/-- Two fixed-allocated complementary lines whose bottom ports at the site
lie on one line are equal. -/
theorem fixedLine_eq_of_bottom_line {first second : FixedOriginalComplementTop data wf S}
    (same : data.incidence.lineOfEdge (data.incidence.portEdge (fixedLineBottomPort data wf site first)) =
      data.incidence.lineOfEdge (data.incidence.portEdge (fixedLineBottomPort data wf site second))) :
    first = second := by
  have edges := data.incidence.serialAt_edges_eq_of_same_atom_line hp rfl same.symm
    (fixedLine_serialAt data wf site first) (fixedLine_serialAt data wf site second)
  apply Subtype.ext
  apply Subtype.ext
  rw [fixedLine_line data wf site first, fixedLine_line data wf site second, edges.2]

/-- A fixed-allocated complementary line whose bottom port at the site is a
bond: its class has the site as highest atom. -/
abbrev BLine := {line : FixedOriginalComplementTop data wf S //
  data.incidence.edgeForm (data.incidence.portEdge (fixedLineBottomPort data wf site line)) = .bond}

/-- The class of the bottom bond of a `BLine`. -/
def bLineClass (line : BLine data wf site) : AffectedOriginalClass hp S :=
  portClass data wf site (fixedLineBottomPort_atom data wf site line.val) line.property

theorem bLineClass_zero (line : BLine data wf site) :
    (siteIndex data wf site (bLineClass data wf site line)).val = 0 :=
  fixedLine_siteIndex_zero data wf site line.val line.property

theorem bLineClass_injective : Function.Injective (bLineClass data wf site) := by
  intro first second same
  have edges := congrArg (fun edgeClass : AffectedOriginalClass hp S => edgeClass.val.val) same
  change data.incidence.maximalOvSegmentEdges _ = data.incidence.maximalOvSegmentEdges _ at edges
  have segment := (data.incidence.maximalOvSegmentEdges_eq_iff _ _).mp edges
  exact Subtype.ext (fixedLine_eq_of_bottom_line data wf site
    (data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment segment))

/-- The class of a bond of the segment at an O-site is the class of that
segment. -/
theorem portClass_of_member (edgeClass : AffectedOriginalClass hp S) {port : data.incidence.Port}
    (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (member : data.incidence.portEdge port ∈ (canonicalOriginalSegment hp edgeClass.val).edges) :
    portClass data wf site atSite bond = edgeClass := by
  apply Subtype.ext
  change data.incidence.maximalOvSegmentOf (data.incidence.portEdge port) = edgeClass.val
  have inClass : data.incidence.portEdge port ∈ edgeClass.val.val := by
    rw [← canonicalOriginalSegment_edges hp edgeClass.val]
    exact List.mem_toFinset.mpr member
  exact (data.incidence.existsUnique_maximalOvSegment (data.incidence.portEdge port)).unique
    (data.incidence.mem_maximalOvSegmentOf _) inClass

/-- **Every class whose highest atom is the site is the class of a `BLine`**
(O-site, no fixed top over a bottom bond). -/
theorem bLineClass_surjective (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (edgeClass : AffectedOriginalClass hp S) (zero : (siteIndex data wf site edgeClass).val = 0) :
    ∃ line : BLine data wf site, bLineClass data wf site line = edgeClass := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
  have positiveLength : 0 < (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length := by
    have anchorPositive := anchor_positive_of_zero data wf site edgeClass zero
    have bound := (anchor (originalSelectedIndices hp ha segment hmax atomsNonempty S)
      (originalSelectedIndices_nonempty hp ha segment hmax atomsNonempty S
        (affectedClass_selected_nonempty hp S edgeClass))).isLt
    omega
  have indexZero : siteIndex data wf site edgeClass = ⟨0, Nat.succ_pos _⟩ := Fin.ext zero
  let lower := orderedOriginalBondPortEquiv hp segment
    (Incidence.bottomPort ⟨0, Nat.succ_pos _⟩ positiveLength)
  have lowerAtom : data.incidence.portAtom lower.val = site := by
    rw [orderedOriginalBondPortEquiv_atom hp ha segment hmax atomsNonempty]
    change (atomBondCountIndexEquiv hp ha segment hmax atomsNonempty ⟨0, Nat.succ_pos _⟩).val = site
    rw [← indexZero]
    exact siteIndex_atom data wf site edgeClass
  have lowerSide : data.incidence.portSide lower.val = .bottom :=
    orderedOriginalBondPortEquiv_side hp segment _
  obtain ⟨lowerBond, lowerEdge⟩ := lower.property
  have lowerIsBond : data.incidence.edgeForm (data.incidence.portEdge lower.val) = .bond := by
    rw [lowerEdge]
    exact lowerBond.val.property
  have lowerMember : data.incidence.portEdge lower.val ∈ segment.edges := by
    rw [lowerEdge]
    exact (mem_bondsInSegment segment lowerBond.val).mp lowerBond.property
  have lowerInBottom : lower.val ∈ data.incidence.bottomPortsAt site :=
    (data.incidence.mem_bottomPortsAt _ _).mpr ⟨lowerAtom, lowerSide⟩
  obtain ⟨upper, upperPair⟩ :=
    (data.incidence.existsUnique_definition73TopPort_of_bottomPort hp lowerInBottom).exists
  have upperAtom : data.incidence.portAtom upper = site :=
    ((data.incidence.mem_topPortsAt _ _).mp upperPair.2.1).1
  have upperSide : data.incidence.portSide upper = .top :=
    ((data.incidence.mem_topPortsAt _ _).mp upperPair.2.1).2
  have serial : data.incidence.SerialPortsAt upper lower.val := by
    refine ⟨upperAtom.trans lowerAtom.symm, ?_, upperPair.2.2.symm⟩
    rw [upperSide, lowerSide]
    exact fun same => by cases same
  have upperNotBond : data.incidence.edgeForm (data.incidence.portEdge upper) ≠ .bond := by
    intro upperBond
    have classes := portClass_eq_of_serial data wf site kind upperAtom upperBond lowerAtom lowerIsBond
      serial
    have lowerClass := portClass_of_member data wf site edgeClass lowerAtom lowerIsBond lowerMember
    have positive := siteIndex_pos_of_topBond data wf site upperAtom upperBond upperSide
    rw [classes, lowerClass, zero] at positive
    exact lt_irrefl 0 positive
  have upperNotFixed := pins upper lower.val upperAtom serial lowerSide lowerIsBond
  have upperTop : data.incidence.IsTopEnd (data.incidence.portEdge upper) := by
    rw [RawIncidence.isTopEnd_iff]
    refine ⟨?_, Or.inr ⟨upper, (data.incidence.mem_portsOfEdge _ _).mpr rfl, upperSide⟩⟩
    rw [RawIncidence.mem_endEdges]
    cases form : data.incidence.edgeForm (data.incidence.portEdge upper) with
    | bond => exact absurd form upperNotBond
    | nonemptyEnd status =>
        cases status with
        | free => exact Or.inl rfl
        | fixed => exact Or.inr (Or.inl rfl)
    | emptyEnd => exact Or.inr (Or.inr rfl)
  let topEnd : data.incidence.TopEnd := ⟨data.incidence.portEdge upper, upperTop⟩
  have topOfLine : wf.linePathWellFormed.lineEnds.topEndOf
      (data.incidence.lineOfEdge (data.incidence.portEdge upper)) = topEnd :=
    wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge topEnd
  let complement : ComplementTopLine hp := ⟨data.incidence.lineOfEdge (data.incidence.portEdge upper), by
    rw [topOfLine]
    intro fixed
    exact upperNotFixed ((data.incidence.mem_fixedEndEdges _).mp fixed)⟩
  have allocatedFixed : ¬ OriginalComplementTopFree data wf S complement := by
    intro free
    unfold OriginalComplementTopFree GeneralCutEdgeFree at free
    have incident := free upper (by
      rw [generalCutTopEndEmbedding_edge]
      apply (generalCutRetainedEnd_portEdge_iff hp ha S _ upper).mpr
      change data.incidence.portEdge upper = (wf.linePathWellFormed.lineEnds.topEndOf
        (data.incidence.lineOfEdge (data.incidence.portEdge upper))).val
      rw [topOfLine])
    exact (Finset.mem_erase.mp incident).1 upperAtom
  let fixedLine : FixedOriginalComplementTop data wf S := ⟨complement, allocatedFixed⟩
  have topPortSame : fixedLineTopPort data wf site fixedLine = upper := by
    apply wf.linePathWellFormed.eq_port_of_same_edge_on_side _
      (fixedLineTopPort_side data wf site fixedLine) upperSide
    rw [fixedLineTopPort_edge]
    change (wf.linePathWellFormed.lineEnds.topEndOf
      (data.incidence.lineOfEdge (data.incidence.portEdge upper))).val = _
    rw [topOfLine]
  have bottomPortSame : fixedLineBottomPort data wf site fixedLine = lower.val := by
    have unique := data.incidence.existsUnique_definition73BottomPort_of_topPort hp
      ((data.incidence.mem_topPortsAt _ _).mpr ⟨upperAtom, upperSide⟩)
    have pair := fixedLineBottomPort_pair data wf site fixedLine
    rw [topPortSame] at pair
    exact unique.unique pair upperPair
  have bond : data.incidence.edgeForm
      (data.incidence.portEdge (fixedLineBottomPort data wf site fixedLine)) = .bond := by
    rw [bottomPortSame]
    exact lowerIsBond
  refine ⟨⟨fixedLine, bond⟩, ?_⟩
  change portClass data wf site (fixedLineBottomPort_atom data wf site fixedLine) bond = edgeClass
  have member : data.incidence.portEdge (fixedLineBottomPort data wf site fixedLine) ∈ segment.edges := by
    rw [bottomPortSame]
    exact lowerMember
  exact portClass_of_member data wf site edgeClass _ bond member

/-! ## The complementary lines of the free output -/

local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)

/-- The new complementary top line of the free output: the top boundary of the
class of a `BLine`. -/
def bLineTopLine (line : BLine data wf site) : ComplementTopLine freePath :=
  ⟨(OutT).lineOfEdge (newOutputTopOf data wf site (bLineClass data wf site line)
      (bLineClass_zero data wf site line)).val, by
    rw [(freePath).lineEnds.topEndOf_lineOfEdge]
    intro fixed
    rw [RawIncidence.mem_fixedEndEdges, newOutputTopOf_form] at fixed
    cases fixed⟩

theorem bLineTopLine_top (line : BLine data wf site) :
    (freePath).lineEnds.topEndOf (bLineTopLine data wf site line).val =
      newOutputTopOf data wf site (bLineClass data wf site line) (bLineClass_zero data wf site line) :=
  (freePath).lineEnds.topEndOf_lineOfEdge _

/-- Inherited complementary lines of the free output, then the new top
boundary lines. -/
def freeLine : AllocatedOriginalComplementTop data wf S true ⊕ BLine data wf site →
    ComplementTopLine freePath
  | .inl line => inheritedOutputComplementLine data wf S true line
  | .inr line => bLineTopLine data wf site line

theorem freeLine_top (index : AllocatedOriginalComplementTop data wf S true ⊕ BLine data wf site) :
    (freePath).lineEnds.topEndOf (freeLine data wf site index).val =
      match index with
      | .inl line => inheritedOutputTop data wf S true
          ⟨wf.linePathWellFormed.lineEnds.topEndOf line.val.val, line.property⟩
      | .inr line => newOutputTopOf data wf site (bLineClass data wf site line)
          (bLineClass_zero data wf site line) := by
  rcases index with line | line
  · exact inheritedOutputComplementLine_top data wf S true line
  · exact bLineTopLine_top data wf site line

theorem freeLine_injective : Function.Injective (freeLine data wf site) := by
  intro first second same
  have tops := congrArg (fun line : ComplementTopLine freePath =>
    (freePath).lineEnds.topEndOf line.val) same
  simp only [freeLine_top] at tops
  rcases first with first | first <;> rcases second with second | second
  · exact congrArg Sum.inl ((inheritedOutputComplementLine data wf S true).injective
      (by simpa only [freeLine] using same))
  · exfalso
    have whole := congrArg (fun top : (OutT).TopEnd =>
      ((generalCutOutputRealization data wf S true).topEndEquiv.symm top).val.val) tops
    simp only [inheritedOutputTop_readback, newOutputTopOf_readback] at whole
    have tagged := (generalCutEdgeNaming hp ha S).injective whole
    cases tagged
  · exfalso
    have whole := congrArg (fun top : (OutT).TopEnd =>
      ((generalCutOutputRealization data wf S true).topEndEquiv.symm top).val.val) tops
    simp only [inheritedOutputTop_readback, newOutputTopOf_readback] at whole
    have tagged := (generalCutEdgeNaming hp ha S).injective whole
    cases tagged
  · exact congrArg Sum.inr (bLineClass_injective data wf site
      (newOutputTopOf_class_eq data wf site _ _ tops))

theorem freeLine_surjective (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed) :
    Function.Surjective (freeLine data wf site) := by
  intro line
  let top := (freePath).lineEnds.topEndOf line.val
  rcases freeNonfixedTop_classification data wf site top line.property with
    ⟨original, inherited⟩ | ⟨edgeClass, zero, isNew⟩
  · have nonfixed : original.val.val ∉ data.incidence.fixedEndEdges := by
      intro fixed
      apply line.property
      change top.val ∈ _
      rw [← inherited, RawIncidence.mem_fixedEndEdges, inheritedOutputTop_form]
      exact (data.incidence.mem_fixedEndEdges _).mp fixed
    let originalLine : ComplementTopLine hp := ⟨data.incidence.lineOfEdge original.val.val, by
      rw [wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original.val]
      exact nonfixed⟩
    have originalAllocated : decide
        (OriginalComplementTopFree data wf S originalLine) = true := by
      change decide (GeneralCutEdgeFree data wf S
        (generalCutTopEndEmbedding hp ha S
          (wf.linePathWellFormed.lineEnds.topEndOf
            (data.incidence.lineOfEdge original.val.val))).val) = true
      rw [wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original.val]
      exact original.property
    refine ⟨.inl ⟨originalLine, originalAllocated⟩, ?_⟩
    apply Subtype.ext
    have sameTop : (freePath).lineEnds.topEndOf
        (freeLine data wf site (.inl ⟨originalLine, originalAllocated⟩)).val = top := by
      rw [freeLine_top, ← inherited]
      apply congrArg (inheritedOutputTop data wf S true)
      apply Subtype.ext
      exact wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original.val
    have owners := congrArg (fun top : (OutT).TopEnd => (OutT).lineOfEdge top.val) sameTop
    simpa only [top, RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owners
  · obtain ⟨bLine, classEq⟩ := bLineClass_surjective data wf site kind pins edgeClass zero
    refine ⟨.inr bLine, ?_⟩
    apply Subtype.ext
    have sameTop : (freePath).lineEnds.topEndOf (freeLine data wf site (.inr bLine)).val = top := by
      change (freePath).lineEnds.topEndOf (bLineTopLine data wf site bLine).val = top
      rw [bLineTopLine_top, ← isNew]
      subst classEq
      rfl
    have owners := congrArg (fun top : (OutT).TopEnd => (OutT).lineOfEdge top.val) sameTop
    simpa only [top, RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owners

/-- **The free output's complementary lines** at an O-site: the inherited
original complementary lines allocated free, and one new top boundary line per
`BLine`. -/
def freeLineEquiv (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed) :
    AllocatedOriginalComplementTop data wf S true ⊕ BLine data wf site ≃ ComplementTopLine freePath :=
  Equiv.ofBijective (freeLine data wf site)
    ⟨freeLine_injective data wf site, freeLine_surjective data wf site kind pins⟩

theorem freeLineEquiv_apply (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (index : AllocatedOriginalComplementTop data wf S true ⊕ BLine data wf site) :
    freeLineEquiv data wf site kind pins index = freeLine data wf site index := rfl

end Tops

end

end Boltzmann.Molecule.Section14FixedTopOSite
