module

public import Boltzmann.Molecule.MixedFixedRootCompositionTopFixedStatement
public import Boltzmann.Molecule.MixedFixedRootCompositionTwoC
public import Boltzmann.Molecule.Definition814TerminalOutputTopVolume
public import Boltzmann.Molecule.Definition814TerminalFreeFixedEndsAreTop

/-!
# Geometry of a childless single-atom fixed cut

Locked arXiv:2408.07818v3, Definition 8.3(2) and Definition 8.12 (printed
pp. 68--72). Cut every atom but one childless site as free. The site has no
bond at a bottom port, so in every maximal ov-segment through it the site is
the LOWEST atom `n_-`: the ordered cut gives it exactly one fixed copy, at its
original top port, and no simple pair (no internal unselected atom).

Proved here, from the actual ordered cut incidence:
* every bond port of the site is routed to a fixed copy at a top port;
* every nonfixed edge of an affected segment lies in the free output, so
  the free child keeps each affected original class (`childless_recovered_diagonal`);
* the fixed output's fixed ends are top ends (copies and inherited ends);
* every nonfixed top end of either output is an inherited original top end,
  so the original complementary top lines split exactly into the two outputs'
  complementary top lines (`childlessComplementTopSplit`, scalar one).

No measure, contact or source identity is assumed or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootCompositionTopFixed

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOutputVolume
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
open MixedFixedRootComposition
open Definition812OrderedCut
open scoped ENNReal

noncomputable section

/-! ## The ordered segment model at its bottom endpoint -/

/-- An unselected TOP port at the bottom endpoint of the ordered segment
model is routed to that atom's fixed copy. -/
theorem ordered_top_endpoint_fixed {q : ℕ} (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (port : Incidence.OrderedPort q) (top : port.val.2 = .top)
    (endpoint : ¬ port.val.1.val < q) (unselected : port.val.1 ∉ A) :
    Incidence.portEdge A nonempty port = Sum.inr ⟨port.val.1, unselected⟩ := by
  rcases port with ⟨⟨atom, side⟩, valid⟩
  change side = .top at top
  subst top
  exact Incidence.portEdge_unselected_bottom_endpoint_top A nonempty atom unselected valid endpoint

section Site

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf (Finset.univ.erase site))
local notation "OutT" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) true)
local notation "OutF" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) false)

/-! ## Bond ports of the site -/

/-- An ordered segment port whose original port is at a childless site is
at the bottom endpoint of the segment. -/
theorem site_ordered_endpoint (childless : Childless data site)
    (edgeClass : AffectedOriginalClass hp S)
    (ordered : Incidence.OrderedPort
      (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length)
    (atSite : data.incidence.portAtom
      (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val) ordered).val =
        site) :
    ¬ ordered.val.1.val < (bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length := by
  intro bounded
  let segment := canonicalOriginalSegment hp edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
  let lower := orderedOriginalBondPortEquiv hp segment (Incidence.bottomPort ordered.val.1 bounded)
  have lowerSide : data.incidence.portSide lower.val = .bottom :=
    orderedOriginalBondPortEquiv_side hp segment _
  have lowerAtom : data.incidence.portAtom lower.val = site :=
    (orderedOriginalBondPortEquiv_atom hp ha segment hmax atomsNonempty
      (Incidence.bottomPort ordered.val.1 bounded)).trans
      ((orderedOriginalBondPortEquiv_atom hp ha segment hmax atomsNonempty ordered).symm.trans
        atSite)
  have lowerBond : data.incidence.edgeForm (data.incidence.portEdge lower.val) = .bond := by
    obtain ⟨bond, edgeEq⟩ := lower.property
    rw [edgeEq]
    exact bond.val.property
  have side := childless lower.val lowerAtom lowerBond
  rw [lowerSide] at side
  cases side

/-- A bond port of an affected class at a childless site is routed to a
fixed copy by the actual local cut incidence. -/
theorem site_affectedClassPortEdge (childless : Childless data site)
    (edgeClass : AffectedOriginalClass hp S)
    (port : OriginalBondPort (canonicalOriginalSegment hp edgeClass.val))
    (atSite : data.incidence.portAtom port.val = site) :
    ∃ copy : AffectedFixedCopy hp ha S edgeClass,
      affectedClassPortEdge hp ha S edgeClass port = Sum.inr copy := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
  let A := originalSelectedIndices hp ha segment hmax atomsNonempty S
  let ordered := (orderedOriginalBondPortEquiv hp segment).symm port
  have bond : data.incidence.edgeForm (data.incidence.portEdge port.val) = .bond := by
    obtain ⟨bond, edgeEq⟩ := port.property
    rw [edgeEq]
    exact bond.val.property
  have top : ordered.val.2 = .top :=
    (orderedOriginalBondPortEquiv_symm_side hp segment port).trans
      (childless port.val atSite bond)
  have unselected : ordered.val.1 ∉ A := by
    intro member
    have selected := (mem_originalSelectedIndices hp ha segment hmax atomsNonempty S _).mp member
    have equal : (atomBondCountIndexEquiv hp ha segment hmax atomsNonempty ordered.val.1).val =
        site :=
      (orderedOriginalBondPortEquiv_symm_atom hp ha segment hmax atomsNonempty port).trans atSite
    rw [equal] at selected
    exact (Finset.mem_erase.mp selected).1 rfl
  have atSite' : data.incidence.portAtom
      (orderedOriginalBondPortEquiv hp segment ordered).val = site := by
    change data.incidence.portAtom
      ((orderedOriginalBondPortEquiv hp segment)
        ((orderedOriginalBondPortEquiv hp segment).symm port)).val = site
    rw [Equiv.apply_symm_apply]
    exact atSite
  refine ⟨⟨ordered.val.1, unselected⟩, ?_⟩
  exact ordered_top_endpoint_fixed A _ ordered top
    (site_ordered_endpoint data wf site childless edgeClass ordered atSite') unselected

/-- The whole-cut edge form of a new fixed copy is fixed. -/
theorem copy_edgeForm (edgeClass : AffectedOriginalClass hp S)
    (copy : AffectedFixedCopy hp ha S edgeClass) :
    (Whole).edgeForm (generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inr copy⟩)) =
      .nonemptyEnd .fixed := by
  change (generalCutRaw hp ha S).edgeForm
    (generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inr copy⟩)) = _
  rw [generalCutRaw_edgeForm_named]
  rfl

/-- **Every nonfixed edge of an affected class lies in the free output**:
the only unselected atom is the childless site, whose bond ports are all
routed to fixed copies. -/
theorem childless_affectedNonfixed_free (childless : Childless data site)
    (edgeClass : AffectedOriginalClass hp S) (localEdge : AffectedClassCutEdge hp ha S edgeClass)
    (nonfixed : (Whole).edgeForm (generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, localEdge⟩)) ≠
      .nonemptyEnd .fixed) :
    GeneralCutEdgeFree data wf S (generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, localEdge⟩)) := by
  intro port incident
  by_contra outside
  have atSite : data.incidence.portAtom port = site := by
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using outside
  obtain ⟨localPort, samePort, localIncident⟩ :=
    (generalCutRaw_affected_fiber hp ha S edgeClass localEdge port).mp incident
  have localAtSite : data.incidence.portAtom localPort.val = site := by
    rw [samePort]
    exact atSite
  obtain ⟨copy, isCopy⟩ := site_affectedClassPortEdge data wf site childless edgeClass localPort
    localAtSite
  apply nonfixed
  subst localIncident
  rw [isCopy]
  exact copy_edgeForm data wf site edgeClass copy

/-- A new fixed copy has its unique original port at a TOP port of the site. -/
theorem copy_port_top (childless : Childless data site)
    (edgeClass : AffectedOriginalClass hp S) (copy : AffectedFixedCopy hp ha S edgeClass) :
    ∃ port : data.incidence.Port,
      (Whole).portEdge port = generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inr copy⟩) ∧
      data.incidence.portAtom port = site ∧ data.incidence.portSide port = .top := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
  let selected := affectedClass_selected_nonempty hp S edgeClass
  let A := originalSelectedIndices hp ha segment hmax atomsNonempty S
  let nonempty := originalSelectedIndices_nonempty hp ha segment hmax atomsNonempty S selected
  let ordered := Incidence.fixedCopyPort A nonempty copy
  let original := orderedOriginalBondPortEquiv hp segment ordered
  have incident : (Whole).portEdge original.val =
      generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inr copy⟩) := by
    change (generalCutRaw hp ha S).portEdge original.val = _
    rw [generalCutRaw_portEdge_affected hp ha S ⟨edgeClass, original⟩]
    apply congrArg (generalCutEdgeNaming hp ha S)
    apply congrArg Sum.inr
    apply congrArg (fun edge => Sigma.mk edgeClass edge)
    change originalBondCutPortEdge hp ha segment hmax atomsNonempty S selected
      (orderedOriginalBondPortEquiv hp segment ordered) = Sum.inr copy
    rw [originalBondCutPortEdge_apply_ordered]
    exact Incidence.portEdge_fixedCopyPort A nonempty copy
  have owner : ordered.val.1 = copy.val :=
    (EdgeFormData.fixedCopy_orientation A nonempty copy).2.2.1
  have atSite : data.incidence.portAtom original.val = site := by
    by_contra different
    apply copy.property
    apply (mem_originalSelectedIndices hp ha segment hmax atomsNonempty S copy.val).mpr
    have atom := orderedOriginalBondPortEquiv_atom hp ha segment hmax atomsNonempty ordered
    rw [owner] at atom
    rw [← atom]
    exact Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩
  have endpoint := site_ordered_endpoint data wf site childless edgeClass ordered atSite
  rw [owner] at endpoint
  have side := (EdgeFormData.fixedCopy_orientation A nonempty copy).2.2.2
  rw [ite_eq_right endpoint] at side
  exact ⟨original.val, incident, atSite,
    (orderedOriginalBondPortEquiv_side hp segment ordered).trans side⟩

/-! ## Inherited tops and the fixed output's fixed ends -/

/-- Every nonfixed whole-cut top end allocated to the fixed output is an
inherited nonfixed original top end. -/
theorem childless_nonfree_nonfixed_top_inherited (childless : Childless data site)
    (edge : (Whole).Edge) (top : (Whole).IsTopEnd edge)
    (nonfree : ¬ GeneralCutEdgeFree data wf S edge)
    (nonfixed : edge ∉ (Whole).fixedEndEdges) :
    ∃ original : data.incidence.TopEnd,
      original.val ∉ data.incidence.fixedEndEdges ∧
      (generalCutTopEndEmbedding hp ha S original).val = edge := by
  obtain ⟨untouched | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming hp ha S).surjective edge
  · have originalTop : data.incidence.IsTopEnd untouched.val := by
      rw [data.incidence.isTopEnd_iff, data.incidence.mem_endEdges]
      change (generalCutRaw hp ha S).IsTopEnd (generalCutEdgeNaming hp ha S (Sum.inl untouched))
        at top
      rw [RawIncidence.isTopEnd_iff, RawIncidence.mem_endEdges,
        generalCutRaw_untouched_edgeForm, generalCutRaw_untouched_ports] at top
      exact top
    have originalNonfixed : untouched.val ∉ data.incidence.fixedEndEdges := by
      intro fixed
      apply nonfixed
      rw [RawIncidence.mem_fixedEndEdges]
      change (generalCutRaw hp ha S).edgeForm
        (generalCutEdgeNaming hp ha S (Sum.inl untouched)) = _
      rw [generalCutRaw_untouched_edgeForm]
      exact (data.incidence.mem_fixedEndEdges untouched.val).mp fixed
    exact ⟨⟨untouched.val, originalTop⟩, originalNonfixed, rfl⟩
  · exfalso
    apply nonfree
    apply childless_affectedNonfixed_free data wf site childless edgeClass localEdge
    intro fixed
    exact nonfixed (((Whole).mem_fixedEndEdges _).mpr fixed)

/-- **The fixed output's fixed ends are top ends**: inherited original fixed
ends are top by hypothesis, and every new copy sits at a top port of the
childless site. -/
theorem fixedOutput_fixedEndsAreTop (childless : Childless data site)
    (fixedAreTop : FixedEndsAreTop data) :
    FixedEndsAreTop (generalCutOutputData data wf S false) := by
  intro edge fixed
  let restriction := generalCutOutputRealization data wf S false
  let retained := restriction.edgeEquiv.symm edge
  have wholeFixed : retained.val ∈ (Whole).fixedEndEdges := by
    change (generalCutOutputEdgeEquiv data wf S false edge).val ∈ _
    exact (generalCutOutputEdgeEquiv_fixed_iff data wf S false edge).mp fixed
  have wholeTop : (Whole).IsTopEnd retained.val := by
    obtain ⟨block, blockEq⟩ :=
      (generalCutFixedEdgeEquiv hp ha S).symm.surjective ⟨retained.val, wholeFixed⟩
    rcases block with original | ⟨edgeClass, copy⟩
    · have same := congrArg Subtype.val blockEq
      rw [generalCutFixedEdgeEquiv_symm_original_val] at same
      rw [← same]
      have originalTop : data.incidence.IsTopEnd original.val :=
        fixedAreTop original.val original.property
      change (Whole).IsTopEnd
        (generalCutTopEndEmbedding hp ha S ⟨original.val, originalTop⟩).val
      exact (generalCutTopEndEmbedding hp ha S ⟨original.val, originalTop⟩).property
    · have same := congrArg Subtype.val blockEq
      rw [generalCutFixedEdgeEquiv_symm_new_val] at same
      obtain ⟨port, incident, _, top⟩ := copy_port_top data wf site childless edgeClass copy
      apply ((Whole).isTopEnd_iff _).mpr
      refine ⟨?_, Or.inr ⟨port, ((Whole).mem_portsOfEdge _ port).mpr (incident.trans same), top⟩⟩
      rw [RawIncidence.mem_endEdges]
      exact Or.inr (Or.inl ((RawIncidence.mem_fixedEndEdges _ _).mp wholeFixed))
  let top : ComponentRestrictionTopEnd (generalCutData data wf S)
      (generalCutOutputComponents data wf S false) :=
    ⟨⟨retained.val, wholeTop⟩,
      ((generalCutData data wf S).mem_edgesInMoleculeComponents_iff
        (generalCutOutputComponents data wf S false) retained.val).mp retained.property⟩
  have same : (restriction.topEndEquiv top).val = edge := by
    rw [restriction.topEndEquiv_edge]
    change restriction.edgeEquiv retained = edge
    exact restriction.edgeEquiv.apply_symm_apply edge
  rw [← same]
  exact (restriction.topEndEquiv top).property

/-- The free output's fixed ends are top ends (all inherited). -/
theorem freeOutput_fixedEndsAreTop (fixedAreTop : FixedEndsAreTop data) :
    FixedEndsAreTop (generalCutOutputData data wf S true) :=
  fun edge fixed => generalCutFree_fixedEndsAreTop data wf S fixedAreTop edge fixed

/-- Every nonfixed top end of either output is an inherited nonfixed
original top end with the same allocation. -/
theorem outputNonfixedTop_inherited (childless : Childless data site) (side : Bool)
    (top : (generalCutOutputData data wf S side).incidence.TopEnd)
    (nonfixed : top.val ∉ (generalCutOutputData data wf S side).incidence.fixedEndEdges) :
    ∃ original : data.incidence.TopEnd,
      original.val ∉ data.incidence.fixedEndEdges ∧
      ((generalCutOutputRealization data wf S side).topEndEquiv.symm top).val =
        generalCutTopEndEmbedding hp ha S original ∧
      decide (GeneralCutEdgeFree data wf S (generalCutTopEndEmbedding hp ha S original).val) =
        side := by
  let restriction := generalCutOutputRealization data wf S side
  let retained := restriction.topEndEquiv.symm top
  have allocated : decide (GeneralCutEdgeFree data wf S retained.val.val) = side :=
    (generalCutOutput_component_mem_iff data wf S side retained.val.val).mp retained.property
  have formEq : (generalCutOutputData data wf S side).incidence.edgeForm top.val =
      (Whole).edgeForm retained.val.val := by
    calc
      _ = (generalCutOutputData data wf S side).incidence.edgeForm
          (restriction.topEndEquiv retained).val := by
        rw [Equiv.apply_symm_apply]
      _ = _ := by
        rw [restriction.topEndEquiv_edge]
        exact restriction.edgeForm_map _
  have nonfixedWhole : retained.val.val ∉ (Whole).fixedEndEdges := by
    intro fixed
    apply nonfixed
    rw [RawIncidence.mem_fixedEndEdges, formEq]
    exact ((Whole).mem_fixedEndEdges retained.val.val).mp fixed
  have inherited : ∃ original : data.incidence.TopEnd,
      original.val ∉ data.incidence.fixedEndEdges ∧
        (generalCutTopEndEmbedding hp ha S original).val = retained.val.val := by
    cases side with
    | true =>
        obtain ⟨original, read⟩ := free_top_inherited data wf site childless
          retained.val.val retained.val.property (of_decide_eq_true allocated)
        refine ⟨original, ?_, read⟩
        intro fixed
        apply nonfixedWhole
        rw [← read, RawIncidence.mem_fixedEndEdges]
        change (generalCutRaw hp ha S).edgeForm
          (generalCutEdgeNaming hp ha S (Sum.inl (generalCutEndUntouched hp S
            ⟨original.val, ((data.incidence.isTopEnd_iff _).mp original.property).1⟩))) = _
        rw [generalCutRaw_untouched_edgeForm]
        exact (data.incidence.mem_fixedEndEdges original.val).mp fixed
    | false =>
        exact childless_nonfree_nonfixed_top_inherited data wf site childless retained.val.val
          retained.val.property (of_decide_eq_false allocated) nonfixedWhole
  obtain ⟨original, originalNonfixed, sameEdge⟩ := inherited
  refine ⟨original, originalNonfixed, Subtype.ext sameEdge.symm, ?_⟩
  rw [sameEdge]
  exact allocated

/-! ## The complementary top lines of the two outputs -/

theorem childlessComplementLine_surjective (childless : Childless data site) (side : Bool) :
    Function.Surjective (inheritedOutputComplementLine data wf S side) := by
  intro line
  let outputPath := (generalCutOutputData_wellFormed data wf S side).linePathWellFormed
  let top := outputPath.lineEnds.topEndOf line.val
  obtain ⟨original, nonfixed, same, allocated⟩ :=
    outputNonfixedTop_inherited data wf site childless side top line.property
  let originalLine : ComplementTopLine hp := ⟨data.incidence.lineOfEdge original.val, by
    rw [wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original]
    exact nonfixed⟩
  have originalAllocated : decide
      (OriginalComplementTopFree data wf S originalLine) = side := by
    change decide (GeneralCutEdgeFree data wf S
      (generalCutTopEndEmbedding hp ha S
        (wf.linePathWellFormed.lineEnds.topEndOf
          (data.incidence.lineOfEdge original.val))).val) = side
    rw [wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original]
    exact allocated
  let source : AllocatedOriginalComplementTop data wf S side := ⟨originalLine, originalAllocated⟩
  refine ⟨source, ?_⟩
  apply Subtype.ext
  have sameTop : outputPath.lineEnds.topEndOf
      (inheritedOutputComplementLine data wf S side source).val = top := by
    rw [inheritedOutputComplementLine_top]
    apply (generalCutOutputRealization data wf S side).topEndEquiv.symm.injective
    apply Subtype.ext
    rw [inheritedOutputTop_readback]
    change generalCutTopEndEmbedding hp ha S
      (wf.linePathWellFormed.lineEnds.topEndOf (data.incidence.lineOfEdge original.val)) = _
    rw [wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original]
    exact same.symm
  have owners := congrArg (fun top :
      (generalCutOutputData data wf S side).incidence.TopEnd =>
        (generalCutOutputData data wf S side).incidence.lineOfEdge top.val) sameTop
  simpa only [top, RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owners

/-- The actual complementary-line equivalence of either output, forward map
fixed by the literal inherited original top. -/
def childlessComplementLineEquiv (childless : Childless data site) (side : Bool) :
    AllocatedOriginalComplementTop data wf S side ≃
      ComplementTopLine (generalCutOutputData_wellFormed data wf S side).linePathWellFormed :=
  Equiv.ofBijective (inheritedOutputComplementLine data wf S side)
    ⟨(inheritedOutputComplementLine data wf S side).injective,
      childlessComplementLine_surjective data wf site childless side⟩

theorem childlessComplementLineEquiv_apply (childless : Childless data site) (side : Bool)
    (line : AllocatedOriginalComplementTop data wf S side) :
    childlessComplementLineEquiv data wf site childless side line =
      inheritedOutputComplementLine data wf S side line := rfl

local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)

/-- **The original complementary top phases split exactly into the two
outputs' complementary top phases.** -/
def childlessComplementTopSplit (childless : Childless data site) (d : ℕ) :
    ComplementTopPhase d hp ≃ᵐ
      (ComplementTopPhase d freePath × ComplementTopPhase d fixedPath) :=
  (nativeComplementTopSplit data wf S d).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine freePath => PhasePoint d)
        ((freeAllocatedOriginalComplementEquiv data wf S).trans
          (childlessComplementLineEquiv data wf site childless true)))
      (MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine fixedPath => PhasePoint d)
        ((fixedAllocatedOriginalComplementEquiv data wf S).trans
          (childlessComplementLineEquiv data wf site childless false))))

variable {d : ℕ}

theorem childlessComplementTopSplit_free (childless : Childless data site)
    (phases : ComplementTopPhase d hp) (line : FreeOriginalComplementTop data wf S) :
    (childlessComplementTopSplit data wf site childless d phases).1
        (inheritedOutputComplementLine data wf S true ⟨line.val, decide_eq_true line.property⟩) =
      phases line.val := by
  change MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine freePath => PhasePoint d)
    ((freeAllocatedOriginalComplementEquiv data wf S).trans
      (childlessComplementLineEquiv data wf site childless true))
    (fun index : FreeOriginalComplementTop data wf S => phases index.val)
    (((freeAllocatedOriginalComplementEquiv data wf S).trans
      (childlessComplementLineEquiv data wf site childless true)) line) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply
    ((freeAllocatedOriginalComplementEquiv data wf S).trans
      (childlessComplementLineEquiv data wf site childless true)) _ line

theorem childlessComplementTopSplit_fixed (childless : Childless data site)
    (phases : ComplementTopPhase d hp) (line : FixedOriginalComplementTop data wf S) :
    (childlessComplementTopSplit data wf site childless d phases).2
        (inheritedOutputComplementLine data wf S false ⟨line.val, decide_eq_false line.property⟩) =
      phases line.val := by
  change MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine fixedPath => PhasePoint d)
    ((fixedAllocatedOriginalComplementEquiv data wf S).trans
      (childlessComplementLineEquiv data wf site childless false))
    (fun index : FixedOriginalComplementTop data wf S => phases index.val)
    (((fixedAllocatedOriginalComplementEquiv data wf S).trans
      (childlessComplementLineEquiv data wf site childless false)) line) = _
  exact MeasurableEquiv.piCongrLeft_apply_apply
    ((fixedAllocatedOriginalComplementEquiv data wf S).trans
      (childlessComplementLineEquiv data wf site childless false)) _ line

/-- Reconstruction at an original complementary line allocated free reads the
free output's complementary phase at its inherited line. -/
theorem childlessComplementTopSplit_symm_free (childless : Childless data site)
    (free : ComplementTopPhase d freePath) (fixed : ComplementTopPhase d fixedPath)
    (line : FreeOriginalComplementTop data wf S) :
    (childlessComplementTopSplit data wf site childless d).symm (free, fixed) line.val =
      free (inheritedOutputComplementLine data wf S true ⟨line.val, decide_eq_true line.property⟩) := by
  have readback := childlessComplementTopSplit_free data wf site childless
    ((childlessComplementTopSplit data wf site childless d).symm (free, fixed)) line
  rw [MeasurableEquiv.apply_symm_apply] at readback
  exact readback.symm

/-- Reconstruction at an original complementary line allocated fixed reads
the fixed output's complementary phase at its inherited line. -/
theorem childlessComplementTopSplit_symm_fixed (childless : Childless data site)
    (free : ComplementTopPhase d freePath) (fixed : ComplementTopPhase d fixedPath)
    (line : FixedOriginalComplementTop data wf S) :
    (childlessComplementTopSplit data wf site childless d).symm (free, fixed) line.val =
      fixed (inheritedOutputComplementLine data wf S false ⟨line.val, decide_eq_false line.property⟩) := by
  have readback := childlessComplementTopSplit_fixed data wf site childless
    ((childlessComplementTopSplit data wf site childless d).symm (free, fixed)) line
  rw [MeasurableEquiv.apply_symm_apply] at readback
  exact readback.symm

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

/-- Scalar-one native volume on the two outputs' complementary tops. -/
theorem measurePreserving_childlessComplementTopSplit (childless : Childless data site)
    (d : ℕ) :
    MeasurePreserving (childlessComplementTopSplit data wf site childless d)
      (volume : Measure (ComplementTopPhase d hp))
      ((volume : Measure (ComplementTopPhase d freePath)).prod
        (volume : Measure (ComplementTopPhase d fixedPath))) := by
  have free := volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine freePath => PhasePoint d)
    ((freeAllocatedOriginalComplementEquiv data wf S).trans
      (childlessComplementLineEquiv data wf site childless true))
  have fixed := volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine fixedPath => PhasePoint d)
    ((fixedAllocatedOriginalComplementEquiv data wf S).trans
      (childlessComplementLineEquiv data wf site childless false))
  exact (free.prod fixed).comp
    (measurePreserving_nativeComplementTopSplit data wf S d)

/-- The original complementary volume integral as the free-outer,
fixed-inner iterated integral over the two outputs' complementary tops. -/
theorem lintegral_original_eq_childlessComplementTopSplit (childless : Childless data site)
    {Q : ComplementTopPhase d hp → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ phases, Q phases ∂(volume : Measure (ComplementTopPhase d hp))) =
      ∫⁻ free, ∫⁻ fixed,
        Q ((childlessComplementTopSplit data wf site childless d).symm (free, fixed))
        ∂(volume : Measure (ComplementTopPhase d fixedPath))
        ∂(volume : Measure (ComplementTopPhase d freePath)) := by
  letI : SigmaFinite (volume : Measure (ComplementTopPhase d fixedPath)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have composed : Measurable (fun phases : ComplementTopPhase d freePath ×
      ComplementTopPhase d fixedPath =>
        Q ((childlessComplementTopSplit data wf site childless d).symm phases)) :=
    hQ.comp (childlessComplementTopSplit data wf site childless d).symm.measurable
  have transported := (measurePreserving_childlessComplementTopSplit data wf site childless
    d).lintegral_comp composed
  rw [← lintegral_prod _ composed.aemeasurable, ← transported]
  apply lintegral_congr
  intro phases
  simp only [MeasurableEquiv.symm_apply_apply]

/-! ## Affected classes stay in the free child -/

private theorem ne_fixed_of_star {N : RawIncidence} {edge : N.Edge}
    (star : edge ∈ N.starEdges) : N.edgeForm edge ≠ .nonemptyEnd .fixed := by
  rcases (N.mem_starEdges edge).mp star with form | form | form <;> rw [form] <;>
    exact fun same => by cases same

/-- Every original bond of an affected class is integrated in the FREE
output (its whole-cut star copy is a free edge). -/
theorem childless_originalStarSide_affected (childless : Childless data site)
    (edgeClass : AffectedOriginalClass hp S)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val)) :
    OriginalStarSide data wf S ⟨bond.val.val,
      (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ = true := by
  let localEdge := affectedBondNonfixedEquiv hp ha S edgeClass bond
  let whole : Definition73StarEdge (Whole) :=
    generalCutStarNamedEquiv hp ha S ⟨Sum.inr ⟨edgeClass, localEdge.val⟩, localEdge.property⟩
  have label : generalCutStarEdgeEquiv hp ha S whole =
      ⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ :=
    Subtype.ext (generalCutStarEdgeEquiv_affected_original hp ha S edgeClass bond)
  have free : GeneralCutEdgeFree data wf S whole.val :=
    childless_affectedNonfixed_free data wf site childless edgeClass localEdge.val
      (ne_fixed_of_star whole.property)
  have symmRead : (generalCutOutputOriginalStarSumEquiv data wf S).symm
      ⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ =
        (generalCutOutputStarSumEquiv data wf S).symm whole := by
    apply (generalCutOutputOriginalStarSumEquiv data wf S).injective
    rw [Equiv.apply_symm_apply]
    exact label.symm.trans (congrArg (generalCutStarEdgeEquiv hp ha S)
      ((generalCutOutputStarSumEquiv data wf S).apply_symm_apply whole).symm)
  unfold OriginalStarSide
  rw [symmRead]
  rcases split : (generalCutOutputStarSumEquiv data wf S).symm whole with child | child
  · rfl
  · exfalso
    have back : generalCutOutputStarSumEquiv data wf S (Sum.inr child) = whole := by
      rw [← split, Equiv.apply_symm_apply]
    have read := generalCutOutputStarSumEquiv_inr_val data wf S child
    rw [back] at read
    have property := (generalCutOutputEdgeEquiv data wf S false child.val).property
    rw [← read] at property
    exact absurd free (of_decide_eq_false property)

/-- **Recovered diagonal.** For a free regular state, the original state
recovered from it and ANY fixed state is constant on every affected original
bond class: the free child keeps each such class in one native class. -/
theorem childless_recovered_diagonal (childless : Childless data site)
    (pA : (OutT).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (fixed : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (regular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon) :
    OriginalAffectedBondDiagonal hp S d (recoverOriginalCutPair data wf S d (free, fixed)).1 := by
  intro edgeClass first second
  have read : ∀ bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val),
      (recoverOriginalCutPair data wf S d (free, fixed)).1 bond.val.val =
        free.1 ((outputStarOriginalSubtypeEquiv data wf S true).symm
          ⟨⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩,
            childless_originalStarSide_affected data wf site childless edgeClass bond⟩).val := by
    intro bond
    let star : Definition73StarEdge data.incidence :=
      ⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩
    let child := (outputStarOriginalSubtypeEquiv data wf S true).symm
      ⟨star, childless_originalStarSide_affected data wf site childless edgeClass bond⟩
    have childRead : (outputStarOriginalSubtypeEquiv data wf S true child).val = star := by
      simp only [child, Equiv.apply_symm_apply]
    have wholeRead : (generalCutStarEdgeEquiv hp ha S).symm star =
        generalCutOutputStarSumEquiv data wf S (Sum.inl child) := by
      rw [Equiv.symm_apply_eq]
      exact childRead.symm
    rw [recoverOriginalCutPair_eq_wholeOf]
    change recoverOriginalPhases hp ha S d (wholeOf data wf S (free, fixed)).1 star.val = _
    rw [recoverOriginalPhases_star, wholeRead, generalCutOutputStarSumEquiv_inl_val]
    change Sum.elim free.1 fixed.1 ((generalCutOutputEdgeSumEquiv data wf S).symm
      (generalCutOutputEdgeEquiv data wf S true child.val).val) = free.1 child.val
    rw [← generalCutOutputEdgeSumEquiv_inl, Equiv.symm_apply_apply]
    rfl
  rw [read first, read second]
  let segment := canonicalOriginalSegment hp edgeClass.val
  have firstMember : first.val.val ∈ segment.edges :=
    (RawIncidence.OvSegment.mem_bondsInSegment segment first.val).mp first.property
  have secondMember : second.val.val ∈ segment.edges :=
    (RawIncidence.OvSegment.mem_bondsInSegment segment second.val).mp second.property
  have same : data.incidence.SameMaximalOvSegment first.val.val second.val.val :=
    data.incidence.sameMaximalOvSegment_trans
      (data.incidence.sameMaximalOvSegment_symm
        (segment.sameMaximalOvSegment_firstEdge_of_mem firstMember))
      (segment.sameMaximalOvSegment_firstEdge_of_mem secondMember)
  have firstNonempty : data.incidence.edgeForm first.val.val ≠ .emptyEnd := by
    rw [first.val.property]
    exact fun equal => by cases equal
  have secondNonempty : data.incidence.edgeForm second.val.val ≠ .emptyEnd := by
    rw [second.val.property]
    exact fun equal => by cases equal
  have classes := ActualFreeChildClassPreservation.actual_free_child_same_class data wf S
    ⟨first.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl first.val.property)⟩
    ⟨second.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl second.val.property)⟩
    firstNonempty secondNonempty same
    (childless_originalStarSide_affected data wf site childless edgeClass first)
    (childless_originalStarSide_affected data wf site childless edgeClass second)
  exact (generalCutOutputData_wellFormed data wf S true).linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    pA epsilon free regular classes.2.2

end Site

end

end Boltzmann.Molecule.MixedFixedRootCompositionTopFixed
