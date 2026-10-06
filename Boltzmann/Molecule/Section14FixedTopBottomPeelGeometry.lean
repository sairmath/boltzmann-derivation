module

public import Boltzmann.Molecule.Section14FixedTopCutStepLaw

/-!
# Geometry of a parentless single-atom fixed cut

Locked arXiv:2408.07818v3, Definition 8.3(2) and Definition 8.12 (printed
pp. 68--72). Cut every atom but one PARENTLESS site as free. The site has no
bond at a top port, so in every maximal ov-segment through it the site is the
HIGHEST atom `n_+` (index `0` of the ordered segment) and the only unselected
atom: the ordered cut gives it exactly one fixed copy per broken segment, at
its original BOTTOM port, and no simple pair; the free output receives the top
boundary of each broken segment at its highest selected atom `p_1`.

This is the dual of `MixedFixedRootCompositionTopFixedGeometry` (childless
site, copies at TOP ports). Proved here, from the actual ordered cut incidence:
* every bond port of the site is routed to a fixed copy
  (`parentless_site_affectedClassPortEdge`);
* every nonfixed edge of an affected class lies in the free output
  (`parentless_affectedNonfixed_free`);
* every new fixed copy sits at a BOTTOM port of the site
  (`parentless_copy_port_bottom`);
* if the site carries no original fixed end, every fixed end of the fixed
  output is a bottom end (`parentless_fixedOutput_fixedEndsAreBottom`);
* the recovered original state is constant on each affected original bond
  class when the free state is regular (`parentless_recovered_diagonal`).

No measure, contact or source identity is assumed or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopBottomPeel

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
open Definition812OrderedCut
open scoped ENNReal

noncomputable section

/-- An unselected BOTTOM port of the ordered segment model is routed to that
atom's fixed copy. -/
theorem ordered_bottom_fixed {q : ℕ} (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (port : Incidence.OrderedPort q) (bottom : port.val.2 = .bottom)
    (unselected : port.val.1 ∉ A) :
    Incidence.portEdge A nonempty port = Sum.inr ⟨port.val.1, unselected⟩ := by
  rcases port with ⟨⟨atom, side⟩, valid⟩
  change side = .bottom at bottom
  subst bottom
  exact Incidence.portEdge_unselected_bottom A nonempty atom unselected valid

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

/-- A bond port of an affected class at a parentless site is routed to a
fixed copy by the actual local cut incidence. -/
theorem parentless_site_affectedClassPortEdge (parentless : Parentless data site)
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
  have bottom : ordered.val.2 = .bottom :=
    (orderedOriginalBondPortEquiv_symm_side hp segment port).trans
      (parentless port.val atSite bond)
  have unselected : ordered.val.1 ∉ A := by
    intro member
    have selected := (mem_originalSelectedIndices hp ha segment hmax atomsNonempty S _).mp member
    have equal : (atomBondCountIndexEquiv hp ha segment hmax atomsNonempty ordered.val.1).val =
        site :=
      (orderedOriginalBondPortEquiv_symm_atom hp ha segment hmax atomsNonempty port).trans atSite
    rw [equal] at selected
    exact (Finset.mem_erase.mp selected).1 rfl
  refine ⟨⟨ordered.val.1, unselected⟩, ?_⟩
  exact ordered_bottom_fixed A _ ordered bottom unselected

/-- **Every nonfixed edge of an affected class lies in the free output**:
the only unselected atom is the parentless site, whose bond ports are all
routed to fixed copies. -/
theorem parentless_affectedNonfixed_free (parentless : Parentless data site)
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
  obtain ⟨copy, isCopy⟩ := parentless_site_affectedClassPortEdge data wf site parentless edgeClass
    localPort localAtSite
  apply nonfixed
  subst localIncident
  rw [isCopy]
  exact copy_edgeForm data wf site edgeClass copy

/-- A new fixed copy has its unique original port at a BOTTOM port of the
site. -/
theorem parentless_copy_port_bottom (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) (copy : AffectedFixedCopy hp ha S edgeClass) :
    ∃ port : data.incidence.Port,
      (Whole).portEdge port = generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inr copy⟩) ∧
      data.incidence.portAtom port = site ∧ data.incidence.portSide port = .bottom := by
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
  have bond : data.incidence.edgeForm (data.incidence.portEdge original.val) = .bond := by
    obtain ⟨bond, edgeEq⟩ := original.property
    rw [edgeEq]
    exact bond.val.property
  exact ⟨original.val, incident, atSite, parentless original.val atSite bond⟩

/-! ## Inherited tops and the fixed output's fixed ends -/

/-- Every nonfixed whole-cut top end allocated to the fixed output is an
inherited nonfixed original top end. -/
theorem parentless_nonfree_nonfixed_top_inherited (parentless : Parentless data site)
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
    apply parentless_affectedNonfixed_free data wf site parentless edgeClass localEdge
    intro fixed
    exact nonfixed (((Whole).mem_fixedEndEdges _).mpr fixed)

/-- An original fixed end allocated to the fixed output is incident to the
site. -/
theorem nonfree_original_fixed_at_site (original : Definition73FixedEdge data.incidence)
    (nonfree : ¬ GeneralCutEdgeFree data wf S
      (generalCutEdgeNaming hp ha S (Sum.inl (originalFixedUntouched hp S original)))) :
    ∃ port : data.incidence.Port, data.incidence.portEdge port = original.val ∧
      data.incidence.portAtom port = site := by
  unfold GeneralCutEdgeFree at nonfree
  push Not at nonfree
  obtain ⟨port, incident, outside⟩ := nonfree
  have atSite : data.incidence.portAtom port = site := by
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using outside
  have sameEdge := (generalCutRaw_untouched_fiber hp ha S
    (originalFixedUntouched hp S original) port).mp incident
  exact ⟨port, sameEdge, atSite⟩

/-- **The fixed output's fixed ends are bottom ends**: no original fixed end
is at the site, and every new copy sits at a bottom port of the site. -/
theorem parentless_fixedOutput_fixedEndsAreBottom (parentless : Parentless data site)
    (noFixed : NoFixedAt data site) :
    FixedEndsAreBottom (generalCutOutputData data wf S false) := by
  intro edge fixed
  let restriction := generalCutOutputRealization data wf S false
  let retained := restriction.edgeEquiv.symm edge
  have wholeFixed : retained.val ∈ (Whole).fixedEndEdges := by
    change (generalCutOutputEdgeEquiv data wf S false edge).val ∈ _
    exact (generalCutOutputEdgeEquiv_fixed_iff data wf S false edge).mp fixed
  have nonfree : ¬ GeneralCutEdgeFree data wf S retained.val := by
    have allocated := generalCutOutputEdgeEquiv_allocation data wf S false edge
    exact of_decide_eq_false allocated
  have wholeBottom : (Whole).IsBottomEnd retained.val := by
    obtain ⟨block, blockEq⟩ :=
      (generalCutFixedEdgeEquiv hp ha S).symm.surjective ⟨retained.val, wholeFixed⟩
    rcases block with original | ⟨edgeClass, copy⟩
    · exfalso
      have same := congrArg Subtype.val blockEq
      rw [generalCutFixedEdgeEquiv_symm_original_val] at same
      rw [← same] at nonfree
      obtain ⟨port, portEdge, atSite⟩ :=
        nonfree_original_fixed_at_site data wf site original nonfree
      apply noFixed port atSite
      rw [portEdge]
      exact (data.incidence.mem_fixedEndEdges original.val).mp original.property
    · have same := congrArg Subtype.val blockEq
      rw [generalCutFixedEdgeEquiv_symm_new_val] at same
      obtain ⟨port, incident, _, bottom⟩ :=
        parentless_copy_port_bottom data wf site parentless edgeClass copy
      apply ((Whole).isBottomEnd_iff _).mpr
      refine ⟨?_, Or.inr ⟨port, ((Whole).mem_portsOfEdge _ port).mpr (incident.trans same), bottom⟩⟩
      rw [RawIncidence.mem_endEdges]
      exact Or.inr (Or.inl ((RawIncidence.mem_fixedEndEdges _ _).mp wholeFixed))
  let bottomEnd : ComponentRestrictionBottomEnd (generalCutData data wf S)
      (generalCutOutputComponents data wf S false) :=
    ⟨⟨retained.val, wholeBottom⟩,
      ((generalCutData data wf S).mem_edgesInMoleculeComponents_iff
        (generalCutOutputComponents data wf S false) retained.val).mp retained.property⟩
  have same : (restriction.bottomEndEquiv bottomEnd).val = edge := by
    rw [restriction.bottomEndEquiv_edge]
    change restriction.edgeEquiv retained = edge
    exact restriction.edgeEquiv.apply_symm_apply edge
  rw [← same]
  exact (restriction.bottomEndEquiv bottomEnd).property

/-! ## Affected classes stay in the free child -/

private theorem ne_fixed_of_star {N : RawIncidence} {edge : N.Edge}
    (star : edge ∈ N.starEdges) : N.edgeForm edge ≠ .nonemptyEnd .fixed := by
  rcases (N.mem_starEdges edge).mp star with form | form | form <;> rw [form] <;>
    exact fun same => by cases same

/-- Every original bond of an affected class is integrated in the FREE
output (its whole-cut star copy is a free edge). -/
theorem parentless_originalStarSide_affected (parentless : Parentless data site)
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
    parentless_affectedNonfixed_free data wf site parentless edgeClass localEdge.val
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
theorem parentless_recovered_diagonal (parentless : Parentless data site) {d : ℕ}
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
            parentless_originalStarSide_affected data wf site parentless edgeClass bond⟩).val := by
    intro bond
    let star : Definition73StarEdge data.incidence :=
      ⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩
    let child := (outputStarOriginalSubtypeEquiv data wf S true).symm
      ⟨star, parentless_originalStarSide_affected data wf site parentless edgeClass bond⟩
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
    (parentless_originalStarSide_affected data wf site parentless edgeClass first)
    (parentless_originalStarSide_affected data wf site parentless edgeClass second)
  exact (generalCutOutputData_wellFormed data wf S true).linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    pA epsilon free regular classes.2.2

/-! ## The site is the top endpoint of every affected class -/

/-- Every unselected ordered index of an affected class is the top endpoint:
otherwise its top port would be a bond port of the parentless site. -/
theorem parentless_unselected_index_zero (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S)
    (index : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1))
    (unselected : index ∉ originalSelectedIndices hp ha (canonicalOriginalSegment hp edgeClass.val)
      (canonicalOriginalSegment_isMaximal hp edgeClass.val)
      (affectedClass_atoms_nonempty hp S edgeClass) S) :
    index.val = 0 := by
  by_contra nonzero
  have positive : 0 < index.val := Nat.pos_of_ne_zero nonzero
  let segment := canonicalOriginalSegment hp edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
  let upper := orderedOriginalBondPortEquiv hp segment (Incidence.topPort index positive)
  have upperSide : data.incidence.portSide upper.val = .top :=
    orderedOriginalBondPortEquiv_side hp segment _
  have atSite : data.incidence.portAtom upper.val = site := by
    have atom := orderedOriginalBondPortEquiv_atom hp ha segment hmax atomsNonempty
      (Incidence.topPort index positive)
    have notSelected := (mem_originalSelectedIndices hp ha segment hmax atomsNonempty S index).not.mp
      unselected
    rw [atom]
    change (atomBondCountIndexEquiv hp ha segment hmax atomsNonempty index).val = site
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using notSelected
  have bond : data.incidence.edgeForm (data.incidence.portEdge upper.val) = .bond := by
    obtain ⟨bond, edgeEq⟩ := upper.property
    rw [edgeEq]
    exact bond.val.property
  have side := parentless upper.val atSite bond
  rw [upperSide] at side
  cases side

/-- The top endpoint of every affected class is the unselected site. -/
theorem parentless_zero_unselected (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) :
    (⟨0, Nat.succ_pos _⟩ : Fin ((bondEdgesHighToLow (canonicalOriginalSegment hp edgeClass.val)).length + 1)) ∉
      originalSelectedIndices hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp S edgeClass) S := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
  obtain ⟨atom, member, notSelected⟩ := edgeClass.property.2
  let index := (atomBondCountIndexEquiv hp ha segment hmax atomsNonempty).symm ⟨atom, member⟩
  have unselected : index ∉ originalSelectedIndices hp ha segment hmax atomsNonempty S := by
    rw [mem_originalSelectedIndices]
    simpa only [index, Equiv.apply_symm_apply] using notSelected
  have zero := parentless_unselected_index_zero data wf site parentless edgeClass index unselected
  have same : index = ⟨0, Nat.succ_pos _⟩ := Fin.ext zero
  rw [← same]
  exact unselected

/-- The highest selected atom of every affected class lies strictly below
the site, so the free output receives the top boundary of the class. -/
theorem parentless_anchor_positive (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) :
    0 < (Definition812OrderedCut.anchor
      (originalSelectedIndices hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp S edgeClass) S)
      (originalSelectedIndices_nonempty hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp S edgeClass) S
        (affectedClass_selected_nonempty hp S edgeClass))).val := by
  by_contra notPositive
  apply parentless_zero_unselected data wf site parentless edgeClass
  have same : Definition812OrderedCut.anchor
      (originalSelectedIndices hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp S edgeClass) S)
      (originalSelectedIndices_nonempty hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp S edgeClass) S
        (affectedClass_selected_nonempty hp S edgeClass)) = ⟨0, Nat.succ_pos _⟩ := by
    apply Fin.ext
    change _ = 0
    omega
  rw [← same]
  exact Definition812OrderedCut.anchor_mem _ _

/-! ## The top boundary of each affected class -/

/-- The top boundary local edge of an affected class. -/
def topBoundaryLocal (parentless : Parentless data site) (edgeClass : AffectedOriginalClass hp S) :
    AffectedClassCutEdge hp ha S edgeClass :=
  Sum.inl (Sum.inr (Sum.inl ⟨(), parentless_anchor_positive data wf site parentless edgeClass⟩))

/-- The top boundary whole-cut edge of an affected class. -/
def topBoundaryWhole (parentless : Parentless data site) (edgeClass : AffectedOriginalClass hp S) :
    (Whole).Edge :=
  generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, topBoundaryLocal data wf site parentless edgeClass⟩)

theorem topBoundaryWhole_form (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) :
    (Whole).edgeForm (topBoundaryWhole data wf site parentless edgeClass) = .nonemptyEnd .free := by
  change (generalCutRaw hp ha S).edgeForm (generalCutEdgeNaming hp ha S _) = _
  rw [generalCutRaw_edgeForm_named]
  rfl

theorem topBoundaryWhole_free (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) :
    GeneralCutEdgeFree data wf S (topBoundaryWhole data wf site parentless edgeClass) := by
  apply parentless_affectedNonfixed_free data wf site parentless edgeClass
  change (Whole).edgeForm (topBoundaryWhole data wf site parentless edgeClass) ≠ _
  rw [topBoundaryWhole_form]
  exact fun same => by cases same

/-- The original port carrying the top boundary: the top port of the
highest selected atom of the class. -/
def topBoundaryPort (parentless : Parentless data site) (edgeClass : AffectedOriginalClass hp S) :
    data.incidence.Port :=
  (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val)
    (Incidence.topPort _ (parentless_anchor_positive data wf site parentless edgeClass))).val

theorem topBoundaryPort_edge (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) :
    (Whole).portEdge (topBoundaryPort data wf site parentless edgeClass) =
      topBoundaryWhole data wf site parentless edgeClass := by
  let segment := canonicalOriginalSegment hp edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
  let selected := affectedClass_selected_nonempty hp S edgeClass
  let original := orderedOriginalBondPortEquiv hp segment
    (Incidence.topPort _ (parentless_anchor_positive data wf site parentless edgeClass))
  change (generalCutRaw hp ha S).portEdge original.val = _
  rw [generalCutRaw_portEdge_affected hp ha S ⟨edgeClass, original⟩]
  apply congrArg (generalCutEdgeNaming hp ha S)
  apply congrArg Sum.inr
  apply congrArg (fun edge => Sigma.mk edgeClass edge)
  change originalBondCutPortEdge hp ha segment hmax atomsNonempty S selected
    (orderedOriginalBondPortEquiv hp segment _) = _
  rw [originalBondCutPortEdge_apply_ordered]
  exact Incidence.portEdge_anchor_top _ _ _

theorem topBoundaryPort_side (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) :
    data.incidence.portSide (topBoundaryPort data wf site parentless edgeClass) = .top :=
  orderedOriginalBondPortEquiv_side hp _ _

theorem topBoundaryWhole_isTopEnd (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) :
    (Whole).IsTopEnd (topBoundaryWhole data wf site parentless edgeClass) := by
  rw [RawIncidence.isTopEnd_iff]
  refine ⟨?_, Or.inr ⟨topBoundaryPort data wf site parentless edgeClass,
    ((Whole).mem_portsOfEdge _ _).mpr (topBoundaryPort_edge data wf site parentless edgeClass),
    topBoundaryPort_side data wf site parentless edgeClass⟩⟩
  rw [RawIncidence.mem_endEdges]
  exact Or.inl (topBoundaryWhole_form data wf site parentless edgeClass)

/-- The top boundary as a top end of the free output. -/
def newOutputTop (parentless : Parentless data site) (edgeClass : AffectedOriginalClass hp S) :
    (OutT).TopEnd :=
  (generalCutOutputRealization data wf S true).topEndEquiv
    ⟨⟨topBoundaryWhole data wf site parentless edgeClass,
      topBoundaryWhole_isTopEnd data wf site parentless edgeClass⟩,
      (generalCutOutput_component_mem_iff data wf S true _).mpr
        (decide_eq_true (topBoundaryWhole_free data wf site parentless edgeClass))⟩

theorem newOutputTop_readback (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) :
    ((generalCutOutputRealization data wf S true).topEndEquiv.symm
      (newOutputTop data wf site parentless edgeClass)).val.val =
      topBoundaryWhole data wf site parentless edgeClass := by
  rw [newOutputTop, Equiv.symm_apply_apply]

theorem newOutputTop_whole (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) :
    (generalCutOutputEdgeEquiv data wf S true (newOutputTop data wf site parentless edgeClass).val).val =
      topBoundaryWhole data wf site parentless edgeClass := by
  change ((generalCutOutputRealization data wf S true).edgeEquiv.symm
    ((generalCutOutputRealization data wf S true).topEndEquiv _).val).val = _
  rw [(generalCutOutputRealization data wf S true).topEndEquiv_edge, Equiv.symm_apply_apply]

theorem newOutputTop_form (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) :
    (OutT).edgeForm (newOutputTop data wf site parentless edgeClass).val = .nonemptyEnd .free := by
  change (OutT).edgeForm ((generalCutOutputRealization data wf S true).topEndEquiv _).val = _
  rw [(generalCutOutputRealization data wf S true).topEndEquiv_edge,
    (generalCutOutputRealization data wf S true).edgeForm_map]
  exact topBoundaryWhole_form data wf site parentless edgeClass

theorem newOutputTop_injective (parentless : Parentless data site) :
    Function.Injective (newOutputTop data wf site parentless) := by
  intro first second same
  have whole := congrArg (fun top : (OutT).TopEnd =>
    ((generalCutOutputRealization data wf S true).topEndEquiv.symm top).val.val) same
  simp only [newOutputTop_readback] at whole
  have tagged := Sum.inr.inj ((generalCutEdgeNaming hp ha S).injective whole)
  exact congrArg Sigma.fst tagged

/-! ## The nonfixed tops of the free output -/

/-- A selected-down local edge is never a top end of the whole cut: it is
either a bond or the one-port bottom boundary of the lowest selected atom. -/
theorem selectedDown_not_isTopEnd (edgeClass : AffectedOriginalClass hp S)
    (down : Definition812OrderedCut.SelectedDown
      (originalSelectedIndices hp ha (canonicalOriginalSegment hp edgeClass.val)
        (canonicalOriginalSegment_isMaximal hp edgeClass.val)
        (affectedClass_atoms_nonempty hp S edgeClass) S)) :
    ¬ (Whole).IsTopEnd (generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inl (Sum.inl down)⟩)) := by
  classical
  let segment := canonicalOriginalSegment hp edgeClass.val
  let hmax := canonicalOriginalSegment_isMaximal hp edgeClass.val
  let atomsNonempty := affectedClass_atoms_nonempty hp S edgeClass
  let A := originalSelectedIndices hp ha segment hmax atomsNonempty S
  let nonempty := originalSelectedIndices_nonempty hp ha segment hmax atomsNonempty S
    (affectedClass_selected_nonempty hp S edgeClass)
  intro top
  have form : (Whole).edgeForm (generalCutEdgeNaming hp ha S
      (Sum.inr ⟨edgeClass, Sum.inl (Sum.inl down)⟩)) = Definition812OrderedCut.Arity.selectedDownForm A down := by
    change (generalCutRaw hp ha S).edgeForm (generalCutEdgeNaming hp ha S _) = _
    rw [generalCutRaw_edgeForm_named]
    rfl
  rcases ((Whole).isTopEnd_iff _).mp top with ⟨endEdge, empty | ⟨port, member, side⟩⟩
  · rw [form] at empty
    unfold Definition812OrderedCut.Arity.selectedDownForm at empty
    split_ifs at empty
  · by_cases later : (Definition812OrderedCut.Arity.selectedBelow A down.val).Nonempty
    · have bond := (Definition812OrderedCut.Arity.selectedDownForm_bond_iff A down).mpr later
      rw [RawIncidence.mem_endEdges, form, bond] at endEdge
      rcases endEdge with impossible | impossible | impossible <;> cases impossible
    · have incident := ((Whole).mem_portsOfEdge _ port).mp member
      obtain ⟨localPort, samePort, localIncident⟩ :=
        (generalCutRaw_affected_fiber hp ha S edgeClass _ port).mp incident
      have orderedIncident : Incidence.portEdge A nonempty
          ((orderedOriginalBondPortEquiv hp segment).symm localPort) = Sum.inl (Sum.inl down) :=
        localIncident
      have orderedPort := (Definition812OrderedCut.Arity.portEdge_eq_selectedDown_iff_of_no_later
        A nonempty down later _).mp orderedIncident
      have orderedSide := orderedOriginalBondPortEquiv_symm_side hp segment localPort
      rw [orderedPort, samePort] at orderedSide
      change Side.bottom = data.incidence.portSide port at orderedSide
      change data.incidence.portSide port = .top at side
      rw [side] at orderedSide
      cases orderedSide

/-- **The nonfixed tops of the free output** are the inherited original
tops allocated free, and the top boundary of each affected class. -/
theorem parentless_freeNonfixedTop_classification (parentless : Parentless data site)
    (top : (OutT).TopEnd) (nonfixed : top.val ∉ (OutT).fixedEndEdges) :
    (∃ original : AllocatedOriginalTop data wf S true,
      inheritedOutputTop data wf S true original = top) ∨
    ∃ edgeClass : AffectedOriginalClass hp S, newOutputTop data wf site parentless edgeClass = top := by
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
  · right
    rcases localEdge with (down | boundary | internal) | copy
    · exfalso
      rw [← wholeEq] at topWhole
      exact selectedDown_not_isTopEnd data wf site edgeClass down topWhole
    · refine ⟨edgeClass, ?_⟩
      rw [← back]
      apply congrArg restriction.topEndEquiv
      apply Subtype.ext
      apply Subtype.ext
      change generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, topBoundaryLocal data wf site parentless
        edgeClass⟩) = retained.val.val
      rw [← wholeEq]
      rfl
    · exfalso
      have zero := parentless_unselected_index_zero data wf site parentless edgeClass internal.val
        internal.property.2.2
      have positive := internal.property.1
      omega
    · exfalso
      apply nonfixedWhole
      rw [← wholeEq, RawIncidence.mem_fixedEndEdges]
      exact copy_edgeForm data wf site edgeClass copy

/-! ## The nonfixed tops of the fixed output are inherited -/

/-- Every nonfixed top end of the fixed output is an inherited nonfixed
original top end allocated fixed (it sits at the site). -/
theorem parentless_fixedOutputNonfixedTop_inherited (parentless : Parentless data site)
    (top : (OutF).TopEnd) (nonfixed : top.val ∉ (OutF).fixedEndEdges) :
    ∃ original : data.incidence.TopEnd,
      original.val ∉ data.incidence.fixedEndEdges ∧
      ((generalCutOutputRealization data wf S false).topEndEquiv.symm top).val =
        generalCutTopEndEmbedding hp ha S original ∧
      decide (GeneralCutEdgeFree data wf S (generalCutTopEndEmbedding hp ha S original).val) =
        false := by
  let restriction := generalCutOutputRealization data wf S false
  let retained := restriction.topEndEquiv.symm top
  have allocated : decide (GeneralCutEdgeFree data wf S retained.val.val) = false :=
    (generalCutOutput_component_mem_iff data wf S false retained.val.val).mp retained.property
  have formEq : (OutF).edgeForm top.val = (Whole).edgeForm retained.val.val := by
    calc
      _ = (OutF).edgeForm (restriction.topEndEquiv retained).val := by
        rw [Equiv.apply_symm_apply]
      _ = _ := by
        rw [restriction.topEndEquiv_edge]
        exact restriction.edgeForm_map _
  have nonfixedWhole : retained.val.val ∉ (Whole).fixedEndEdges := by
    intro fixed
    apply nonfixed
    rw [RawIncidence.mem_fixedEndEdges, formEq]
    exact ((Whole).mem_fixedEndEdges retained.val.val).mp fixed
  obtain ⟨original, originalNonfixed, sameEdge⟩ :=
    parentless_nonfree_nonfixed_top_inherited data wf site parentless retained.val.val
      retained.val.property (of_decide_eq_false allocated) nonfixedWhole
  refine ⟨original, originalNonfixed, Subtype.ext sameEdge.symm, ?_⟩
  rw [sameEdge]
  exact allocated

local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)

/-- Every complementary top line of the fixed output is the line of an
inherited original complementary top allocated fixed. -/
theorem parentlessFixedComplementLine_surjective (parentless : Parentless data site) :
    Function.Surjective (inheritedOutputComplementLine data wf S false) := by
  intro line
  let top := (fixedPath).lineEnds.topEndOf line.val
  obtain ⟨original, nonfixed, same, allocated⟩ :=
    parentless_fixedOutputNonfixedTop_inherited data wf site parentless top line.property
  let originalLine : ComplementTopLine hp := ⟨data.incidence.lineOfEdge original.val, by
    rw [wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original]
    exact nonfixed⟩
  have originalAllocated : decide
      (OriginalComplementTopFree data wf S originalLine) = false := by
    change decide (GeneralCutEdgeFree data wf S
      (generalCutTopEndEmbedding hp ha S
        (wf.linePathWellFormed.lineEnds.topEndOf
          (data.incidence.lineOfEdge original.val))).val) = false
    rw [wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original]
    exact allocated
  let source : AllocatedOriginalComplementTop data wf S false := ⟨originalLine, originalAllocated⟩
  refine ⟨source, ?_⟩
  apply Subtype.ext
  have sameTop : (fixedPath).lineEnds.topEndOf
      (inheritedOutputComplementLine data wf S false source).val = top := by
    rw [inheritedOutputComplementLine_top]
    apply (generalCutOutputRealization data wf S false).topEndEquiv.symm.injective
    apply Subtype.ext
    rw [inheritedOutputTop_readback]
    change generalCutTopEndEmbedding hp ha S
      (wf.linePathWellFormed.lineEnds.topEndOf (data.incidence.lineOfEdge original.val)) = _
    rw [wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original]
    exact same.symm
  have owners := congrArg (fun top :
      (generalCutOutputData data wf S false).incidence.TopEnd =>
        (generalCutOutputData data wf S false).incidence.lineOfEdge top.val) sameTop
  simpa only [top, RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owners

/-- The fixed output's complementary lines are exactly the inherited
original complementary lines allocated fixed. -/
def parentlessFixedComplementLineEquiv (parentless : Parentless data site) :
    AllocatedOriginalComplementTop data wf S false ≃ ComplementTopLine fixedPath :=
  Equiv.ofBijective (inheritedOutputComplementLine data wf S false)
    ⟨(inheritedOutputComplementLine data wf S false).injective,
      parentlessFixedComplementLine_surjective data wf site parentless⟩

theorem parentlessFixedComplementLineEquiv_apply (parentless : Parentless data site)
    (line : AllocatedOriginalComplementTop data wf S false) :
    parentlessFixedComplementLineEquiv data wf site parentless line =
      inheritedOutputComplementLine data wf S false line := rfl

/-! ## The complementary lines of the free output -/

/-- The new complementary top line of the free output carried by the top
boundary of an affected class. -/
def newTopLine (parentless : Parentless data site) (edgeClass : AffectedOriginalClass hp S) :
    ComplementTopLine freePath :=
  ⟨(OutT).lineOfEdge (newOutputTop data wf site parentless edgeClass).val, by
    rw [(freePath).lineEnds.topEndOf_lineOfEdge (newOutputTop data wf site parentless edgeClass)]
    intro fixed
    rw [RawIncidence.mem_fixedEndEdges, newOutputTop_form] at fixed
    cases fixed⟩

theorem newTopLine_top (parentless : Parentless data site) (edgeClass : AffectedOriginalClass hp S) :
    (freePath).lineEnds.topEndOf (newTopLine data wf site parentless edgeClass).val =
      newOutputTop data wf site parentless edgeClass :=
  (freePath).lineEnds.topEndOf_lineOfEdge _

/-- Inherited complementary lines of the free output, then the new top
boundary lines. -/
def parentlessFreeLine (parentless : Parentless data site) :
    AllocatedOriginalComplementTop data wf S true ⊕ AffectedOriginalClass hp S →
      ComplementTopLine freePath
  | .inl line => inheritedOutputComplementLine data wf S true line
  | .inr edgeClass => newTopLine data wf site parentless edgeClass

theorem parentlessFreeLine_top (parentless : Parentless data site)
    (index : AllocatedOriginalComplementTop data wf S true ⊕ AffectedOriginalClass hp S) :
    (freePath).lineEnds.topEndOf (parentlessFreeLine data wf site parentless index).val =
      match index with
      | .inl line => inheritedOutputTop data wf S true
          ⟨wf.linePathWellFormed.lineEnds.topEndOf line.val.val, line.property⟩
      | .inr edgeClass => newOutputTop data wf site parentless edgeClass := by
  rcases index with line | edgeClass
  · exact inheritedOutputComplementLine_top data wf S true line
  · exact newTopLine_top data wf site parentless edgeClass

theorem parentlessFreeLine_injective (parentless : Parentless data site) :
    Function.Injective (parentlessFreeLine data wf site parentless) := by
  intro first second same
  have tops := congrArg (fun line : ComplementTopLine freePath =>
    (freePath).lineEnds.topEndOf line.val) same
  simp only [parentlessFreeLine_top] at tops
  rcases first with first | first <;> rcases second with second | second
  · exact congrArg Sum.inl ((inheritedOutputComplementLine data wf S true).injective
      (by simpa only [parentlessFreeLine] using same))
  · exfalso
    have whole := congrArg (fun top : (OutT).TopEnd =>
      ((generalCutOutputRealization data wf S true).topEndEquiv.symm top).val.val) tops
    simp only [inheritedOutputTop_readback, newOutputTop_readback] at whole
    have tagged := (generalCutEdgeNaming hp ha S).injective whole
    cases tagged
  · exfalso
    have whole := congrArg (fun top : (OutT).TopEnd =>
      ((generalCutOutputRealization data wf S true).topEndEquiv.symm top).val.val) tops
    simp only [inheritedOutputTop_readback, newOutputTop_readback] at whole
    have tagged := (generalCutEdgeNaming hp ha S).injective whole
    cases tagged
  · exact congrArg Sum.inr (newOutputTop_injective data wf site parentless tops)

theorem parentlessFreeLine_surjective (parentless : Parentless data site) :
    Function.Surjective (parentlessFreeLine data wf site parentless) := by
  intro line
  let top := (freePath).lineEnds.topEndOf line.val
  rcases parentless_freeNonfixedTop_classification data wf site parentless top line.property with
    ⟨original, inherited⟩ | ⟨edgeClass, isNew⟩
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
        (parentlessFreeLine data wf site parentless (.inl ⟨originalLine, originalAllocated⟩)).val =
          top := by
      rw [parentlessFreeLine_top, ← inherited]
      apply congrArg (inheritedOutputTop data wf S true)
      apply Subtype.ext
      exact wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge original.val
    have owners := congrArg (fun top : (OutT).TopEnd => (OutT).lineOfEdge top.val) sameTop
    simpa only [top, RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owners
  · refine ⟨.inr edgeClass, ?_⟩
    apply Subtype.ext
    have sameTop : (freePath).lineEnds.topEndOf
        (parentlessFreeLine data wf site parentless (.inr edgeClass)).val = top := by
      change (freePath).lineEnds.topEndOf (newTopLine data wf site parentless edgeClass).val = top
      rw [newTopLine_top, isNew]
    have owners := congrArg (fun top : (OutT).TopEnd => (OutT).lineOfEdge top.val) sameTop
    simpa only [top, RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using owners

/-- **The free output's complementary lines**: the inherited original
complementary lines allocated free, and one new top boundary line per
affected class. -/
def parentlessFreeLineEquiv (parentless : Parentless data site) :
    AllocatedOriginalComplementTop data wf S true ⊕ AffectedOriginalClass hp S ≃
      ComplementTopLine freePath :=
  Equiv.ofBijective (parentlessFreeLine data wf site parentless)
    ⟨parentlessFreeLine_injective data wf site parentless,
      parentlessFreeLine_surjective data wf site parentless⟩

theorem parentlessFreeLineEquiv_apply (parentless : Parentless data site)
    (index : AllocatedOriginalComplementTop data wf S true ⊕ AffectedOriginalClass hp S) :
    parentlessFreeLineEquiv data wf site parentless index =
      parentlessFreeLine data wf site parentless index := rfl

/-! ## The fixed copies of the leaf -/

/-- The unique fixed copy of an affected class: the site itself, at the top
endpoint of the ordered segment. -/
def parentlessCopy (parentless : Parentless data site) (edgeClass : AffectedOriginalClass hp S) :
    AffectedFixedCopy hp ha S edgeClass :=
  ⟨⟨0, Nat.succ_pos _⟩, parentless_zero_unselected data wf site parentless edgeClass⟩

theorem parentlessCopy_unique (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) (copy : AffectedFixedCopy hp ha S edgeClass) :
    copy = parentlessCopy data wf site parentless edgeClass := by
  apply Subtype.ext
  apply Fin.ext
  exact parentless_unselected_index_zero data wf site parentless edgeClass copy.val copy.property

/-- The whole-cut copy edge of an affected class. -/
def copyWhole (parentless : Parentless data site) (edgeClass : AffectedOriginalClass hp S) :
    (Whole).Edge :=
  generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inr (parentlessCopy data wf site parentless
    edgeClass)⟩)

theorem copyWhole_not_free (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) :
    ¬ GeneralCutEdgeFree data wf S (copyWhole data wf site parentless edgeClass) :=
  generalCut_newFixed_not_free data wf S edgeClass _

/-- The copy as an edge of the fixed output (the leaf). -/
def copyEdge (parentless : Parentless data site) (edgeClass : AffectedOriginalClass hp S) :
    (OutF).Edge :=
  (generalCutOutputEdgeEquiv data wf S false).symm
    ⟨copyWhole data wf site parentless edgeClass,
      decide_eq_false (copyWhole_not_free data wf site parentless edgeClass)⟩

theorem copyEdge_whole (parentless : Parentless data site) (edgeClass : AffectedOriginalClass hp S) :
    (generalCutOutputEdgeEquiv data wf S false (copyEdge data wf site parentless edgeClass)).val =
      copyWhole data wf site parentless edgeClass := by
  rw [copyEdge, Equiv.apply_symm_apply]

theorem copyEdge_fixed (parentless : Parentless data site) (edgeClass : AffectedOriginalClass hp S) :
    copyEdge data wf site parentless edgeClass ∈ (OutF).fixedEndEdges := by
  apply (generalCutOutputEdgeEquiv_fixed_iff data wf S false _).mpr
  rw [copyEdge_whole, RawIncidence.mem_fixedEndEdges]
  exact copy_edgeForm data wf site edgeClass _

/-- The copy of the leaf names exactly the new fixed copy of its class. -/
theorem copyEdge_fixedEquiv (parentless : Parentless data site)
    (edgeClass : AffectedOriginalClass hp S) :
    generalCutFixedEdgeEquiv hp ha S (generalCutOutputFixedEdge data wf S false
      ⟨copyEdge data wf site parentless edgeClass, copyEdge_fixed data wf site parentless edgeClass⟩) =
      Sum.inr ⟨edgeClass, parentlessCopy data wf site parentless edgeClass⟩ := by
  have same : generalCutOutputFixedEdge data wf S false
      ⟨copyEdge data wf site parentless edgeClass, copyEdge_fixed data wf site parentless edgeClass⟩ =
      (generalCutFixedEdgeEquiv hp ha S).symm
        (Sum.inr ⟨edgeClass, parentlessCopy data wf site parentless edgeClass⟩) := by
    apply Subtype.ext
    rw [generalCutFixedEdgeEquiv_symm_new_val]
    exact copyEdge_whole data wf site parentless edgeClass
  rw [same, Equiv.apply_symm_apply]

theorem copyEdge_injective (parentless : Parentless data site) :
    Function.Injective (copyEdge data wf site parentless) := by
  intro first second same
  have whole := congrArg (fun edge => (generalCutOutputEdgeEquiv data wf S false edge).val) same
  simp only [copyEdge_whole] at whole
  have tagged := Sum.inr.inj ((generalCutEdgeNaming hp ha S).injective whole)
  exact congrArg Sigma.fst tagged

/-- Every fixed edge of the leaf is the copy of exactly one affected class,
when the site carries no original fixed end. -/
theorem fixedOutput_fixed_eq_copy (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (edge : (OutF).Edge) (fixed : edge ∈ (OutF).fixedEndEdges) :
    ∃ edgeClass : AffectedOriginalClass hp S, copyEdge data wf site parentless edgeClass = edge := by
  let restriction := generalCutOutputRealization data wf S false
  have wholeFixed : (generalCutOutputEdgeEquiv data wf S false edge).val ∈ (Whole).fixedEndEdges :=
    (generalCutOutputEdgeEquiv_fixed_iff data wf S false edge).mp fixed
  have nonfree : ¬ GeneralCutEdgeFree data wf S (generalCutOutputEdgeEquiv data wf S false edge).val :=
    of_decide_eq_false (generalCutOutputEdgeEquiv_allocation data wf S false edge)
  obtain ⟨block, blockEq⟩ := (generalCutFixedEdgeEquiv hp ha S).symm.surjective
    ⟨(generalCutOutputEdgeEquiv data wf S false edge).val, wholeFixed⟩
  rcases block with original | ⟨edgeClass, copy⟩
  · exfalso
    have same := congrArg Subtype.val blockEq
    rw [generalCutFixedEdgeEquiv_symm_original_val] at same
    rw [← same] at nonfree
    obtain ⟨port, portEdge, atSite⟩ := nonfree_original_fixed_at_site data wf site original nonfree
    apply noFixed port atSite
    rw [portEdge]
    exact (data.incidence.mem_fixedEndEdges original.val).mp original.property
  · refine ⟨edgeClass, ?_⟩
    have same := congrArg Subtype.val blockEq
    rw [generalCutFixedEdgeEquiv_symm_new_val,
      parentlessCopy_unique data wf site parentless edgeClass copy] at same
    apply (generalCutOutputEdgeEquiv data wf S false).injective
    apply Subtype.ext
    rw [copyEdge_whole]
    exact same

/-- The copy of each affected class as a fixed bottom edge of the leaf. -/
def copyFixedBottom (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (edgeClass : AffectedOriginalClass hp S) :
    RetainedFixedBottomDisintegration.FixedBottomEdge (OutF) :=
  ⟨⟨copyEdge data wf site parentless edgeClass,
    parentless_fixedOutput_fixedEndsAreBottom data wf site parentless noFixed _
      (copyEdge_fixed data wf site parentless edgeClass)⟩,
    copyEdge_fixed data wf site parentless edgeClass⟩

/-- **The fixed bottom edges of the leaf are exactly the copies**, one per
affected class. -/
def parentlessCopyEquiv (parentless : Parentless data site) (noFixed : NoFixedAt data site) :
    AffectedOriginalClass hp S ≃ RetainedFixedBottomDisintegration.FixedBottomEdge (OutF) :=
  Equiv.ofBijective (copyFixedBottom data wf site parentless noFixed)
    ⟨fun first second same => copyEdge_injective data wf site parentless
        (congrArg (fun edge : RetainedFixedBottomDisintegration.FixedBottomEdge (OutF) => edge.1.1) same),
      fun edge => by
        obtain ⟨edgeClass, isCopy⟩ :=
          fixedOutput_fixed_eq_copy data wf site parentless noFixed edge.1.1 edge.2
        exact ⟨edgeClass, Subtype.ext (Subtype.ext isCopy)⟩⟩

theorem parentlessCopyEquiv_apply (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (edgeClass : AffectedOriginalClass hp S) :
    (parentlessCopyEquiv data wf site parentless noFixed edgeClass).1.1 =
      copyEdge data wf site parentless edgeClass := rfl

/-- The leaf has no fixed top edge. -/
theorem parentless_leaf_noFixedTop (parentless : Parentless data site) (noFixed : NoFixedAt data site) :
    IsEmpty (FixedTopEdge (OutF)) := by
  refine ⟨fun edge => ?_⟩
  have fixedForm := ((OutF).mem_fixedEndEdges edge.1.1).mp edge.2
  have bottom := parentless_fixedOutput_fixedEndsAreBottom data wf site parentless noFixed
    edge.1.1 edge.2
  rcases ((OutF).isTopEnd_iff edge.1.1).mp edge.1.2 with ⟨_, empty | ⟨top, topMember, topSide⟩⟩
  · rw [fixedForm] at empty
    cases empty
  rcases ((OutF).isBottomEnd_iff edge.1.1).mp bottom with ⟨_, empty | ⟨low, lowMember, lowSide⟩⟩
  · rw [fixedForm] at empty
    cases empty
  have same : top = low := by
    have arity := (generalCutOutputData_wellFormed data wf S false).linePathWellFormed.nonemptyEndArity
      edge.1.1 .fixed fixedForm
    obtain ⟨only, singleton⟩ := Finset.card_eq_one.mp arity
    rw [singleton, Finset.mem_singleton] at topMember lowMember
    exact topMember.trans lowMember.symm
  rw [same, lowSide] at topSide
  cases topSide

end Site

end

end Boltzmann.Molecule.Section14FixedTopBottomPeel
