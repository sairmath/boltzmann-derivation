module

public import Boltzmann.Molecule.Section14FixedTopOSiteSplit

/-!
# States through an O-site cut (node B4)

Locked arXiv:2408.07818v3, Definition 8.12 and Proposition 8.14 (printed
pp. 71--73), for a source whose fixed ends are all top ends, cut at an O-site
peel (`OSitePeel`): every atom but the O-atom `site` is free.

* Cut direction (`cut_freeTop`, `cut_leafBottom`): a regular source state with
  original top boundary `(fixed, oOriginalSplit⁻¹(u, b, w))` cuts into a free
  state with top boundary `(inheritedFixed fixed, oFreeSplit⁻¹(u, b))` and a
  leaf state whose bottom boundary is `leafBottom (copied boundary) w`.
* Reverse direction (`recovered_of_outputs`): a regular free state with that
  top boundary and a regular leaf state with that bottom boundary recover a
  regular source state with the original top boundary. The leaf's fixed
  values are the copied boundary (`leaf_fixedValues`), the recovered state is
  constant on every affected class (`recovered_diagonal`; the internal
  simple-pair bond of a class through the site is read from the leaf and
  identified by the leaf's own O-transparency).

No measure identity is asserted here.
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
open RawIncidence.OvSegment.GeneralCutOriginalFactors RawIncidence.OvSegment.GeneralCutAnchors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open GeneralCutRawStateRecovery ActualCutStarVectorSplit ActualNativeFreeSpine
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalOutputComplementTop
open TerminalOutputTopVolume TerminalFreeFixedEndsAreTop
open RegularJointBackwardAssembly BackwardRawTopReadback
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open Definition812OrderedCut
open scoped ENNReal

noncomputable section

section Transfer

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf (Finset.univ.erase site))
local notation "OutT" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) true)
local notation "OutF" =>
  MoleculeData.incidence (generalCutOutputData data wf (Finset.univ.erase site) false)
local notation "awf" => generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
local notation "lwf" => generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)

variable {d : ℕ}

/-! ## Generic reading of the two outputs -/

/-- On the cut of a source state whose fixed ends carry `fixed`, the copied
boundary of the free output is the leaf's own fixed values. -/
theorem copiedBoundaryAt_of_cut (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (fixedRead : ∀ edge : Definition73FixedEdge data.incidence, state.1 edge.val = fixed edge)
    (edge : Definition73FixedEdge (OutF)) :
    copiedBoundaryAt data wf S d fixed
        (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)) edge =
      (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1 edge.val := by
  have fixedEq : fixed = definition73RestrictFixedPhase d data.incidence state.1 := by
    funext edge
    exact (fixedRead edge).symm
  change generalCutFixedPhaseFromFree data wf S d fixed
    (definition73RestrictStarPhase d _
      (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1)
    (generalCutOutputFixedEdge data wf S false edge) = _
  rw [freeStarPhase_actualOutput, fixedEq, generalCutFixedPhaseFromFree_phaseReader,
    generalCutOutputState_phase]
  rfl

/-- A whole-cut port edge of the site reads the leaf state. -/
theorem wholeOf_leafEdge
    (pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF))
    (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site) :
    (wholeOf data wf S pair).1 ((Whole).portEdge port) = pair.2.1 (leafEdge data wf site port atSite) := by
  have whole := outputPort_whole data wf site false (leafPort data wf site port atSite)
  rw [leafPort_original] at whole
  rw [← whole, ← generalCutOutputState_phase, outputState_wholeOf_false]

/-- The free port of a port at a selected atom. -/
def freePort (port : data.incidence.Port) (selected : data.incidence.portAtom port ≠ site) :
    (OutT).Port :=
  (generalCutOutputPortEquiv data wf S true).symm
    ⟨port, decide_eq_true (Finset.mem_erase.mpr ⟨selected, Finset.mem_univ _⟩)⟩

theorem freePort_original (port : data.incidence.Port) (selected : data.incidence.portAtom port ≠ site) :
    (generalCutOutputPortEquiv data wf S true (freePort data wf site port selected)).val = port := by
  simp only [freePort, Equiv.apply_symm_apply]

/-- A whole-cut port edge of a selected atom reads the free state. -/
theorem wholeOf_freeEdge
    (pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF))
    (port : data.incidence.Port) (selected : data.incidence.portAtom port ≠ site) :
    (wholeOf data wf S pair).1 ((Whole).portEdge port) =
      pair.1.1 ((OutT).portEdge (freePort data wf site port selected)) := by
  have whole := outputPort_whole data wf site true (freePort data wf site port selected)
  rw [freePort_original] at whole
  rw [← whole, ← generalCutOutputState_phase, outputState_wholeOf_true]

/-- On a recovered state whose cut is the reassembled state and which is
constant on every affected class, a port of the site reads the leaf. -/
theorem recovered_leafPort
    (pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF))
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (read : generalCutOriginalState hp ha S state = wholeOf data wf S pair)
    (diagonal : OriginalAffectedBondDiagonal hp S d state.1)
    (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site) :
    state.1 (data.incidence.portEdge port) = pair.2.1 (leafEdge data wf site port atSite) := by
  rw [← generalCutPhaseReader_port hp ha S d state.1 diagonal port, ← wholeOf_leafEdge data wf site pair
    port atSite, ← read]
  rfl

/-- On such a recovered state, a port of a selected atom reads the free state. -/
theorem recovered_freePort
    (pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF))
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (read : generalCutOriginalState hp ha S state = wholeOf data wf S pair)
    (diagonal : OriginalAffectedBondDiagonal hp S d state.1)
    (port : data.incidence.Port) (selected : data.incidence.portAtom port ≠ site) :
    state.1 (data.incidence.portEdge port) =
      pair.1.1 ((OutT).portEdge (freePort data wf site port selected)) := by
  rw [← generalCutPhaseReader_port hp ha S d state.1 diagonal port, ← wholeOf_freeEdge data wf site pair
    port selected, ← read]
  rfl

/-- **Definition 8.12 agreement from the leaf's fixed values.** If every fixed
value of the leaf state is the copied boundary of the free state, the
reassembled whole-cut state has every new copy equal to its anchor. -/
theorem newFixedCopiesAgree_of_fixedValues
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (copied : ∀ edge : Definition73FixedEdge (OutF),
      leaf.1 edge.val = copiedBoundaryAt data wf S d fixed free edge) :
    NewFixedCopiesAgree hp ha S d (wholeOf data wf S (free, leaf)).1 := by
  intro edgeClass copy
  let fixedWhole := (generalCutFixedEdgeEquiv hp ha S).symm (Sum.inr ⟨edgeClass, copy⟩)
  have notFree : ¬ GeneralCutEdgeFree data wf S fixedWhole.val := by
    change ¬ GeneralCutEdgeFree data wf S
      (generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inr copy⟩))
    exact generalCut_newFixed_not_free data wf S edgeClass copy
  let child := (generalCutOutputEdgeEquiv data wf S false).symm
    ⟨fixedWhole.val, decide_eq_false notFree⟩
  have read : (generalCutOutputEdgeEquiv data wf S false child).val = fixedWhole.val := by
    simp only [child, Equiv.apply_symm_apply]
  have childFixed : child ∈ (OutF).fixedEndEdges := by
    apply (generalCutOutputEdgeEquiv_fixed_iff data wf S false child).mpr
    rw [read]
    exact fixedWhole.property
  have named : generalCutFixedEdgeEquiv hp ha S
      (generalCutOutputFixedEdge data wf S false ⟨child, childFixed⟩) =
        Sum.inr ⟨edgeClass, copy⟩ := by
    have same : generalCutOutputFixedEdge data wf S false ⟨child, childFixed⟩ = fixedWhole :=
      Subtype.ext read
    rw [same, Equiv.apply_symm_apply]
  have value := copied ⟨child, childFixed⟩
  change leaf.1 child = copiedBoundaryAt data wf S d fixed free ⟨child, childFixed⟩ at value
  rw [copiedBoundaryAt_new data wf S fixed free ⟨child, childFixed⟩ edgeClass copy named] at value
  rw [anchorWholeStar_eq_symm data wf S edgeClass]
  have leafRead : (wholeOf data wf S (free, leaf)).1 fixedWhole.val = leaf.1 child := by
    rw [← read, ← generalCutOutputState_phase, outputState_wholeOf_false]
  have freeRead : (wholeOf data wf S (free, leaf)).1
      (generalCutAnchorWholeStar data wf S edgeClass).val =
        free.1 (generalCutAnchorFreeStar data wf S edgeClass).val := by
    rw [← anchorFreeStar_whole_val data wf S edgeClass, ← generalCutOutputState_phase,
      outputState_wholeOf_true]
  change (wholeOf data wf S (free, leaf)).1 fixedWhole.val = _
  rw [leafRead, freeRead]
  exact value

/-- **Reverse correspondence with a supplied diagonal.** A regular free state
and a regular leaf state whose new copies agree with their anchors, and whose
recovered state is constant on every affected class, recover a regular
original state whose cut reading is exactly the reassembled whole-cut state. -/
theorem recovered_regular_of_agree_diagonal
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (OutT).Definition73AtomBranchPresentationFamily)
    (pB : (OutF).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (freeRegular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (leafRegular : ∀ atom, leaf ∈ (pB atom).definition73RegularContactStateSet epsilon)
    (agree : NewFixedCopiesAgree hp ha S d (wholeOf data wf S (free, leaf)).1)
    (diagonal : OriginalAffectedBondDiagonal hp S d (recoverOriginalCutPair data wf S d (free, leaf)).1) :
    (∀ atom, recoverOriginalCutPair data wf S d (free, leaf) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) ∧
      generalCutOriginalState hp ha S (recoverOriginalCutPair data wf S d (free, leaf)) =
        wholeOf data wf S (free, leaf) := by
  let whole := wholeOf data wf S (free, leaf)
  have freeRead : generalCutOutputState data wf S true whole = free :=
    outputState_wholeOf_true data wf S (free, leaf)
  have leafRead : generalCutOutputState data wf S false whole = leaf :=
    outputState_wholeOf_false data wf S (free, leaf)
  have wholeRegular : ∀ atom, whole ∈
      (generalCutOriginalBranchPresentationFamily hp ha S presentations
        atom).definition73RegularContactStateSet epsilon := by
    apply (wholeRegular_iff_outputs data wf S _ pA pB epsilon whole).mpr
    rw [freeRead, leafRead]
    exact ⟨freeRegular, leafRegular⟩
  have read : generalCutOriginalState hp ha S (recoverOriginalCutPair data wf S d (free, leaf)) =
      whole := by
    rw [recoverOriginalCutPair_eq_wholeOf]
    exact Prod.ext (generalCutPhaseReader_recover_of_agree hp ha S d whole.1 agree) rfl
  refine ⟨fun atom => ?_, read⟩
  have iff := originalState_regular_iff_of_diagonal data wf S presentations epsilon _ diagonal atom
  rw [read] at iff
  exact iff.mp (wholeRegular atom)

/-! ## Facts at the site -/

/-- A source state with fixed top tuple `fixed` carries `fixed` at every fixed
end (fixed-top source). -/
theorem fixedRead_of_top (fixedAreTop : FixedEndsAreTop data)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (fixedRead : fixedTopReader state = fun edge => fixed ⟨edge.1.1, edge.2⟩) :
    ∀ edge : Definition73FixedEdge data.incidence, state.1 edge.val = fixed edge := by
  intro edge
  exact congrFun fixedRead ⟨⟨edge.val, fixedAreTop edge.val edge.property⟩, edge.property⟩

/-- A bottom end under a fixed top end of the leaf is not a U-line bottom. -/
theorem not_uLine_of_topFixed (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
    (top : data.incidence.portSide port = .top)
    (topFixed : leafEdge data wf site port atSite ∈ (OutF).fixedEndEdges) :
    ¬ ∃ line : ULine data wf site, uBottomEdge data wf site line =
      ⟨leafEdge data wf site (serialBottomPort data wf site port atSite top)
        (serialBottomPort_atom data wf site port atSite top),
        leafEdge_isBottomEnd data wf site _ _ (serialBottomPort_side data wf site port atSite top)⟩ := by
  rintro ⟨line, same⟩
  have ports := leafEdge_injective data wf site _ _ (congrArg Subtype.val same)
  have tops : fixedLineTopPort data wf site line.val = port := by
    have unique := data.incidence.existsUnique_definition73TopPort_of_bottomPort wf.linePathWellFormed
      (serialBottomPort_pair data wf site port atSite top).1
    have pair := fixedLineBottomPort_pair data wf site line.val
    rw [ports] at pair
    exact unique.unique pair (serialBottomPort_pair data wf site port atSite top)
  apply uLine_top_notFixed data wf site line
  rw [leafEdge_congr data wf site tops _ atSite]
  exact ((OutF).mem_fixedEndEdges _).mp topFixed

/-- The original port of the new top of a class whose highest atom is the site
carries an original bond of the class. -/
theorem topBoundaryPort_bond (edgeClass : AffectedOriginalClass hp S)
    (zero : (siteIndex data wf site edgeClass).val = 0) :
    ∃ bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val),
      data.incidence.portEdge (topBoundaryPortOf data wf site edgeClass zero) = bond.val.val :=
  (orderedOriginalBondPortEquiv hp (canonicalOriginalSegment hp edgeClass.val)
    (Incidence.topPort _ (anchor_positive_of_zero data wf site edgeClass zero))).property

/-- On a source state constant on every affected class, the free output's new
top of the class of a `BLine` reads the original bottom bond of the line at
the site. -/
theorem cut_newTop (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal hp S d state.1) (line : BLine data wf site) :
    (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
        (newOutputTopOf data wf site (bLineClass data wf site line)
          (bLineClass_zero data wf site line)).val =
      state.1 (data.incidence.portEdge (fixedLineBottomPort data wf site line.val)) := by
  have reader := generalCutPhaseReader_port hp ha S d state.1 diagonal
    (topBoundaryPortOf data wf site (bLineClass data wf site line) (bLineClass_zero data wf site line))
  obtain ⟨first, firstEdge⟩ := topBoundaryPort_bond data wf site (bLineClass data wf site line)
    (bLineClass_zero data wf site line)
  obtain ⟨second, secondEdge⟩ := (portInClass data wf site
    (fixedLineBottomPort_atom data wf site line.val) line.property).property
  calc (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
        (newOutputTopOf data wf site (bLineClass data wf site line)
          (bLineClass_zero data wf site line)).val =
      generalCutPhaseReader hp ha S d state.1 ((Whole).portEdge
        (topBoundaryPortOf data wf site (bLineClass data wf site line)
          (bLineClass_zero data wf site line))) := by
        rw [generalCutOutputState_phase, newOutputTopOf_whole, topBoundaryPortOf_edge]
        rfl
    _ = state.1 (data.incidence.portEdge (topBoundaryPortOf data wf site (bLineClass data wf site line)
          (bLineClass_zero data wf site line))) := reader
    _ = state.1 first.val.val := by rw [firstEdge]
    _ = state.1 second.val.val := diagonal _ first second
    _ = _ := by
        change _ = state.1 (data.incidence.portEdge (portInClass data wf site
          (fixedLineBottomPort_atom data wf site line.val) line.property).val)
        rw [secondEdge]

/-- The fixed copy of a bottom bond of the site, named in the whole cut. -/
theorem leafEdge_bottomBond_named (port : data.incidence.Port)
    (atSite : data.incidence.portAtom port = site)
    (bond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (bottom : data.incidence.portSide port = .bottom)
    (fixedMem : leafEdge data wf site port atSite ∈ (OutF).fixedEndEdges) :
    generalCutFixedEdgeEquiv hp ha S
        (generalCutOutputFixedEdge data wf S false ⟨leafEdge data wf site port atSite, fixedMem⟩) =
      Sum.inr ⟨portClass data wf site atSite bond,
        siteCopy data wf site (portClass data wf site atSite bond)⟩ := by
  have whole : generalCutOutputFixedEdge data wf S false ⟨leafEdge data wf site port atSite, fixedMem⟩ =
      (generalCutFixedEdgeEquiv hp ha S).symm (Sum.inr ⟨portClass data wf site atSite bond,
        siteCopy data wf site (portClass data wf site atSite bond)⟩) := by
    apply Subtype.ext
    rw [generalCutFixedEdgeEquiv_symm_new_val]
    change (generalCutOutputEdgeEquiv data wf S false (leafEdge data wf site port atSite)).val = _
    have read := outputPort_whole data wf site false (leafPort data wf site port atSite)
    rw [leafPort_original] at read
    rw [read, site_bond_portEdge data wf site atSite bond, site_bottomBond_copy data wf site atSite bond bottom]
  rw [whole, Equiv.apply_symm_apply]

/-! ## The cut direction -/

/-- **Cut direction, free output.** A regular source state with top boundary
`(fixed, oOriginalSplit⁻¹(u, b, w))` cuts into a free state with top boundary
`(inheritedFixed fixed, oFreeSplit⁻¹(u, b))`. -/
theorem cut_freeTop (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (fixedAreTop : FixedEndsAreTop data)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (b : BLine data wf site → PhasePoint d)
    (w : ULine data wf site → PhasePoint d)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (top : originalTopReader hp state = (topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
      (oOriginalSplit data wf site d).symm (u, (b, w)))) :
    originalTopReader freePath
        (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)) =
      (topSplit freePath).symm ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
        (oFreeSplit data wf site kind pins d).symm (u, b)) := by
  obtain ⟨fixedRead, complement⟩ := (originalTopReader_eq_topSplit_symm_iff hp state _ _).mp top
  have diagonal := originalAffectedBondDiagonal_of_regularContact hp S d presentations epsilon state regular
  obtain ⟨freeTops, bTops, _⟩ := (oOriginalComplement_iff data wf site u b w
    (fun line => state.1 (wf.linePathWellFormed.lineEnds.topEndOf line.1).1)).mp complement
  apply (oFreeTop_iff data wf site kind pins fixed u b _).mpr
  refine ⟨freeFixedTop_of_cut data wf site fixedAreTop fixed state fixedRead, fun line => ?_,
    fun line => ?_⟩
  · rw [inheritedOutputComplementLine_top, outputState_inheritedTop data wf S true,
      cutState_topEmbedding data wf S]
    exact freeTops line
  · rw [cut_newTop data wf site state diagonal line,
      ← source_transparent data wf site kind presentations epsilon state regular
        (fixedLineTopPort_atom data wf site line.val) (fixedLine_serial data wf site line.val),
      fixedLineTopPort_edge]
    exact bTops line

/-- **Cut direction, leaf.** The leaf of such a state has bottom boundary
`leafBottom (copied boundary of the free state) w`. -/
theorem cut_leafBottom (kind : data.incidence.atomKind site = .O)
    (fixedAreTop : FixedEndsAreTop data)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (b : BLine data wf site → PhasePoint d)
    (w : ULine data wf site → PhasePoint d)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (top : originalTopReader hp state = (topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
      (oOriginalSplit data wf site d).symm (u, (b, w)))) :
    definition73BottomEndPhaseRestriction
        (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1 =
      leafBottom data wf site (copiedBoundaryAt data wf S d fixed
        (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state))) w := by
  obtain ⟨fixedTopRead, complement⟩ := (originalTopReader_eq_topSplit_symm_iff hp state _ _).mp top
  have fixedRead := fixedRead_of_top data fixedAreTop fixed state fixedTopRead
  have diagonal := originalAffectedBondDiagonal_of_regularContact hp S d presentations epsilon state regular
  obtain ⟨_, _, uTops⟩ := (oOriginalComplement_iff data wf site u b w
    (fun line => state.1 (wf.linePathWellFormed.lineEnds.topEndOf line.1).1)).mp complement
  have leafRead : ∀ (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site),
      (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1
        (leafEdge data wf site port atSite) = state.1 (data.incidence.portEdge port) := by
    intro port atSite
    have value := outputPort_phase_of_diagonal data wf site false state diagonal
      (leafPort data wf site port atSite)
    rw [leafPort_original] at value
    exact value
  funext edge
  change (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1 edge.val = _
  rcases leafBottom_cases data wf site kind fixedAreTop edge with
    fixedEdge | ⟨line, rfl⟩ | ⟨port, atSite, topSide, topFixed, same, bottomNotFixed⟩
  · rw [leafBottom_fixed data wf site fixedAreTop _ w edge fixedEdge,
      copiedBoundaryAt_of_cut data wf site fixed state fixedRead]
  · rw [leafBottom_uLine]
    change (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1
      (leafEdge data wf site (fixedLineBottomPort data wf site line.val)
        (fixedLineBottomPort_atom data wf site line.val)) = w line
    rw [leafRead, ← source_transparent data wf site kind presentations epsilon state regular
      (fixedLineTopPort_atom data wf site line.val) (fixedLine_serial data wf site line.val),
      fixedLineTopPort_edge]
    exact uTops line
  · have edgeEq : edge = ⟨leafEdge data wf site (serialBottomPort data wf site port atSite topSide)
        (serialBottomPort_atom data wf site port atSite topSide),
        leafEdge_isBottomEnd data wf site _ _ (serialBottomPort_side data wf site port atSite topSide)⟩ :=
      Subtype.ext same.symm
    subst edgeEq
    rw [leafBottom_of_not_uLine data wf site _ w _
        (not_uLine_of_topFixed data wf site port atSite topSide topFixed),
      pinnedBottom_leaf data wf site _ port atSite topSide topFixed bottomNotFixed,
      copiedBoundaryAt_of_cut data wf site fixed state fixedRead]
    change (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1
        (leafEdge data wf site (serialBottomPort data wf site port atSite topSide)
          (serialBottomPort_atom data wf site port atSite topSide)) =
      (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1
        (leafEdge data wf site port atSite)
    rw [leafRead, leafRead]
    exact (source_transparent data wf site kind presentations epsilon state regular atSite
      (serialBottomPort_serial data wf site port atSite topSide)).symm

/-! ## The reverse direction -/

/-- **The leaf's fixed values.** A regular leaf state with bottom boundary
`leafBottom F w` carries `F` at every fixed end: at the copies directly, at a
fixed top end through the O-transparency of the site and the pinned value of
the bottom end serial to it. -/
theorem leaf_fixedValues (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (fixedAreTop : FixedEndsAreTop data)
    (pB : (OutF).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixedValues : Definition73FixedPhaseConfiguration d (OutF)) (w : ULine data wf site → PhasePoint d)
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (leafRegular : ∀ atom, leaf ∈ (pB atom).definition73RegularContactStateSet epsilon)
    (bottom : definition73BottomEndPhaseRestriction leaf.1 = leafBottom data wf site fixedValues w)
    (edge : Definition73FixedEdge (OutF)) :
    leaf.1 edge.val = fixedValues edge := by
  obtain ⟨port, atSite, same⟩ := exists_leafEdge data wf site edge.val
  cases sideEq : data.incidence.portSide port with
  | bottom =>
      have isBottom : (OutF).IsBottomEnd edge.val := by
        rw [← same]
        exact leafEdge_isBottomEnd data wf site port atSite sideEq
      have value := congrFun bottom ⟨edge.val, isBottom⟩
      rw [leafBottom_fixed data wf site fixedAreTop fixedValues w _ edge.property] at value
      exact value
  | top =>
      have topFixed : leafEdge data wf site port atSite ∈ (OutF).fixedEndEdges := by
        rw [same]
        exact edge.property
      have fixedForm : (OutF).edgeForm (leafEdge data wf site port atSite) = .nonemptyEnd .fixed :=
        ((OutF).mem_fixedEndEdges _).mp topFixed
      have lowerNotBond := leafTop_fixed_partner_notBond data wf site kind pins port atSite sideEq fixedForm
      have lowerNotFixed : leafEdge data wf site (serialBottomPort data wf site port atSite sideEq)
          (serialBottomPort_atom data wf site port atSite sideEq) ∉ (OutF).fixedEndEdges := by
        intro lowerFixed
        exact leafEdge_bottomEnd_not_fixed data wf site fixedAreTop _ _
          (serialBottomPort_side data wf site port atSite sideEq) lowerNotBond
          (((OutF).mem_fixedEndEdges _).mp lowerFixed)
      have value := congrFun bottom ⟨leafEdge data wf site (serialBottomPort data wf site port atSite sideEq)
        (serialBottomPort_atom data wf site port atSite sideEq),
        leafEdge_isBottomEnd data wf site _ _ (serialBottomPort_side data wf site port atSite sideEq)⟩
      rw [leafBottom_of_not_uLine data wf site fixedValues w _
          (not_uLine_of_topFixed data wf site port atSite sideEq topFixed),
        pinnedBottom_leaf data wf site fixedValues port atSite sideEq topFixed lowerNotFixed] at value
      have transparent := leaf_transparent data wf site kind pB epsilon leaf leafRegular atSite
        (serialBottomPort_atom data wf site port atSite sideEq)
        (serialBottomPort_serial data wf site port atSite sideEq)
      calc leaf.1 edge.val = leaf.1 (leafEdge data wf site port atSite) := by rw [same]
        _ = _ := transparent
        _ = fixedValues ⟨leafEdge data wf site port atSite, topFixed⟩ := value
        _ = fixedValues edge := by
            congr 1
            exact Subtype.ext same

/-- Two free-side original bonds of one affected class have the same recovered
phase on a regular free state. -/
theorem recovered_eq_of_free_side (pA : (OutT).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (regular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (edgeClass : AffectedOriginalClass hp S)
    (first second : OriginalBond (canonicalOriginalSegment hp edgeClass.val))
    (firstSide : OriginalStarSide data wf S ⟨first.val.val,
      (data.incidence.mem_starEdges _).mpr (Or.inl first.val.property)⟩ = true)
    (secondSide : OriginalStarSide data wf S ⟨second.val.val,
      (data.incidence.mem_starEdges _).mpr (Or.inl second.val.property)⟩ = true) :
    (recoverOriginalCutPair data wf S d (free, leaf)).1 first.val.val =
      (recoverOriginalCutPair data wf S d (free, leaf)).1 second.val.val := by
  have read : ∀ (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val))
      (side : OriginalStarSide data wf S ⟨bond.val.val,
        (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ = true),
      (recoverOriginalCutPair data wf S d (free, leaf)).1 bond.val.val =
        free.1 ((outputStarOriginalSubtypeEquiv data wf S true).symm
          ⟨⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩,
            side⟩).val := by
    intro bond side
    let star : Definition73StarEdge data.incidence :=
      ⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩
    let child := (outputStarOriginalSubtypeEquiv data wf S true).symm ⟨star, side⟩
    have childRead : (outputStarOriginalSubtypeEquiv data wf S true child).val = star := by
      simp only [child, Equiv.apply_symm_apply]
    have wholeRead : (generalCutStarEdgeEquiv hp ha S).symm star =
        generalCutOutputStarSumEquiv data wf S (Sum.inl child) := by
      rw [Equiv.symm_apply_eq]
      exact childRead.symm
    rw [recoverOriginalCutPair_eq_wholeOf]
    change recoverOriginalPhases hp ha S d (wholeOf data wf S (free, leaf)).1 star.val = _
    rw [recoverOriginalPhases_star, wholeRead, generalCutOutputStarSumEquiv_inl_val]
    change Sum.elim free.1 leaf.1 ((generalCutOutputEdgeSumEquiv data wf S).symm
      (generalCutOutputEdgeEquiv data wf S true child.val).val) = free.1 child.val
    rw [← generalCutOutputEdgeSumEquiv_inl, Equiv.symm_apply_apply]
    rfl
  rw [read first firstSide, read second secondSide]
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
    firstNonempty secondNonempty same firstSide secondSide
  exact (generalCutOutputData_wellFormed data wf S true).linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    pA epsilon free regular classes.2.2

/-- The anchor of every affected class is a free-side original bond. -/
theorem anchor_side (edgeClass : AffectedOriginalClass hp S) :
    OriginalStarSide data wf S (originalAnchorStar hp ha S edgeClass) = true := by
  rw [originalStarSide_eq_actual, anchorWholeStar_eq_symm data wf S edgeClass]
  exact decide_eq_true (generalCutAnchorWholeStar_free data wf S edgeClass)

/-- The recovered phase of the anchor of a class is the free anchor phase. -/
theorem recovered_anchor (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF)) (edgeClass : AffectedOriginalClass hp S) :
    (recoverOriginalCutPair data wf S d (free, leaf)).1 (affectedAnchorBond hp ha S edgeClass).val.val =
      free.1 (generalCutAnchorFreeStar data wf S edgeClass).val := by
  rw [recoverOriginalCutPair_eq_wholeOf]
  change recoverOriginalPhases hp ha S d (wholeOf data wf S (free, leaf)).1
    (originalAnchorStar hp ha S edgeClass).val = _
  rw [recoverOriginalPhases_star, anchorWholeStar_eq_symm data wf S edgeClass,
    ← anchorFreeStar_whole_val data wf S edgeClass, ← generalCutOutputState_phase,
    outputState_wholeOf_true]

/-- **An original bond whose star copy is not free** is read at a top bond of
the site over a bottom bond: the internal simple pair of the class through the
site. -/
theorem nonfree_bond (kind : data.incidence.atomKind site = .O)
    (edgeClass : AffectedOriginalClass hp S)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val))
    (side : OriginalStarSide data wf S ⟨bond.val.val,
      (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ = false) :
    ∃ (port : data.incidence.Port) (atSite : data.incidence.portAtom port = site)
      (top : data.incidence.portSide port = .top)
      (portBond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond),
      data.incidence.edgeForm
          (data.incidence.portEdge (serialBottomPort data wf site port atSite top)) = .bond ∧
        portClass data wf site atSite portBond = edgeClass ∧
        ((generalCutStarEdgeEquiv hp ha S).symm ⟨bond.val.val,
          (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩).val =
          (Whole).portEdge port := by
  let localEdge := affectedBondNonfixedEquiv hp ha S edgeClass bond
  let whole : Definition73StarEdge (Whole) :=
    generalCutStarNamedEquiv hp ha S ⟨Sum.inr ⟨edgeClass, localEdge.val⟩, localEdge.property⟩
  have wholeVal : whole.val = generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, localEdge.val⟩) := rfl
  have label : (generalCutStarEdgeEquiv hp ha S).symm ⟨bond.val.val,
      (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ = whole := by
    rw [Equiv.symm_apply_eq]
    exact (Subtype.ext (generalCutStarEdgeEquiv_affected_original hp ha S edgeClass bond)).symm
  rw [originalStarSide_eq_actual, label] at side
  have notFree : ¬ GeneralCutEdgeFree data wf S whole.val := of_decide_eq_false side
  unfold GeneralCutEdgeFree at notFree
  push Not at notFree
  obtain ⟨port, incidentRaw, outside⟩ := notFree
  have incident : (Whole).portEdge port = whole.val := incidentRaw
  have atSite : data.incidence.portAtom port = site := by
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] using outside
  have wholeStar : (Whole).edgeForm whole.val ≠ .nonemptyEnd .fixed := by
    intro fixedForm
    rcases ((Whole).mem_starEdges _).mp whole.property with form | form | form <;>
      rw [form] at fixedForm <;> cases fixedForm
  by_cases portBond : data.incidence.edgeForm (data.incidence.portEdge port) = .bond
  · cases sideEq : data.incidence.portSide port with
    | bottom =>
        exfalso
        apply wholeStar
        rw [← incident, ← leafPort_edgeForm data wf site port atSite]
        exact leafPort_edgeForm_bottomBond data wf site port atSite portBond sideEq
    | top =>
        by_cases lowerBond : data.incidence.edgeForm
            (data.incidence.portEdge (serialBottomPort data wf site port atSite sideEq)) = .bond
        · refine ⟨port, atSite, sideEq, portBond, lowerBond, ?_, ?_⟩
          · have named := ((site_bond_portEdge data wf site atSite portBond).symm.trans incident).trans
              wholeVal
            have tagged := Sum.inr.inj ((generalCutEdgeNaming hp ha S).injective named)
            exact congrArg Sigma.fst tagged
          · rw [label]
            exact incident.symm
        · exfalso
          apply wholeStar
          rw [← incident, ← leafPort_edgeForm data wf site port atSite]
          exact leafEdge_topBond_copy data wf site kind port atSite portBond sideEq lowerBond
  · exfalso
    have named := ((generalCutRaw_inherited_portEdge hp ha S port portBond).symm.trans incident).trans
      wholeVal
    have tagged := (generalCutEdgeNaming hp ha S).injective named
    cases tagged

/-- **The recovered phase of the internal simple pair** is the free anchor
phase of its class: it is read from the leaf, carried across the O-site by
the leaf's transparency to the class's copy, and the copy is the copied
anchor. -/
theorem recovered_nonfree (kind : data.incidence.atomKind site = .O)
    (pB : (OutF).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (leafRegular : ∀ atom, leaf ∈ (pB atom).definition73RegularContactStateSet epsilon)
    (leafFixed : ∀ edge : Definition73FixedEdge (OutF),
      leaf.1 edge.val = copiedBoundaryAt data wf S d fixed free edge)
    (edgeClass : AffectedOriginalClass hp S)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val))
    (side : OriginalStarSide data wf S ⟨bond.val.val,
      (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ = false) :
    (recoverOriginalCutPair data wf S d (free, leaf)).1 bond.val.val =
      free.1 (generalCutAnchorFreeStar data wf S edgeClass).val := by
  obtain ⟨port, atSite, top, portBond, lowerBond, classEq, wholeEq⟩ :=
    nonfree_bond data wf site kind edgeClass bond side
  have lowerAt := serialBottomPort_atom data wf site port atSite top
  have lowerSide := serialBottomPort_side data wf site port atSite top
  have recovered : (recoverOriginalCutPair data wf S d (free, leaf)).1 bond.val.val =
      leaf.1 (leafEdge data wf site port atSite) := by
    rw [recoverOriginalCutPair_eq_wholeOf]
    change recoverOriginalPhases hp ha S d (wholeOf data wf S (free, leaf)).1
      (⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ :
        Definition73StarEdge data.incidence).val = _
    rw [recoverOriginalPhases_star, wholeEq]
    exact wholeOf_leafEdge data wf site (free, leaf) port atSite
  have lowerFixed : leafEdge data wf site (serialBottomPort data wf site port atSite top) lowerAt ∈
      (OutF).fixedEndEdges :=
    ((OutF).mem_fixedEndEdges _).mpr
      (leafPort_edgeForm_bottomBond data wf site _ lowerAt lowerBond lowerSide)
  have classLower : portClass data wf site lowerAt lowerBond = edgeClass :=
    (portClass_eq_of_serial data wf site kind atSite portBond lowerAt lowerBond
      (serialBottomPort_serial data wf site port atSite top)).symm.trans classEq
  rw [recovered, leaf_transparent data wf site kind pB epsilon leaf leafRegular atSite lowerAt
      (serialBottomPort_serial data wf site port atSite top)]
  have copyValue := leafFixed ⟨_, lowerFixed⟩
  rw [copiedBoundaryAt_new data wf S fixed free ⟨_, lowerFixed⟩ _ _
    (leafEdge_bottomBond_named data wf site _ lowerAt lowerBond lowerSide lowerFixed)] at copyValue
  rw [← classLower]
  exact copyValue

/-- **The recovered diagonal.** For a regular free state and a regular leaf
state carrying the copied boundary at its fixed ends, the recovered state is
constant on every affected class. -/
theorem recovered_diagonal (kind : data.incidence.atomKind site = .O)
    (pA : (OutT).Definition73AtomBranchPresentationFamily)
    (pB : (OutF).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (freeRegular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (leafRegular : ∀ atom, leaf ∈ (pB atom).definition73RegularContactStateSet epsilon)
    (leafFixed : ∀ edge : Definition73FixedEdge (OutF),
      leaf.1 edge.val = copiedBoundaryAt data wf S d fixed free edge) :
    OriginalAffectedBondDiagonal hp S d (recoverOriginalCutPair data wf S d (free, leaf)).1 := by
  have value : ∀ (edgeClass : AffectedOriginalClass hp S)
      (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val)),
      (recoverOriginalCutPair data wf S d (free, leaf)).1 bond.val.val =
        free.1 (generalCutAnchorFreeStar data wf S edgeClass).val := by
    intro edgeClass bond
    cases side : OriginalStarSide data wf S ⟨bond.val.val,
        (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩ with
    | true =>
        rw [recovered_eq_of_free_side data wf site pA epsilon free leaf freeRegular edgeClass bond
          (affectedAnchorBond hp ha S edgeClass) side (anchor_side data wf site edgeClass)]
        exact recovered_anchor data wf site free leaf edgeClass
    | false =>
        exact recovered_nonfree data wf site kind pB epsilon fixed free leaf leafRegular leafFixed
          edgeClass bond side
  intro edgeClass first second
  rw [value edgeClass first, value edgeClass second]

/-- **Reverse direction.** A regular free state with top boundary
`(inheritedFixed fixed, oFreeSplit⁻¹(u, b))` and a regular leaf state with
bottom boundary `leafBottom (copied boundary of the free state) w` recover a
regular source state with top boundary `(fixed, oOriginalSplit⁻¹(u, b, w))`,
whose cut reading is the reassembled whole-cut state. -/
theorem recovered_of_outputs (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (fixedAreTop : FixedEndsAreTop data)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (OutT).Definition73AtomBranchPresentationFamily)
    (pB : (OutF).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (b : BLine data wf site → PhasePoint d)
    (w : ULine data wf site → PhasePoint d)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (freeRegular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (leafRegular : ∀ atom, leaf ∈ (pB atom).definition73RegularContactStateSet epsilon)
    (freeTop : originalTopReader freePath free =
      (topSplit freePath).symm ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
        (oFreeSplit data wf site kind pins d).symm (u, b)))
    (leafBot : definition73BottomEndPhaseRestriction leaf.1 =
      leafBottom data wf site (copiedBoundaryAt data wf S d fixed free) w) :
    (∀ atom, recoverOriginalCutPair data wf S d (free, leaf) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) ∧
      originalTopReader hp (recoverOriginalCutPair data wf S d (free, leaf)) =
        (topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
          (oOriginalSplit data wf site d).symm (u, (b, w))) := by
  have leafFixed := leaf_fixedValues data wf site kind pins fixedAreTop pB epsilon _ w leaf leafRegular
    leafBot
  have agree := newFixedCopiesAgree_of_fixedValues data wf site fixed free leaf leafFixed
  have diagonal := recovered_diagonal data wf site kind pA pB epsilon fixed free leaf freeRegular
    leafRegular leafFixed
  obtain ⟨regular, read⟩ := recovered_regular_of_agree_diagonal data wf site presentations pA pB epsilon
    free leaf freeRegular leafRegular agree diagonal
  refine ⟨regular, ?_⟩
  have freeRead : generalCutOutputState data wf S true
      (generalCutOriginalState hp ha S (recoverOriginalCutPair data wf S d (free, leaf))) = free := by
    rw [read, outputState_wholeOf_true]
  have leafRead : generalCutOutputState data wf S false
      (generalCutOriginalState hp ha S (recoverOriginalCutPair data wf S d (free, leaf))) = leaf := by
    rw [read, outputState_wholeOf_false]
  obtain ⟨freeFixed, freeInherited, freeNew⟩ :=
    (oFreeTop_iff data wf site kind pins fixed u b free).mp freeTop
  rw [originalTopReader_eq_topSplit_symm_iff]
  constructor
  · apply fixedTop_of_outputs data wf site fixed
    · rw [freeRead]
      exact freeFixed
    · rw [leafRead, freeRead]
      funext edge
      exact leafFixed ⟨edge.1.1, edge.2⟩
  · apply (oOriginalComplement_iff data wf site u b w _).mpr
    refine ⟨fun line => ?_, fun line => ?_, fun line => ?_⟩
    · calc (recoverOriginalCutPair data wf S d (free, leaf)).1
            (wf.linePathWellFormed.lineEnds.topEndOf line.val.1).1 =
          (generalCutOutputState data wf S true (generalCutOriginalState hp ha S
            (recoverOriginalCutPair data wf S d (free, leaf)))).1
            ((freePath).lineEnds.topEndOf (inheritedOutputComplementLine data wf S true
              (freeAllocatedOriginalComplementEquiv data wf S line)).1).1 := by
            rw [inheritedOutputComplementLine_top, outputState_inheritedTop data wf S true,
              cutState_topEmbedding data wf S]
            rfl
        _ = u line := by
            rw [freeRead]
            exact freeInherited line
    · calc (recoverOriginalCutPair data wf S d (free, leaf)).1
            (wf.linePathWellFormed.lineEnds.topEndOf line.val.val.1).1 =
          (recoverOriginalCutPair data wf S d (free, leaf)).1
            (data.incidence.portEdge (fixedLineTopPort data wf site line.val)) := by
            rw [fixedLineTopPort_edge]
        _ = (recoverOriginalCutPair data wf S d (free, leaf)).1
            (data.incidence.portEdge (fixedLineBottomPort data wf site line.val)) :=
          source_transparent data wf site kind presentations epsilon _ regular
            (fixedLineTopPort_atom data wf site line.val) (fixedLine_serial data wf site line.val)
        _ = (generalCutOutputState data wf S true (generalCutOriginalState hp ha S
            (recoverOriginalCutPair data wf S d (free, leaf)))).1
            (newOutputTopOf data wf site (bLineClass data wf site line)
              (bLineClass_zero data wf site line)).val :=
          (cut_newTop data wf site _ diagonal line).symm
        _ = b line := by
            rw [freeRead]
            exact freeNew line
    · calc (recoverOriginalCutPair data wf S d (free, leaf)).1
            (wf.linePathWellFormed.lineEnds.topEndOf line.val.val.1).1 =
          (recoverOriginalCutPair data wf S d (free, leaf)).1
            (data.incidence.portEdge (fixedLineTopPort data wf site line.val)) := by
            rw [fixedLineTopPort_edge]
        _ = (recoverOriginalCutPair data wf S d (free, leaf)).1
            (data.incidence.portEdge (fixedLineBottomPort data wf site line.val)) :=
          source_transparent data wf site kind presentations epsilon _ regular
            (fixedLineTopPort_atom data wf site line.val) (fixedLine_serial data wf site line.val)
        _ = leaf.1 (uBottomEdge data wf site line).val :=
          recovered_leafPort data wf site (free, leaf) _ read diagonal _ _
        _ = w line := by
            have value := congrFun leafBot (uBottomEdge data wf site line)
            rw [leafBottom_uLine] at value
            exact value

end Transfer

end

end Boltzmann.Molecule.Section14FixedTopOSite
