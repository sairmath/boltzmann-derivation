module

public import Boltzmann.Molecule.MixedFixedRootCompositionTopFixedGeometry

/-!
# The childless fixed cut at every top configuration

Locked arXiv:2408.07818v3, Definition 8.12 and Proposition 8.14 (printed
pp. 71--73) for a source whose fixed ends are all top ends, cut at a
childless atom (see `MixedFixedRootCompositionTopFixedGeometry`).

The backward raw law at a top configuration is a Dirac mass at the unique
regular-contact state with that top boundary, or zero. At EVERY original top
configuration `(fixed, otherA, otherL)`:
* the top configuration of an original state is exactly the pair of top
  configurations of its two cut outputs, where the fixed output's fixed tops
  carry `copiedBoundaryAt fixed` of the SAME free output (`topTransfer`);
* a regular original state cuts into two regular outputs; conversely two
  regular outputs whose new copies agree with their anchors recover a
  regular original state (`recovered_regular_of_agree`), and the copied
  boundary gives exactly that agreement (`newFixedCopiesAgree_of_copied`).
Hence the original backward law is the free backward law followed by the
fixed backward law at the copied boundary, with the complete original state
recovered (`topFiber`). Every fixed tuple is used; no almost-everywhere
statement is restricted to a fiber, and no Liouville step is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootCompositionTopFixed

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutPhaseReader RawIncidence.OvSegment.GeneralCutPhaseEmbedding
open RawIncidence.OvSegment.GeneralCutStarData RawIncidence.OvSegment.GeneralCutFixedData
open RawIncidence.OvSegment.GeneralCutInheritedEnds RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open GeneralCutRawStateRecovery ActualNativeFreeSpine
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalOutputComplementTop
open TerminalFreeFixedEndsAreTop RegularJointBackwardAssembly BackwardRawTopReadback
open Section14BackwardFixedPoint MixedFixedRootComposition
open scoped ENNReal

noncomputable section

/-- Measurable parameter integration against a comapped s-finite kernel. -/
private theorem measurable_parameter_lintegral
    {A B Y : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    (kernel : Kernel B Y) [IsSFiniteKernel kernel]
    (input : A → B) (hinput : Measurable input)
    {test : A × Y → ℝ≥0∞} (htest : Measurable test) :
    Measurable (fun a => ∫⁻ y, test (a, y) ∂kernel (input a)) := by
  let shifted := kernel.comap input hinput
  letI : IsSFiniteKernel shifted := by
    dsimp only [shifted]
    infer_instance
  exact htest.lintegral_kernel_prod_right' (κ := shifted)

/-! ## Top boundaries through the retained fixed-top chart -/

/-- The retained chart reads an actual state's fixed tops and complementary
tops. -/
theorem topSplit_originalTopReader {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    topSplit hpath (originalTopReader hpath state) =
      (fixedTopReader state,
        fun line : ComplementTopLine hpath => state.1 (hpath.lineEnds.topEndOf line.1).1) := by
  apply Prod.ext
  · exact (fixedTopReader_eq_split hpath state).symm
  · rw [topSplit_apply]
    rfl

/-- A state has a prescribed top boundary exactly when its fixed tops and
its complementary tops are the prescribed tuples. -/
theorem originalTopReader_eq_topSplit_symm_iff {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed)
    (state : Definition73AllEdgeRealAssociatedVariables d M) (fixedTop : FixedTopPhase d M)
    (other : ComplementTopPhase d hpath) :
    originalTopReader hpath state = (topSplit hpath).symm (fixedTop, other) ↔
      fixedTopReader state = fixedTop ∧
        ∀ line : ComplementTopLine hpath, state.1 (hpath.lineEnds.topEndOf line.1).1 = other line := by
  constructor
  · intro same
    have split := congrArg (topSplit hpath) same
    rw [MeasurableEquiv.apply_symm_apply, topSplit_originalTopReader, Prod.mk.injEq] at split
    exact ⟨split.1, fun line => congrFun split.2 line⟩
  · rintro ⟨fixedRead, complement⟩
    have split : topSplit hpath (originalTopReader hpath state) = (fixedTop, other) := by
      rw [topSplit_originalTopReader, fixedRead]
      congr 1
      funext line
      exact complement line
    rw [← split, MeasurableEquiv.symm_apply_apply]

/-! ## The two output parameter blocks -/

section Blocks

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
  {d : ℕ}

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- Every fixed end of the free output is an inherited original fixed end. -/
theorem freeFixedEdge_inherited (edge : Definition73FixedEdge (OutT)) :
    ∃ original : Definition73FixedEdge data.incidence,
      generalCutFixedEdgeEquiv hp ha selection
        (generalCutOutputFixedEdge data wf selection true edge) = Sum.inl original := by
  have free : GeneralCutEdgeFree data wf selection
      (generalCutOutputFixedEdge data wf selection true edge).val :=
    of_decide_eq_true (generalCutOutputEdgeEquiv_allocation data wf selection true edge.val)
  obtain ⟨original, inherited⟩ := generalCut_free_fixed_inherited data wf selection _
    (generalCutOutputFixedEdge data wf selection true edge).property free
  refine ⟨original, ?_⟩
  have same : generalCutOutputFixedEdge data wf selection true edge =
      (generalCutFixedEdgeEquiv hp ha selection).symm (Sum.inl original) := by
    apply Subtype.ext
    rw [generalCutFixedEdgeEquiv_symm_original_val]
    exact inherited.symm
  rw [same, Equiv.apply_symm_apply]

/-- **The free output's fixed input never reads the free phases**: for ANY
outer free coordinates, the restricted whole-cut block is the same. -/
theorem anchored_free_parameters (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (outer outer' : Definition73RealAssociatedVariables d (OutT)) :
    generalCutOutputFixedParameters data wf selection d true
        (generalCutAnchoredParameters data wf selection d fixed outer) =
      generalCutOutputFixedParameters data wf selection d true
        (generalCutAnchoredParameters data wf selection d fixed outer') := by
  funext edge
  obtain ⟨original, inherited⟩ := freeFixedEdge_inherited data wf selection edge
  change generalCutFixedPhaseFromFree data wf selection d fixed outer.1
      (generalCutOutputFixedEdge data wf selection true edge) =
    generalCutFixedPhaseFromFree data wf selection d fixed outer'.1
      (generalCutOutputFixedEdge data wf selection true edge)
  unfold generalCutFixedPhaseFromFree
  rw [inherited]

/-- In particular `inheritedFixed` is the restricted whole-cut block at EVERY
free state, not only at the zero phases used to write it down. -/
theorem inheritedFixed_eq_anchored (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (outer : Definition73RealAssociatedVariables d (OutT)) :
    generalCutOutputFixedParameters data wf selection d true
        (generalCutAnchoredParameters data wf selection d fixed outer) =
      inheritedFixed data wf selection d fixed :=
  anchored_free_parameters data wf selection fixed outer _

/-- The free output's inherited fixed end keeps the supplied original value. -/
theorem inheritedFixed_apply (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (edge : Definition73FixedEdge (OutT)) (original : Definition73FixedEdge data.incidence)
    (inherited : generalCutFixedEdgeEquiv hp ha selection
      (generalCutOutputFixedEdge data wf selection true edge) = Sum.inl original) :
    inheritedFixed data wf selection d fixed edge = fixed original := by
  change generalCutFixedPhaseFromFree data wf selection d fixed (fun _ => 0)
    (generalCutOutputFixedEdge data wf selection true edge) = _
  unfold generalCutFixedPhaseFromFree
  rw [inherited]

/-- An inherited original fixed end of the fixed output keeps its value. -/
theorem copiedBoundaryAt_inherited (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (edge : Definition73FixedEdge (OutF)) (original : Definition73FixedEdge data.incidence)
    (inherited : generalCutFixedEdgeEquiv hp ha selection
      (generalCutOutputFixedEdge data wf selection false edge) = Sum.inl original) :
    copiedBoundaryAt data wf selection d fixed state edge = fixed original := by
  change generalCutFixedPhaseFromFree data wf selection d fixed
    (definition73RestrictStarPhase d _ state.1)
    (generalCutOutputFixedEdge data wf selection false edge) = _
  unfold generalCutFixedPhaseFromFree
  rw [inherited]

/-- A new copy of the fixed output reads its same-class anchor in the free
state (Definition 8.12). -/
theorem copiedBoundaryAt_new (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (edge : Definition73FixedEdge (OutF))
    (edgeClass : AffectedOriginalClass hp selection)
    (copy : AffectedFixedCopy hp ha selection edgeClass)
    (newCopy : generalCutFixedEdgeEquiv hp ha selection
      (generalCutOutputFixedEdge data wf selection false edge) = Sum.inr ⟨edgeClass, copy⟩) :
    copiedBoundaryAt data wf selection d fixed state edge =
      state.1 (generalCutAnchorFreeStar data wf selection edgeClass).val := by
  change generalCutFixedPhaseFromFree data wf selection d fixed
    (definition73RestrictStarPhase d _ state.1)
    (generalCutOutputFixedEdge data wf selection false edge) = _
  unfold generalCutFixedPhaseFromFree
  rw [newCopy]
  rfl

theorem measurable_copiedBoundaryAt (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    Measurable (copiedBoundaryAt data wf selection d fixed) :=
  (measurable_copiedBoundaryAt_pair data wf selection d).comp
    (measurable_const.prodMk measurable_id)

/-! ## Inherited top ends of the outputs -/

/-- The output edge of an allocated inherited top is the SAME whole-cut edge. -/
theorem inheritedOutputTop_whole (side : Bool) (top : AllocatedOriginalTop data wf selection side) :
    (generalCutOutputEdgeEquiv data wf selection side
      (inheritedOutputTop data wf selection side top).val).val =
      (generalCutTopEndEmbedding hp ha selection top.val).val := by
  change ((generalCutOutputRealization data wf selection side).edgeEquiv.symm
    ((generalCutOutputRealization data wf selection side).topEndEquiv
      ⟨generalCutTopEndEmbedding hp ha selection top.val,
        (generalCutOutput_component_mem_iff data wf selection side _).mpr top.property⟩).val).val = _
  rw [(generalCutOutputRealization data wf selection side).topEndEquiv_edge, Equiv.symm_apply_apply]

/-- An output state reads an inherited top from the whole-cut state. -/
theorem outputState_inheritedTop (side : Bool)
    (whole : Definition73AllEdgeRealAssociatedVariables d (generalCutData data wf selection).incidence)
    (top : AllocatedOriginalTop data wf selection side) :
    (generalCutOutputState data wf selection side whole).1
        (inheritedOutputTop data wf selection side top).val =
      whole.1 (generalCutTopEndEmbedding hp ha selection top.val).val := by
  rw [generalCutOutputState_phase, inheritedOutputTop_whole]

/-- The whole-cut reading of an original state keeps every original top. -/
theorem cutState_topEmbedding (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (top : data.incidence.TopEnd) :
    (generalCutOriginalState hp ha selection state).1
        (generalCutTopEndEmbedding hp ha selection top).val = state.1 top.val :=
  generalCutPhaseReader_named_untouched hp ha selection d state.1
    (generalCutEndUntouched hp selection
      ⟨top.val, ((data.incidence.isTopEnd_iff _).mp top.property).1⟩)

/-- An inherited original FIXED top is a fixed top of its output. -/
theorem inheritedOutputTop_fixed (side : Bool) (top : AllocatedOriginalTop data wf selection side)
    (fixed : top.val.val ∈ data.incidence.fixedEndEdges) :
    (inheritedOutputTop data wf selection side top).val ∈
      (generalCutOutputData data wf selection side).incidence.fixedEndEdges := by
  rw [RawIncidence.mem_fixedEndEdges, inheritedOutputTop_form]
  exact (data.incidence.mem_fixedEndEdges _).mp fixed

/-- Its whole-cut fixed edge is the SAME original fixed edge (inherited). -/
theorem inheritedOutputTop_fixedEquiv (side : Bool)
    (top : AllocatedOriginalTop data wf selection side)
    (fixed : top.val.val ∈ data.incidence.fixedEndEdges) :
    generalCutFixedEdgeEquiv hp ha selection
      (generalCutOutputFixedEdge data wf selection side
        ⟨(inheritedOutputTop data wf selection side top).val,
          inheritedOutputTop_fixed data wf selection side top fixed⟩) =
      Sum.inl ⟨top.val.val, fixed⟩ := by
  have same : generalCutOutputFixedEdge data wf selection side
      ⟨(inheritedOutputTop data wf selection side top).val,
        inheritedOutputTop_fixed data wf selection side top fixed⟩ =
      (generalCutFixedEdgeEquiv hp ha selection).symm (Sum.inl ⟨top.val.val, fixed⟩) := by
    apply Subtype.ext
    rw [generalCutFixedEdgeEquiv_symm_original_val]
    exact inheritedOutputTop_whole data wf selection side top
  rw [same, Equiv.apply_symm_apply]

end Blocks

/-! ## Regular states through the cut -/

section Regular

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
  {d : ℕ}

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- A regular original state cuts into two regular outputs (any selection,
any fixed ends). -/
theorem cut_outputs_regular
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (OutT).Definition73AtomBranchPresentationFamily)
    (pB : (OutF).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    (∀ atom, generalCutOutputState data wf selection true
        (generalCutOriginalState hp ha selection state) ∈
          (pA atom).definition73RegularContactStateSet epsilon) ∧
      ∀ atom, generalCutOutputState data wf selection false
        (generalCutOriginalState hp ha selection state) ∈
          (pB atom).definition73RegularContactStateSet epsilon := by
  have diagonal := originalAffectedBondDiagonal_of_regularContact hp selection d
    presentations epsilon state regular
  have whole : ∀ atom, generalCutOriginalState hp ha selection state ∈
      (generalCutOriginalBranchPresentationFamily hp ha selection presentations
        atom).definition73RegularContactStateSet epsilon := fun atom =>
    (originalState_regular_iff_of_diagonal data wf selection presentations epsilon state
      diagonal atom).mpr (regular atom)
  exact (wholeRegular_iff_outputs data wf selection _ pA pB epsilon _).mp whole

end Regular

section Childless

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

/-- **Definition 8.12 agreement from the copied boundary.** If the fixed
output carries the copied boundary of the free output at its fixed tops, the
reassembled whole-cut state has every new copy equal to its anchor. -/
theorem newFixedCopiesAgree_of_copied (childless : Childless data site)
    (fixedAreTop : FixedEndsAreTop data)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (copied : fixedTopReader leaf =
      fun edge => copiedBoundaryAt data wf S d fixed free ⟨edge.1.1, edge.2⟩) :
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
  have childTop : (OutF).IsTopEnd child :=
    fixedOutput_fixedEndsAreTop data wf site childless fixedAreTop child childFixed
  have named : generalCutFixedEdgeEquiv hp ha S
      (generalCutOutputFixedEdge data wf S false ⟨child, childFixed⟩) =
        Sum.inr ⟨edgeClass, copy⟩ := by
    have same : generalCutOutputFixedEdge data wf S false ⟨child, childFixed⟩ = fixedWhole :=
      Subtype.ext read
    rw [same, Equiv.apply_symm_apply]
  have value := congrFun copied ⟨⟨child, childTop⟩, childFixed⟩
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

/-- **Reverse correspondence.** A regular free state and a regular fixed
state whose new copies agree with their anchors recover a regular original
state, whose cut reading is exactly the reassembled whole-cut state. -/
theorem recovered_regular_of_agree (childless : Childless data site)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (OutT).Definition73AtomBranchPresentationFamily)
    (pB : (OutF).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (freeRegular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (leafRegular : ∀ atom, leaf ∈ (pB atom).definition73RegularContactStateSet epsilon)
    (agree : NewFixedCopiesAgree hp ha S d (wholeOf data wf S (free, leaf)).1) :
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
  have diagonal := childless_recovered_diagonal data wf site childless pA epsilon free leaf freeRegular
  refine ⟨fun atom => ?_, read⟩
  have iff := originalState_regular_iff_of_diagonal data wf S presentations epsilon _ diagonal atom
  rw [read] at iff
  exact iff.mp (wholeRegular atom)

/-! ## Top boundaries through the childless cut -/

/-- The free output's fixed tops of a cut original state carry the
inherited original fixed tuple. -/
theorem freeFixedTop_of_cut (fixedAreTop : FixedEndsAreTop data)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (fixedRead : fixedTopReader state = fun edge => fixed ⟨edge.1.1, edge.2⟩) :
    fixedTopReader (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)) =
      fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩ := by
  rw [← outputFixedTopFromFreeState_source data wf S true fixedAreTop state, fixedRead]
  funext edge
  rw [← inheritedFixed_eq_anchored data wf S fixed
    (definition73RestrictStarPhase d _
      (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1,
      (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).2)]
  rfl

/-- The fixed output's fixed tops of a cut original state carry exactly the
copied boundary of the SAME free output. -/
theorem fixedFixedTop_of_cut (fixedAreTop : FixedEndsAreTop data)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (fixedRead : fixedTopReader state = fun edge => fixed ⟨edge.1.1, edge.2⟩) :
    fixedTopReader (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)) =
      fun edge => copiedBoundaryAt data wf S d fixed
        (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state))
        ⟨edge.1.1, edge.2⟩ := by
  rw [← outputFixedTopFromFreeState_source data wf S false fixedAreTop state, fixedRead]
  rfl

/-- Conversely the output fixed tops determine the original fixed tops. -/
theorem fixedTop_of_outputs (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (freeFixed : fixedTopReader
      (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)) =
        fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩)
    (leafFixed : fixedTopReader
      (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)) =
        fun edge => copiedBoundaryAt data wf S d fixed
          (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state))
          ⟨edge.1.1, edge.2⟩) :
    fixedTopReader state = fun edge => fixed ⟨edge.1.1, edge.2⟩ := by
  funext edge
  change state.1 edge.1.1 = fixed ⟨edge.1.1, edge.2⟩
  rw [← cutState_topEmbedding data wf S state edge.1]
  cases side : decide (GeneralCutEdgeFree data wf S
      (generalCutTopEndEmbedding hp ha S edge.1).val) with
  | true =>
      let top : AllocatedOriginalTop data wf S true := ⟨edge.1, side⟩
      rw [← outputState_inheritedTop data wf S true _ top]
      have value := congrFun freeFixed
        ⟨⟨(inheritedOutputTop data wf S true top).val,
          (inheritedOutputTop data wf S true top).property⟩,
          inheritedOutputTop_fixed data wf S true top edge.2⟩
      change (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
          (inheritedOutputTop data wf S true top).val =
        inheritedFixed data wf S d fixed
          ⟨(inheritedOutputTop data wf S true top).val,
            inheritedOutputTop_fixed data wf S true top edge.2⟩ at value
      rw [value, inheritedFixed_apply data wf S fixed _ ⟨edge.1.1, edge.2⟩
        (inheritedOutputTop_fixedEquiv data wf S true top edge.2)]
  | false =>
      let top : AllocatedOriginalTop data wf S false := ⟨edge.1, side⟩
      rw [← outputState_inheritedTop data wf S false _ top]
      have value := congrFun leafFixed
        ⟨⟨(inheritedOutputTop data wf S false top).val,
          (inheritedOutputTop data wf S false top).property⟩,
          inheritedOutputTop_fixed data wf S false top edge.2⟩
      change (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1
          (inheritedOutputTop data wf S false top).val =
        copiedBoundaryAt data wf S d fixed
          (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state))
          ⟨(inheritedOutputTop data wf S false top).val,
            inheritedOutputTop_fixed data wf S false top edge.2⟩ at value
      rw [value, copiedBoundaryAt_inherited data wf S fixed _ _ ⟨edge.1.1, edge.2⟩
        (inheritedOutputTop_fixedEquiv data wf S false top edge.2)]

/-- The complementary tops of the two outputs of a cut original state are
the split of the original complementary tops. -/
theorem outputComplement_of_cut (childless : Childless data site)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (otherA : ComplementTopPhase d freePath) (otherL : ComplementTopPhase d fixedPath)
    (complement : ∀ line : ComplementTopLine hp, state.1 (wf.linePathWellFormed.lineEnds.topEndOf line.1).1 =
      (childlessComplementTopSplit data wf site childless d).symm (otherA, otherL) line) :
    (∀ line : ComplementTopLine freePath,
      (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
        ((awf).linePathWellFormed.lineEnds.topEndOf line.1).1 = otherA line) ∧
    ∀ line : ComplementTopLine fixedPath,
      (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1
        ((lwf).linePathWellFormed.lineEnds.topEndOf line.1).1 = otherL line := by
  constructor
  · intro line
    obtain ⟨source, rfl⟩ := (childlessComplementLineEquiv data wf site childless true).surjective line
    rw [childlessComplementLineEquiv_apply, inheritedOutputComplementLine_top,
      outputState_inheritedTop data wf S true, cutState_topEmbedding data wf S,
      complement source.val]
    have readback := childlessComplementTopSplit_symm_free data wf site childless otherA otherL
      ⟨source.val, of_decide_eq_true source.property⟩
    exact readback
  · intro line
    obtain ⟨source, rfl⟩ :=
      (childlessComplementLineEquiv data wf site childless false).surjective line
    rw [childlessComplementLineEquiv_apply, inheritedOutputComplementLine_top,
      outputState_inheritedTop data wf S false, cutState_topEmbedding data wf S,
      complement source.val]
    have readback := childlessComplementTopSplit_symm_fixed data wf site childless otherA otherL
      ⟨source.val, of_decide_eq_false source.property⟩
    exact readback

/-- Conversely the outputs' complementary tops determine the original ones. -/
theorem complement_of_outputs (childless : Childless data site)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (otherA : ComplementTopPhase d freePath) (otherL : ComplementTopPhase d fixedPath)
    (freeComplement : ∀ line : ComplementTopLine freePath,
      (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
        ((awf).linePathWellFormed.lineEnds.topEndOf line.1).1 = otherA line)
    (leafComplement : ∀ line : ComplementTopLine fixedPath,
      (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1
        ((lwf).linePathWellFormed.lineEnds.topEndOf line.1).1 = otherL line) :
    ∀ line : ComplementTopLine hp, state.1 (wf.linePathWellFormed.lineEnds.topEndOf line.1).1 =
      (childlessComplementTopSplit data wf site childless d).symm (otherA, otherL) line := by
  intro line
  by_cases free : OriginalComplementTopFree data wf S line
  · rw [childlessComplementTopSplit_symm_free data wf site childless otherA otherL ⟨line, free⟩,
      ← freeComplement, inheritedOutputComplementLine_top, outputState_inheritedTop data wf S true,
      cutState_topEmbedding data wf S]
  · rw [childlessComplementTopSplit_symm_fixed data wf site childless otherA otherL ⟨line, free⟩,
      ← leafComplement, inheritedOutputComplementLine_top,
      outputState_inheritedTop data wf S false, cutState_topEmbedding data wf S]

/-- **Top transfer.** An original state has the top boundary
`(fixed, split⁻¹(otherA, otherL))` exactly when its free output has the top
boundary `(inheritedFixed fixed, otherA)` and its fixed output has the top
boundary `(copiedBoundaryAt fixed free, otherL)` at the SAME free output. -/
theorem topTransfer (childless : Childless data site) (fixedAreTop : FixedEndsAreTop data)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (otherA : ComplementTopPhase d freePath) (otherL : ComplementTopPhase d fixedPath)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    originalTopReader hp state =
        (topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
          (childlessComplementTopSplit data wf site childless d).symm (otherA, otherL)) ↔
      originalTopReader freePath
          (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)) =
          (topSplit freePath).symm
            ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩), otherA) ∧
        originalTopReader fixedPath
          (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)) =
          (topSplit fixedPath).symm
            ((fun edge => copiedBoundaryAt data wf S d fixed
              (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state))
              ⟨edge.1.1, edge.2⟩), otherL) := by
  rw [originalTopReader_eq_topSplit_symm_iff, originalTopReader_eq_topSplit_symm_iff,
    originalTopReader_eq_topSplit_symm_iff]
  constructor
  · rintro ⟨fixedRead, complement⟩
    obtain ⟨freeComplement, leafComplement⟩ :=
      outputComplement_of_cut data wf site childless state otherA otherL complement
    exact ⟨⟨freeFixedTop_of_cut data wf site fixedAreTop fixed state fixedRead, freeComplement⟩,
      fixedFixedTop_of_cut data wf site fixedAreTop fixed state fixedRead, leafComplement⟩
  · rintro ⟨⟨freeFixed, freeComplement⟩, leafFixed, leafComplement⟩
    exact ⟨fixedTop_of_outputs data wf site fixed state freeFixed leafFixed,
      complement_of_outputs data wf site childless state otherA otherL freeComplement
        leafComplement⟩

/-! ## The backward law at every top configuration -/

/-- **The childless fixed cut at every top configuration.** The original
backward law at `(fixed, split⁻¹(otherA, otherL))` is the free output's
backward law at `(inheritedFixed fixed, otherA)`, followed by the fixed
output's backward law at `(copiedBoundaryAt fixed free, otherL)` of the SAME
free state, with the complete original state recovered before `Q`. -/
theorem topFiber (childless : Childless data site) (fixedAreTop : FixedEndsAreTop data)
    {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (otherA : ComplementTopPhase d freePath) (otherL : ComplementTopPhase d fixedPath)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂backwardRegularStateKernel (canonicalSchedule wf) hp
        (canonicalFamily wf) epsilon
        ((topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
          (childlessComplementTopSplit data wf site childless d).symm (otherA, otherL)))) =
      ∫⁻ free, ∫⁻ leaf, Q (recoverOriginalCutPair data wf S d (free, leaf))
          ∂backwardRegularStateKernel (canonicalSchedule lwf) fixedPath (canonicalFamily lwf)
            epsilon ((topSplit fixedPath).symm
              ((fun edge => copiedBoundaryAt data wf S d fixed free ⟨edge.1.1, edge.2⟩), otherL))
        ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf)
          epsilon ((topSplit freePath).symm
            ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩), otherA)) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule lwf) fixedPath
    (canonicalFamily lwf) epsilon
  have hInner : ∀ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
      Measurable (fun leaf => Q (recoverOriginalCutPair data wf S d (free, leaf))) :=
    fun free => hQ.comp ((measurable_recoverOriginalCutPair data wf S d).comp
      (measurable_const.prodMk measurable_id))
  have hBoundary : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d (OutT) =>
      (topSplit fixedPath).symm
        ((fun edge : FixedTopEdge (OutF) =>
          copiedBoundaryAt data wf S d fixed free ⟨edge.1.1, edge.2⟩), otherL)) :=
    (topSplit fixedPath).symm.measurable.comp
      ((measurable_pi_lambda _ fun edge =>
        (measurable_pi_apply _).comp (measurable_copiedBoundaryAt data wf S fixed)).prodMk
        measurable_const)
  have hOuter : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d (OutT) =>
      ∫⁻ leaf, Q (recoverOriginalCutPair data wf S d (free, leaf))
        ∂backwardRegularStateKernel (canonicalSchedule lwf) fixedPath (canonicalFamily lwf)
          epsilon ((topSplit fixedPath).symm
            ((fun edge => copiedBoundaryAt data wf S d fixed free ⟨edge.1.1, edge.2⟩), otherL))) :=
    measurable_parameter_lintegral _ _ hBoundary
      (hQ.comp (measurable_recoverOriginalCutPair data wf S d))
  by_cases originalExists : ∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      originalTopReader hp state =
          (topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
            (childlessComplementTopSplit data wf site childless d).symm (otherA, otherL)) ∧
        ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, htop, hregular⟩ := originalExists
    obtain ⟨freeTop, leafTop⟩ :=
      (topTransfer data wf site childless fixedAreTop fixed otherA otherL state).mp htop
    obtain ⟨freeRegular, leafRegular⟩ := cut_outputs_regular data wf S (canonicalFamily wf)
      (canonicalFamily awf) (canonicalFamily lwf) epsilon state hregular
    rw [← htop, backwardRegularStateKernel_at_contact_state (canonicalSchedule wf) hp
        (canonicalFamily wf) he state hregular,
      lintegral_dirac' _ hQ, ← freeTop,
      backwardRegularStateKernel_at_contact_state (canonicalSchedule awf) freePath
        (canonicalFamily awf) he _ freeRegular,
      lintegral_dirac' _ hOuter, ← leafTop,
      backwardRegularStateKernel_at_contact_state (canonicalSchedule lwf) fixedPath
        (canonicalFamily lwf) he _ leafRegular,
      lintegral_dirac' _ (hInner _)]
    exact congrArg Q (recoverOriginalCutPair_read data wf S d state).symm
  · rw [backwardRegularStateKernel_eq_zero_of_no_contact (canonicalSchedule wf) hp
      (canonicalFamily wf) he _ originalExists, lintegral_zero_measure]
    by_cases freeExists : ∃ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
        originalTopReader freePath free = (topSplit freePath).symm
            ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩), otherA) ∧
          ∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon
    · obtain ⟨free, freeTop, freeRegular⟩ := freeExists
      rw [← freeTop, backwardRegularStateKernel_at_contact_state (canonicalSchedule awf) freePath
          (canonicalFamily awf) he free freeRegular,
        lintegral_dirac' _ hOuter]
      by_cases leafExists : ∃ leaf : Definition73AllEdgeRealAssociatedVariables d (OutF),
          originalTopReader fixedPath leaf = (topSplit fixedPath).symm
              ((fun edge => copiedBoundaryAt data wf S d fixed free ⟨edge.1.1, edge.2⟩),
                otherL) ∧
            ∀ atom, leaf ∈ (canonicalFamily lwf atom).definition73RegularContactStateSet epsilon
      · exfalso
        obtain ⟨leaf, leafTop, leafRegular⟩ := leafExists
        have copiedTop := ((originalTopReader_eq_topSplit_symm_iff fixedPath leaf _ _).mp
          leafTop).1
        have agree := newFixedCopiesAgree_of_copied data wf site childless fixedAreTop fixed
          free leaf copiedTop
        obtain ⟨regular, read⟩ := recovered_regular_of_agree data wf site childless
          (canonicalFamily wf) (canonicalFamily awf) (canonicalFamily lwf) epsilon free leaf
          freeRegular leafRegular agree
        apply originalExists
        refine ⟨recoverOriginalCutPair data wf S d (free, leaf), ?_, regular⟩
        apply (topTransfer data wf site childless fixedAreTop fixed otherA otherL _).mpr
        rw [read, outputState_wholeOf_true, outputState_wholeOf_false]
        exact ⟨freeTop, leafTop⟩
      · rw [backwardRegularStateKernel_eq_zero_of_no_contact (canonicalSchedule lwf) fixedPath
          (canonicalFamily lwf) he _ leafExists, lintegral_zero_measure]
    · rw [backwardRegularStateKernel_eq_zero_of_no_contact (canonicalSchedule awf) freePath
        (canonicalFamily awf) he _ freeExists, lintegral_zero_measure]

end Childless

end

end Boltzmann.Molecule.MixedFixedRootCompositionTopFixed
