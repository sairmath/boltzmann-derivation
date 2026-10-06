module

public import Boltzmann.Molecule.Section14FixedTopBottomPeelGeometry

/-!
# The parentless fixed cut at every top configuration

Locked arXiv:2408.07818v3, Definition 8.12 and Proposition 8.14 (printed
pp. 71--73) for a source whose fixed ends are all top ends, cut at a
PARENTLESS site carrying no original fixed end (see
`Section14FixedTopBottomPeelGeometry`).

The backward raw law at a top configuration is a Dirac mass at the unique
regular-contact state with that top boundary, or zero. The site is top-most:
its top ends are original complementary tops `t`, and its bond ends are
fixed bottom copies whose anchors in the free output carry the new top
boundaries `c` of the broken classes. At EVERY original top configuration
`(fixed, u, t)`:
* an original state with that top boundary cuts into a leaf state with top
  boundary `t` and a free state with top boundary `(inheritedFixed, u, c)`,
  where `c` is exactly the leaf's copy phases (`copy_phase_of_cut`,
  `newTop_phase_of_cut`);
* conversely a regular leaf state and a regular free state whose new tops
  are the leaf's copy phases recover a regular original state with that top
  boundary (`regular_newTop_eq_anchor`, `parentless_newFixedCopiesAgree`).
Hence the original backward law is the LEAF backward law followed by the free
backward law at the leaf's copy phases (`bottomPeelFiber`); the order is the
reverse of the cut order, which the assembly undoes by a Tonelli swap and the
single-atom Liouville identity. Every fixed tuple is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopBottomPeel

open Classical MeasureTheory ProbabilityTheory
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
open RegularJointBackwardAssembly BackwardRawTopReadback Section14BackwardFixedPoint
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open Definition812OrderedCut
open scoped ENNReal

noncomputable section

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
local notation "awf" => generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true
local notation "lwf" => generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) true)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wf (Finset.univ.erase site) false)

variable {d : ℕ}

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

/-! ## Coordinate splits -/

/-- Index of the free output's complementary lines: inherited, then new. -/
def freeIndexEquiv (parentless : Parentless data site) :
    FreeOriginalComplementTop data wf S ⊕ AffectedOriginalClass hp S ≃ ComplementTopLine freePath :=
  (Equiv.sumCongr (freeAllocatedOriginalComplementEquiv data wf S) (Equiv.refl _)).trans
    (parentlessFreeLineEquiv data wf site parentless)

/-- **The free output's complementary tops split** into the inherited
original tops `u` and the new top boundaries `c`. -/
def freeComplementSplit (parentless : Parentless data site) (d : ℕ) :
    ComplementTopPhase d freePath ≃ᵐ
      (FreeOriginalComplementTop data wf S → PhasePoint d) ×
        (AffectedOriginalClass hp S → PhasePoint d) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine freePath => PhasePoint d)
    (freeIndexEquiv data wf site parentless)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : FreeOriginalComplementTop data wf S ⊕ AffectedOriginalClass hp S => PhasePoint d))

theorem measurePreserving_freeComplementSplit (parentless : Parentless data site) (d : ℕ) :
    MeasurePreserving (freeComplementSplit data wf site parentless d)
      (volume : Measure (ComplementTopPhase d freePath))
      ((volume : Measure (FreeOriginalComplementTop data wf S → PhasePoint d)).prod
        (volume : Measure (AffectedOriginalClass hp S → PhasePoint d))) := by
  have congr := (volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine freePath => PhasePoint d)
    (freeIndexEquiv data wf site parentless)).symm
  have sum := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : FreeOriginalComplementTop data wf S ⊕ AffectedOriginalClass hp S => PhasePoint d)
  exact sum.comp congr

theorem freeComplementSplit_symm_inherited (parentless : Parentless data site)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d)
    (c : AffectedOriginalClass hp S → PhasePoint d) (line : FreeOriginalComplementTop data wf S) :
    (freeComplementSplit data wf site parentless d).symm (u, c)
        (inheritedOutputComplementLine data wf S true
          (freeAllocatedOriginalComplementEquiv data wf S line)) = u line := by
  change MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine freePath => PhasePoint d)
    (freeIndexEquiv data wf site parentless)
    ((MeasurableEquiv.sumPiEquivProdPi _).symm (u, c))
    (freeIndexEquiv data wf site parentless (.inl line)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem freeComplementSplit_symm_new (parentless : Parentless data site)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d)
    (c : AffectedOriginalClass hp S → PhasePoint d) (edgeClass : AffectedOriginalClass hp S) :
    (freeComplementSplit data wf site parentless d).symm (u, c)
        (newTopLine data wf site parentless edgeClass) = c edgeClass := by
  change MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine freePath => PhasePoint d)
    (freeIndexEquiv data wf site parentless)
    ((MeasurableEquiv.sumPiEquivProdPi _).symm (u, c))
    (freeIndexEquiv data wf site parentless (.inr edgeClass)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

/-- **The original complementary tops split** into the inherited tops
allocated free `u` and the leaf's complementary tops `t`. -/
def originalComplementSplit (parentless : Parentless data site) (d : ℕ) :
    ComplementTopPhase d hp ≃ᵐ
      (FreeOriginalComplementTop data wf S → PhasePoint d) × ComplementTopPhase d fixedPath :=
  (nativeComplementTopSplit data wf S d).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine fixedPath => PhasePoint d)
        ((fixedAllocatedOriginalComplementEquiv data wf S).trans
          (parentlessFixedComplementLineEquiv data wf site parentless))))

theorem measurePreserving_originalComplementSplit (parentless : Parentless data site) (d : ℕ) :
    MeasurePreserving (originalComplementSplit data wf site parentless d)
      (volume : Measure (ComplementTopPhase d hp))
      ((volume : Measure (FreeOriginalComplementTop data wf S → PhasePoint d)).prod
        (volume : Measure (ComplementTopPhase d fixedPath))) := by
  have leaf := volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine fixedPath => PhasePoint d)
    ((fixedAllocatedOriginalComplementEquiv data wf S).trans
      (parentlessFixedComplementLineEquiv data wf site parentless))
  exact ((MeasurePreserving.id _).prod leaf).comp
    (measurePreserving_nativeComplementTopSplit data wf S d)

theorem originalComplementSplit_symm_free (parentless : Parentless data site)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (t : ComplementTopPhase d fixedPath)
    (line : FreeOriginalComplementTop data wf S) :
    (originalComplementSplit data wf site parentless d).symm (u, t) line.val = u line := by
  change (nativeComplementTopSplit data wf S d).symm
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) _).symm (u, t)) line.val = _
  exact nativeComplementTopSplit_symm_free data wf S _ _ line

theorem originalComplementSplit_symm_fixed (parentless : Parentless data site)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (t : ComplementTopPhase d fixedPath)
    (line : FixedOriginalComplementTop data wf S) :
    (originalComplementSplit data wf site parentless d).symm (u, t) line.val =
      t (inheritedOutputComplementLine data wf S false
        (fixedAllocatedOriginalComplementEquiv data wf S line)) := by
  change (nativeComplementTopSplit data wf S d).symm
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) _).symm (u, t)) line.val = _
  rw [nativeComplementTopSplit_symm_fixed data wf S _ _ line]
  change (MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine fixedPath => PhasePoint d)
    ((fixedAllocatedOriginalComplementEquiv data wf S).trans
      (parentlessFixedComplementLineEquiv data wf site parentless))).symm t line = _
  rfl

/-- The leaf has no fixed top, so its fixed-top tuple is the empty one. -/
def emptyLeafTop (parentless : Parentless data site) (noFixed : NoFixedAt data site) :
    FixedTopPhase d (OutF) :=
  fun edge => (parentless_leaf_noFixedTop data wf site parentless noFixed).elim edge

theorem fixedTop_leaf_eq (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (top : FixedTopPhase d (OutF)) : top = emptyLeafTop data wf site parentless noFixed := by
  funext edge
  exact (parentless_leaf_noFixedTop data wf site parentless noFixed).elim edge

/-- The copy phases of a leaf state, indexed by the affected classes. -/
def copyPhases (parentless : Parentless data site)
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF)) :
    AffectedOriginalClass hp S → PhasePoint d :=
  fun edgeClass => leaf.1 (copyEdge data wf site parentless edgeClass)

theorem measurable_copyPhases (parentless : Parentless data site) :
    Measurable (copyPhases (d := d) data wf site parentless) :=
  measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_fst

/-! ## Phases of the new tops and of the copies -/

/-- The original bond carried by the top boundary of a class. -/
def topBoundaryBond (parentless : Parentless data site) (edgeClass : AffectedOriginalClass hp S) :
    OriginalBond (canonicalOriginalSegment hp edgeClass.val) :=
  (originalBondOutputEquiv hp ha (canonicalOriginalSegment hp edgeClass.val)
    (canonicalOriginalSegment_isMaximal hp edgeClass.val)
    (affectedClass_atoms_nonempty hp S edgeClass) S
    (affectedClass_selected_nonempty hp S edgeClass)).symm
      (Sum.inr (Sum.inl ⟨(), parentless_anchor_positive data wf site parentless edgeClass⟩))

/-- A free-allocated whole-cut edge of the reassembled state reads the free
state. -/
theorem wholeOf_free_read
    (pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF)) (edge : (OutT).Edge) :
    (wholeOf data wf S pair).1 (generalCutOutputEdgeEquiv data wf S true edge).val = pair.1.1 edge := by
  rw [← generalCutOutputState_phase, outputState_wholeOf_true]

/-- A fixed-allocated whole-cut edge of the reassembled state reads the leaf
state. -/
theorem wholeOf_fixed_read
    (pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF)) (edge : (OutF).Edge) :
    (wholeOf data wf S pair).1 (generalCutOutputEdgeEquiv data wf S false edge).val = pair.2.1 edge := by
  rw [← generalCutOutputState_phase, outputState_wholeOf_false]

/-- The cut free state reads, at the new top of a class, the original
top-boundary bond. -/
theorem newTop_phase_of_cut (parentless : Parentless data site)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edgeClass : AffectedOriginalClass hp S) :
    (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
        (newOutputTop data wf site parentless edgeClass).val =
      state.1 (topBoundaryBond data wf site parentless edgeClass).val.val := by
  rw [generalCutOutputState_phase, newOutputTop_whole]
  change generalCutPhaseReader hp ha S d state.1
    (generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inl
      (Sum.inr (Sum.inl ⟨(), parentless_anchor_positive data wf site parentless edgeClass⟩))⟩)) = _
  rw [generalCutPhaseReader_named_nonfixed]
  rfl

/-- The cut leaf state reads, at the copy of a class, the original anchor
bond. -/
theorem copy_phase_of_cut (parentless : Parentless data site)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edgeClass : AffectedOriginalClass hp S) :
    (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1
        (copyEdge data wf site parentless edgeClass) =
      state.1 (affectedAnchorBond hp ha S edgeClass).val.val := by
  rw [generalCutOutputState_phase, copyEdge_whole]
  change generalCutPhaseReader hp ha S d state.1
    (generalCutEdgeNaming hp ha S (Sum.inr ⟨edgeClass, Sum.inr
      (parentlessCopy data wf site parentless edgeClass)⟩)) = _
  rw [generalCutPhaseReader_named_new_fixed]

/-- On the original bond diagonals the cut free state's new tops are the
cut leaf state's copy phases. -/
theorem newTop_eq_copy_of_cut (parentless : Parentless data site)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal hp S d state.1)
    (edgeClass : AffectedOriginalClass hp S) :
    (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
        (newOutputTop data wf site parentless edgeClass).val =
      copyPhases data wf site parentless
        (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)) edgeClass := by
  rw [newTop_phase_of_cut, copyPhases, copy_phase_of_cut]
  exact diagonal edgeClass _ _

/-- On every whole-cut STAR edge the reader of a recovered assignment is the
assignment itself (no agreement condition is needed on star edges). -/
theorem reader_recover_star
    (target : Definition73AllEdgePhaseConfiguration d (Whole))
    (edge : (Whole).Edge) (star : edge ∈ (Whole).starEdges) :
    generalCutPhaseReader hp ha S d (recoverOriginalPhases hp ha S d target) edge = target edge := by
  let cutStar : Definition73StarEdge (generalCutIncidence hp ha S) := ⟨edge, star⟩
  change generalCutPhaseReader hp ha S d _ cutStar.val = target cutStar.val
  rw [generalCutPhaseReader_star, recoverOriginalPhases_star, Equiv.symm_apply_apply]

/-- **In a regular free state the new top of a class carries its anchor
phase**: both are free images of original bonds of the same class. -/
theorem regular_newTop_eq_anchor (parentless : Parentless data site)
    (pA : (OutT).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (regular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (edgeClass : AffectedOriginalClass hp S) :
    free.1 (newOutputTop data wf site parentless edgeClass).val =
      free.1 (generalCutAnchorFreeStar data wf S edgeClass).val := by
  let target := (wholeOf data wf S (free, leaf)).1
  have diagonal := parentless_recovered_diagonal data wf site parentless pA epsilon free leaf regular
  have value := diagonal edgeClass (topBoundaryBond data wf site parentless edgeClass)
    (affectedAnchorBond hp ha S edgeClass)
  rw [recoverOriginalCutPair_eq_wholeOf] at value
  change recoverOriginalPhases hp ha S d target
      (topBoundaryBond data wf site parentless edgeClass).val.val =
    recoverOriginalPhases hp ha S d target (originalAnchorStar hp ha S edgeClass).val at value
  have boundary : recoverOriginalPhases hp ha S d target
      (topBoundaryBond data wf site parentless edgeClass).val.val =
        free.1 (newOutputTop data wf site parentless edgeClass).val := by
    have named := generalCutPhaseReader_named_nonfixed hp ha S d
      (recoverOriginalPhases hp ha S d target) edgeClass
      (Sum.inr (Sum.inl ⟨(), parentless_anchor_positive data wf site parentless edgeClass⟩))
    have star : topBoundaryWhole data wf site parentless edgeClass ∈ (Whole).starEdges := by
      rw [RawIncidence.mem_starEdges, topBoundaryWhole_form]
      exact Or.inr (Or.inl rfl)
    have reader := reader_recover_star data wf site target _ star
    change generalCutPhaseReader hp ha S d (recoverOriginalPhases hp ha S d target)
      (topBoundaryWhole data wf site parentless edgeClass) = _ at named
    rw [reader] at named
    refine Eq.trans named.symm ?_
    rw [← newOutputTop_whole]
    exact wholeOf_free_read data wf site (free, leaf) _
  have anchor : recoverOriginalPhases hp ha S d target (originalAnchorStar hp ha S edgeClass).val =
      free.1 (generalCutAnchorFreeStar data wf S edgeClass).val := by
    rw [recoverOriginalPhases_star, anchorWholeStar_eq_symm data wf S edgeClass,
      ← anchorFreeStar_whole_val data wf S edgeClass]
    exact wholeOf_free_read data wf site (free, leaf) _
  rw [← boundary, ← anchor]
  exact value

/-- **Definition 8.12 agreement from the copy phases.** If a regular free
state's new tops carry the leaf state's copy phases, the reassembled
whole-cut state has every new copy equal to its anchor. -/
theorem parentless_newFixedCopiesAgree (parentless : Parentless data site)
    (pA : (OutT).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (regular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (copies : ∀ edgeClass, free.1 (newOutputTop data wf site parentless edgeClass).val =
      copyPhases data wf site parentless leaf edgeClass) :
    NewFixedCopiesAgree hp ha S d (wholeOf data wf S (free, leaf)).1 := by
  intro edgeClass copy
  rw [parentlessCopy_unique data wf site parentless edgeClass copy,
    anchorWholeStar_eq_symm data wf S edgeClass, ← anchorFreeStar_whole_val data wf S edgeClass,
    wholeOf_free_read]
  rw [← regular_newTop_eq_anchor data wf site parentless pA epsilon free leaf regular edgeClass,
    copies edgeClass, copyPhases, generalCutFixedEdgeEquiv_symm_new_val]
  change (wholeOf data wf S (free, leaf)).1 (copyWhole data wf site parentless edgeClass) = _
  rw [← copyEdge_whole data wf site parentless edgeClass, wholeOf_fixed_read]

/-- **Reverse correspondence.** A regular free state and a regular leaf state
whose new copies agree with their anchors recover a regular original state,
whose cut reading is exactly the reassembled whole-cut state. -/
theorem parentless_recovered_regular_of_agree (parentless : Parentless data site)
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
  have diagonal := parentless_recovered_diagonal data wf site parentless pA epsilon free leaf
    freeRegular
  refine ⟨fun atom => ?_, read⟩
  have iff := originalState_regular_iff_of_diagonal data wf S presentations epsilon _ diagonal atom
  rw [read] at iff
  exact iff.mp (wholeRegular atom)

/-! ## Top boundaries through the parentless cut -/

/-- The cut outputs' complementary tops of an original state with the
original complementary tops `split⁻¹(u, t)`. -/
theorem parentlessComplement_of_cut (parentless : Parentless data site)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (t : ComplementTopPhase d fixedPath)
    (complement : ∀ line : ComplementTopLine hp,
      state.1 (wf.linePathWellFormed.lineEnds.topEndOf line.1).1 =
        (originalComplementSplit data wf site parentless d).symm (u, t) line) :
    (∀ line : FreeOriginalComplementTop data wf S,
      (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
        ((freePath).lineEnds.topEndOf (inheritedOutputComplementLine data wf S true
          (freeAllocatedOriginalComplementEquiv data wf S line)).1).1 = u line) ∧
    ∀ line : ComplementTopLine fixedPath,
      (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1
        ((fixedPath).lineEnds.topEndOf line.1).1 = t line := by
  constructor
  · intro line
    rw [inheritedOutputComplementLine_top, outputState_inheritedTop data wf S true,
      cutState_topEmbedding data wf S]
    exact (complement line.val).trans
      (originalComplementSplit_symm_free data wf site parentless u t line)
  · intro line
    obtain ⟨source, rfl⟩ :=
      ((fixedAllocatedOriginalComplementEquiv data wf S).trans
        (parentlessFixedComplementLineEquiv data wf site parentless)).surjective line
    change (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1
        ((fixedPath).lineEnds.topEndOf (inheritedOutputComplementLine data wf S false
          (fixedAllocatedOriginalComplementEquiv data wf S source)).1).1 =
      t (inheritedOutputComplementLine data wf S false
          (fixedAllocatedOriginalComplementEquiv data wf S source))
    rw [inheritedOutputComplementLine_top, outputState_inheritedTop data wf S false,
      cutState_topEmbedding data wf S]
    exact (complement source.val).trans
      (originalComplementSplit_symm_fixed data wf site parentless u t source)

/-- Conversely the outputs' complementary tops determine the original ones. -/
theorem parentlessComplement_of_outputs (parentless : Parentless data site)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (t : ComplementTopPhase d fixedPath)
    (freeComplement : ∀ line : FreeOriginalComplementTop data wf S,
      (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
        ((freePath).lineEnds.topEndOf (inheritedOutputComplementLine data wf S true
          (freeAllocatedOriginalComplementEquiv data wf S line)).1).1 = u line)
    (leafComplement : ∀ line : ComplementTopLine fixedPath,
      (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)).1
        ((fixedPath).lineEnds.topEndOf line.1).1 = t line) :
    ∀ line : ComplementTopLine hp, state.1 (wf.linePathWellFormed.lineEnds.topEndOf line.1).1 =
      (originalComplementSplit data wf site parentless d).symm (u, t) line := by
  intro line
  by_cases free : OriginalComplementTopFree data wf S line
  · let source : FreeOriginalComplementTop data wf S := ⟨line, free⟩
    have value := freeComplement source
    rw [inheritedOutputComplementLine_top, outputState_inheritedTop data wf S true,
      cutState_topEmbedding data wf S] at value
    rw [originalComplementSplit_symm_free data wf site parentless u t source]
    exact value
  · let source : FixedOriginalComplementTop data wf S := ⟨line, free⟩
    have value := leafComplement (inheritedOutputComplementLine data wf S false
      (fixedAllocatedOriginalComplementEquiv data wf S source))
    rw [inheritedOutputComplementLine_top, outputState_inheritedTop data wf S false,
      cutState_topEmbedding data wf S] at value
    rw [originalComplementSplit_symm_fixed data wf site parentless u t source]
    exact value

/-- A free state has the top boundary `(inheritedFixed, split⁻¹(u, c))`
exactly when its fixed tops, inherited complementary tops and new tops are
`inheritedFixed`, `u` and `c`. -/
theorem freeTop_iff (parentless : Parentless data site)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d)
    (c : AffectedOriginalClass hp S → PhasePoint d)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT)) :
    originalTopReader freePath free =
        (topSplit freePath).symm ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
          (freeComplementSplit data wf site parentless d).symm (u, c)) ↔
      fixedTopReader free = (fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩) ∧
        (∀ line : FreeOriginalComplementTop data wf S,
          free.1 ((freePath).lineEnds.topEndOf (inheritedOutputComplementLine data wf S true
            (freeAllocatedOriginalComplementEquiv data wf S line)).1).1 = u line) ∧
        ∀ edgeClass, free.1 (newOutputTop data wf site parentless edgeClass).val = c edgeClass := by
  rw [originalTopReader_eq_topSplit_symm_iff]
  constructor
  · rintro ⟨fixedRead, complement⟩
    refine ⟨fixedRead, fun line => ?_, fun edgeClass => ?_⟩
    · exact (complement _).trans (freeComplementSplit_symm_inherited data wf site parentless u c line)
    · have value := complement (newTopLine data wf site parentless edgeClass)
      rw [newTopLine_top, freeComplementSplit_symm_new] at value
      exact value
  · rintro ⟨fixedRead, inherited, new⟩
    refine ⟨fixedRead, fun line => ?_⟩
    obtain ⟨index, rfl⟩ := (freeIndexEquiv data wf site parentless).surjective line
    rcases index with source | edgeClass
    · change free.1 ((freePath).lineEnds.topEndOf (inheritedOutputComplementLine data wf S true
          (freeAllocatedOriginalComplementEquiv data wf S source)).1).1 = _
      rw [inherited source]
      exact (freeComplementSplit_symm_inherited data wf site parentless u c source).symm
    · change free.1 ((freePath).lineEnds.topEndOf (newTopLine data wf site parentless edgeClass).1).1 = _
      rw [newTopLine_top, new edgeClass]
      exact (freeComplementSplit_symm_new data wf site parentless u c edgeClass).symm

/-- A leaf state has the top boundary `(∅, t)` exactly when its
complementary tops are `t`. -/
theorem leafTop_iff (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (t : ComplementTopPhase d fixedPath)
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF)) :
    originalTopReader fixedPath leaf =
        (topSplit fixedPath).symm (emptyLeafTop data wf site parentless noFixed, t) ↔
      ∀ line : ComplementTopLine fixedPath, leaf.1 ((fixedPath).lineEnds.topEndOf line.1).1 = t line := by
  rw [originalTopReader_eq_topSplit_symm_iff]
  constructor
  · rintro ⟨_, complement⟩
    exact complement
  · intro complement
    exact ⟨fixedTop_leaf_eq data wf site parentless noFixed _, complement⟩

/-- **Top transfer.** An original state has the top boundary
`(fixed, split⁻¹(u, t))` exactly when its leaf has the top boundary `(∅, t)`
and its free output has the top boundary `(inheritedFixed, split⁻¹(u, c))`
with `c` its own new-top phases. -/
theorem parentlessTopTransfer (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (fixedAreTop : FixedEndsAreTop data)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (t : ComplementTopPhase d fixedPath)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    originalTopReader hp state =
        (topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
          (originalComplementSplit data wf site parentless d).symm (u, t)) ↔
      originalTopReader fixedPath
          (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)) =
          (topSplit fixedPath).symm (emptyLeafTop data wf site parentless noFixed, t) ∧
        originalTopReader freePath
          (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)) =
          (topSplit freePath).symm
            ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
              (freeComplementSplit data wf site parentless d).symm (u, fun edgeClass =>
                (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
                  (newOutputTop data wf site parentless edgeClass).val)) := by
  rw [originalTopReader_eq_topSplit_symm_iff, leafTop_iff data wf site parentless noFixed,
    freeTop_iff data wf site parentless]
  constructor
  · rintro ⟨fixedRead, complement⟩
    obtain ⟨freeComplement, leafComplement⟩ :=
      parentlessComplement_of_cut data wf site parentless state u t complement
    exact ⟨leafComplement, freeFixedTop_of_cut data wf site fixedAreTop fixed state fixedRead,
      freeComplement, fun _ => rfl⟩
  · rintro ⟨leafComplement, freeFixed, freeComplement, _⟩
    refine ⟨fixedTop_of_outputs data wf site fixed state freeFixed ?_,
      parentlessComplement_of_outputs data wf site parentless state u t freeComplement
        leafComplement⟩
    funext edge
    exact (parentless_leaf_noFixedTop data wf site parentless noFixed).elim edge

/-! ## The backward law at every top configuration -/

/-- Measurable parameter integration against a comapped s-finite kernel. -/
private theorem measurable_parameter_lintegral'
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

/-- The free output's top configuration read from a leaf state. -/
def freeTopOfLeaf (parentless : Parentless data site)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d)
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF)) :
    Definition73LinePhaseConfiguration d (OutT) :=
  (topSplit freePath).symm ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
    (freeComplementSplit data wf site parentless d).symm (u, copyPhases data wf site parentless leaf))

theorem measurable_freeTopOfLeaf (parentless : Parentless data site)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) :
    Measurable (freeTopOfLeaf data wf site parentless fixed u) :=
  (topSplit freePath).symm.measurable.comp (measurable_const.prodMk
    ((freeComplementSplit data wf site parentless d).symm.measurable.comp
      (measurable_const.prodMk (measurable_copyPhases data wf site parentless))))

/-- **The parentless fixed cut at every top configuration.** The original
backward law at `(fixed, split⁻¹(u, t))` is the LEAF's backward law at
`(∅, t)`, followed by the free output's backward law at
`(inheritedFixed fixed, split⁻¹(u, copy phases of the SAME leaf state))`,
with the complete original state recovered before `Q`. -/
theorem bottomPeelFiber (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (fixedAreTop : FixedEndsAreTop data) {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (t : ComplementTopPhase d fixedPath)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂backwardRegularStateKernel (canonicalSchedule wf) hp
        (canonicalFamily wf) epsilon
        ((topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
          (originalComplementSplit data wf site parentless d).symm (u, t)))) =
      ∫⁻ leaf, ∫⁻ free, Q (recoverOriginalCutPair data wf S d (free, leaf))
          ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf)
            epsilon (freeTopOfLeaf data wf site parentless fixed u leaf)
        ∂backwardRegularStateKernel (canonicalSchedule lwf) fixedPath (canonicalFamily lwf)
          epsilon ((topSplit fixedPath).symm (emptyLeafTop data wf site parentless noFixed, t)) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule awf) freePath
    (canonicalFamily awf) epsilon
  have hInner : ∀ leaf : Definition73AllEdgeRealAssociatedVariables d (OutF),
      Measurable (fun free => Q (recoverOriginalCutPair data wf S d (free, leaf))) :=
    fun leaf => hQ.comp ((measurable_recoverOriginalCutPair data wf S d).comp
      (measurable_id.prodMk measurable_const))
  have hOuter : Measurable (fun leaf : Definition73AllEdgeRealAssociatedVariables d (OutF) =>
      ∫⁻ free, Q (recoverOriginalCutPair data wf S d (free, leaf))
        ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf)
          epsilon (freeTopOfLeaf data wf site parentless fixed u leaf)) :=
    measurable_parameter_lintegral' _ _ (measurable_freeTopOfLeaf data wf site parentless fixed u)
      (hQ.comp ((measurable_recoverOriginalCutPair data wf S d).comp
        (measurable_snd.prodMk measurable_fst)))
  by_cases originalExists : ∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      originalTopReader hp state =
          (topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
            (originalComplementSplit data wf site parentless d).symm (u, t)) ∧
        ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, htop, hregular⟩ := originalExists
    obtain ⟨leafTop, freeTop⟩ :=
      (parentlessTopTransfer data wf site parentless noFixed fixedAreTop fixed u t state).mp htop
    obtain ⟨freeRegular, leafRegular⟩ := cut_outputs_regular data wf S (canonicalFamily wf)
      (canonicalFamily awf) (canonicalFamily lwf) epsilon state hregular
    have diagonal := originalAffectedBondDiagonal_of_regularContact hp S d (canonicalFamily wf)
      epsilon state hregular
    have newTops : (fun edgeClass =>
        (generalCutOutputState data wf S true (generalCutOriginalState hp ha S state)).1
          (newOutputTop data wf site parentless edgeClass).val) =
        copyPhases data wf site parentless
          (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)) := by
      funext edgeClass
      exact newTop_eq_copy_of_cut data wf site parentless state diagonal edgeClass
    rw [newTops] at freeTop
    rw [← htop, backwardRegularStateKernel_at_contact_state (canonicalSchedule wf) hp
        (canonicalFamily wf) he state hregular,
      lintegral_dirac' _ hQ, ← leafTop,
      backwardRegularStateKernel_at_contact_state (canonicalSchedule lwf) fixedPath
        (canonicalFamily lwf) he _ leafRegular,
      lintegral_dirac' _ hOuter]
    change Q state = ∫⁻ free, _ ∂backwardRegularStateKernel (canonicalSchedule awf) freePath
      (canonicalFamily awf) epsilon ((topSplit freePath).symm
        ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
          (freeComplementSplit data wf site parentless d).symm (u, copyPhases data wf site parentless
            (generalCutOutputState data wf S false (generalCutOriginalState hp ha S state)))))
    rw [← freeTop, backwardRegularStateKernel_at_contact_state (canonicalSchedule awf) freePath
        (canonicalFamily awf) he _ freeRegular,
      lintegral_dirac' _ (hInner _)]
    exact congrArg Q (recoverOriginalCutPair_read data wf S d state).symm
  · rw [backwardRegularStateKernel_eq_zero_of_no_contact (canonicalSchedule wf) hp
      (canonicalFamily wf) he _ originalExists, lintegral_zero_measure]
    by_cases leafExists : ∃ leaf : Definition73AllEdgeRealAssociatedVariables d (OutF),
        originalTopReader fixedPath leaf =
            (topSplit fixedPath).symm (emptyLeafTop data wf site parentless noFixed, t) ∧
          ∀ atom, leaf ∈ (canonicalFamily lwf atom).definition73RegularContactStateSet epsilon
    · obtain ⟨leaf, leafTop, leafRegular⟩ := leafExists
      rw [← leafTop, backwardRegularStateKernel_at_contact_state (canonicalSchedule lwf) fixedPath
          (canonicalFamily lwf) he leaf leafRegular,
        lintegral_dirac' _ hOuter]
      by_cases freeExists : ∃ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
          originalTopReader freePath free = freeTopOfLeaf data wf site parentless fixed u leaf ∧
            ∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon
      · exfalso
        obtain ⟨free, freeTop, freeRegular⟩ := freeExists
        obtain ⟨freeFixed, freeInherited, freeNew⟩ :=
          (freeTop_iff data wf site parentless fixed u _ free).mp freeTop
        have agree := parentless_newFixedCopiesAgree data wf site parentless (canonicalFamily awf)
          epsilon free leaf freeRegular freeNew
        obtain ⟨regular, read⟩ := parentless_recovered_regular_of_agree data wf site parentless
          (canonicalFamily wf) (canonicalFamily awf) (canonicalFamily lwf) epsilon free leaf
          freeRegular leafRegular agree
        apply originalExists
        refine ⟨recoverOriginalCutPair data wf S d (free, leaf), ?_, regular⟩
        apply (parentlessTopTransfer data wf site parentless noFixed fixedAreTop fixed u t _).mpr
        rw [read, outputState_wholeOf_true, outputState_wholeOf_false]
        refine ⟨leafTop, ?_⟩
        have newTops : (fun edgeClass => free.1 (newOutputTop data wf site parentless edgeClass).val) =
            copyPhases data wf site parentless leaf := funext freeNew
        rw [newTops]
        exact freeTop
      · rw [backwardRegularStateKernel_eq_zero_of_no_contact (canonicalSchedule awf) freePath
          (canonicalFamily awf) he _ freeExists, lintegral_zero_measure]
    · rw [backwardRegularStateKernel_eq_zero_of_no_contact (canonicalSchedule lwf) fixedPath
        (canonicalFamily lwf) he _ leafExists, lintegral_zero_measure]

end Site

end

end Boltzmann.Molecule.Section14FixedTopBottomPeel
