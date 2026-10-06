module

public import Boltzmann.Molecule.Section14FixedTopBottomPeelFiber

/-!
# The bottom-sided fixed-leaf step law of a fixed-top source

Locked arXiv:2408.07818v3, Proposition 8.14, Definition 8.16/(8.7) and
Proposition 8.18 (printed pp. 72--74), for sources whose fixed ends are all
top ends (the Section 14 root convention, printed p. 169), cut at a
PARENTLESS site without an original fixed end. The leaf's copied ends are
bottom ends, so its native law is the retained fixed-BOTTOM (forward) law.

`bottomPeel_law`: at EVERY fixed tuple, the free output's native top law at
its inherited fixed input, followed by the leaf's native bottom law at the
copied boundary of the SAME free state, with recovery, is the source's
native top law. Proof:
1. split the free output's complementary tops into inherited `u` and new
   tops `c` (`freeComplementSplit`); on the support of the free backward law
   the copied boundary is `c` (`regular_newTop_eq_anchor`);
2. Tonelli swap of the free backward law and the leaf's bottom law;
3. on the support of the leaf's bottom law its copy phases are `c`, so the
   free output reads them from the leaf state;
4. the leaf's native bottom and top disintegrations of the SAME regular
   joint law (`lintegral_joint_eq_retainedFixedBottom`,
   `lintegral_joint_eq_retainedFixedTop`; the leaf has no fixed top);
5. `bottomPeelFiber` and the original complementary split.

Not claimed: a leaf with fixed ends on both sides, any estimate.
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
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutFixedData
open RawIncidence.OvSegment.GeneralCutPhaseEmbedding
open GeneralCutRawStateRecovery ActualNativeFreeSpine
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration TerminalCutTopCoordinates
open TerminalOutputComplementTop TerminalOutputTopVolume
open RegularJointBackwardAssembly BackwardRawTopReadback FixedTopContactSupport
open Section14BackwardFixedPoint
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open scoped ENNReal

noncomputable section

section Site

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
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

private instance phaseVolume_sigmaFinite' : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance piVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Measurable parameter integration against a comapped s-finite kernel. -/
private theorem measurable_parameter_lintegral''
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

/-- The copy phases as the leaf's fixed-bottom tuple. -/
def copyBottomEquiv (parentless : Parentless data site) (noFixed : NoFixedAt data site) (d : ℕ) :
    (AffectedOriginalClass hp S → PhasePoint d) ≃ᵐ FixedBottomPhase d (OutF) :=
  MeasurableEquiv.piCongrLeft (fun _ : FixedBottomEdge (OutF) => PhasePoint d)
    (parentlessCopyEquiv data wf site parentless noFixed)

theorem measurePreserving_copyBottomEquiv (parentless : Parentless data site)
    (noFixed : NoFixedAt data site) (d : ℕ) :
    MeasurePreserving (copyBottomEquiv data wf site parentless noFixed d) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : FixedBottomEdge (OutF) => PhasePoint d)
    (parentlessCopyEquiv data wf site parentless noFixed)

theorem copyBottomEquiv_apply (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (c : AffectedOriginalClass hp S → PhasePoint d) (edgeClass : AffectedOriginalClass hp S) :
    copyBottomEquiv data wf site parentless noFixed d c
        (parentlessCopyEquiv data wf site parentless noFixed edgeClass) = c edgeClass :=
  MeasurableEquiv.piCongrLeft_apply_apply _ _ _

/-- A leaf state with fixed bottoms `copyBottomEquiv c` has copy phases `c`. -/
theorem copyPhases_of_fixedBottom (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (c : AffectedOriginalClass hp S → PhasePoint d)
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (read : fixedBottomReader leaf = copyBottomEquiv data wf site parentless noFixed d c) :
    copyPhases data wf site parentless leaf = c := by
  funext edgeClass
  have value := congrFun read (parentlessCopyEquiv data wf site parentless noFixed edgeClass)
  rw [copyBottomEquiv_apply] at value
  exact value

/-- On a regular free state with new tops `c`, the copied boundary restricted
to the leaf's fixed bottoms is `copyBottomEquiv c`. -/
theorem copiedBottom_of_newTops (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (pA : (OutT).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (c : AffectedOriginalClass hp S → PhasePoint d)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT))
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF))
    (regular : ∀ atom, free ∈ (pA atom).definition73RegularContactStateSet epsilon)
    (newTops : ∀ edgeClass, free.1 (newOutputTop data wf site parentless edgeClass).val = c edgeClass) :
    (fun edge : FixedBottomEdge (OutF) =>
      copiedBoundaryAt data wf S d fixed free ⟨edge.1.val, edge.property⟩) =
      copyBottomEquiv data wf site parentless noFixed d c := by
  funext edge
  obtain ⟨edgeClass, rfl⟩ := (parentlessCopyEquiv data wf site parentless noFixed).surjective edge
  rw [copyBottomEquiv_apply]
  change copiedBoundaryAt data wf S d fixed free
    ⟨copyEdge data wf site parentless edgeClass, copyEdge_fixed data wf site parentless edgeClass⟩ = _
  rw [copiedBoundaryAt_new data wf S fixed free _ edgeClass
      (parentlessCopy data wf site parentless edgeClass)
      (copyEdge_fixedEquiv data wf site parentless edgeClass),
    ← regular_newTop_eq_anchor data wf site parentless pA epsilon free leaf regular edgeClass]
  exact newTops edgeClass

/-- The leaf's native bottom law at a fixed tuple is the raw retained bottom
kernel at its fixed bottoms. -/
theorem fixedSideKernel_bottom_eq (target : MoleculeData) (twf : target.WellFormed)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
    fixedSideKernel target twf presentations .bottom d epsilon fixed =
      retainedFixedBottomKernel (canonicalSchedule twf) presentations epsilon
        (fun edge => fixed ⟨edge.1.val, edge.property⟩) := rfl

/-- The bottom disintegration file enumerates the fixed bottoms through
`Fintype.ofFinite`; the native volume is the same. -/
theorem volume_fixedBottomPhase_ofFinite (M : RawIncidence) :
    (letI : Fintype (FixedBottomEdge M) := Fintype.ofFinite _;
      (volume : Measure (FixedBottomPhase d M))) = (volume : Measure (FixedBottomPhase d M)) := by
  have same : Fintype.ofFinite (FixedBottomEdge M) = (inferInstance : Fintype (FixedBottomEdge M)) :=
    Subsingleton.elim _ _
  exact congrArg (fun enumeration : Fintype (FixedBottomEdge M) =>
    (show Measure (FixedBottomPhase d M) from
      @volume (FixedBottomPhase d M)
        (@MeasureSpace.pi (FixedBottomEdge M) enumeration (fun _ => PhasePoint d)
          (fun _ => inferInstance)))) same

/-! ## The two inner integrals -/

/-- The leaf integral at the copied boundary of a free state. -/
def copiedLeafIntegral (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT)) : ℝ≥0∞ :=
  ∫⁻ leaf, Q (recoverOriginalCutPair data wf S d (free, leaf))
    ∂retainedFixedBottomKernel (canonicalSchedule lwf) (canonicalFamily lwf) epsilon
      (fun edge : FixedBottomEdge (OutF) =>
        copiedBoundaryAt data wf S d fixed free ⟨edge.1.val, edge.property⟩)

theorem measurable_copiedLeafIntegral (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (copiedLeafIntegral data wf site epsilon fixed Q) := by
  letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) (canonicalSchedule lwf)
    (canonicalFamily lwf) epsilon
  have hBottomInput : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d (OutT) =>
      fun edge : FixedBottomEdge (OutF) =>
        copiedBoundaryAt data wf S d fixed free ⟨edge.1.val, edge.property⟩) :=
    measurable_pi_lambda _ fun edge =>
      (measurable_pi_apply _).comp (measurable_copiedBoundaryAt data wf S fixed)
  exact measurable_parameter_lintegral'' _ _ hBottomInput
    (hQ.comp (measurable_recoverOriginalCutPair data wf S d))

/-- The free integral at the copy phases of a leaf state. -/
def leafFreeIntegral (parentless : Parentless data site) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d)
    (leaf : Definition73AllEdgeRealAssociatedVariables d (OutF)) : ℝ≥0∞ :=
  ∫⁻ free, Q (recoverOriginalCutPair data wf S d (free, leaf))
    ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
      (freeTopOfLeaf data wf site parentless fixed u leaf)

theorem measurable_leafFreeIntegral (parentless : Parentless data site) (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) :
    Measurable (leafFreeIntegral data wf site parentless epsilon fixed Q u) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule awf) freePath
    (canonicalFamily awf) epsilon
  exact measurable_parameter_lintegral'' _ _
    (measurable_freeTopOfLeaf data wf site parentless fixed u)
    (hQ.comp ((measurable_recoverOriginalCutPair data wf S d).comp
      (measurable_snd.prodMk measurable_fst)))

/-! ## The four steps -/

/-- Step 1: the step integral through the free output's complementary split. -/
theorem bottomPeel_step1 (parentless : Parentless data site) {epsilon : ℝ}
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂topStepKernel data wf S d
        (fixedSideKernel (generalCutOutputData data wf S true) awf (canonicalFamily awf) .top d epsilon)
        (fixedSideKernel (generalCutOutputData data wf S false) lwf (canonicalFamily lwf) .bottom d
          epsilon) fixed) =
      ∫⁻ u, ∫⁻ c, ∫⁻ free, copiedLeafIntegral data wf site epsilon fixed Q free
        ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
          ((topSplit freePath).symm
            ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
              (freeComplementSplit data wf site parentless d).symm (u, c))) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule awf) freePath
    (canonicalFamily awf) epsilon
  have hG := measurable_copiedLeafIntegral data wf site epsilon fixed hQ
  rw [lintegral_topStepKernel data wf S d _ _ fixed hQ, fixedSideKernel_top_eq]
  change (∫⁻ free, copiedLeafIntegral data wf site epsilon fixed Q free
      ∂retainedFixedTopKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
        (fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩)) = _
  rw [lintegral_retainedFixedTopKernel _ _ _ _ _ hG]
  have hOuter : Measurable (fun other : ComplementTopPhase d freePath =>
      ∫⁻ free, copiedLeafIntegral data wf site epsilon fixed Q free
        ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
          ((topSplit freePath).symm
            ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩), other))) :=
    hG.lintegral_kernel.comp ((topSplit freePath).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  have transported := ((measurePreserving_freeComplementSplit data wf site parentless d).symm
    (freeComplementSplit data wf site parentless d)).lintegral_comp hOuter
  rw [← transported]
  exact lintegral_prod _
    (hOuter.comp (freeComplementSplit data wf site parentless d).symm.measurable).aemeasurable

/-- Step 2: on the free backward support the copied boundary is `copy c`;
Tonelli; on the leaf's bottom support its copy phases are `c`. -/
theorem bottomPeel_step2 (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d)
    (c : AffectedOriginalClass hp S → PhasePoint d) :
    (∫⁻ free, copiedLeafIntegral data wf site epsilon fixed Q free
        ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
          ((topSplit freePath).symm
            ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
              (freeComplementSplit data wf site parentless d).symm (u, c)))) =
      ∫⁻ leaf, leafFreeIntegral data wf site parentless epsilon fixed Q u leaf
        ∂retainedFixedBottomKernel (canonicalSchedule lwf) (canonicalFamily lwf) epsilon
          (copyBottomEquiv data wf site parentless noFixed d c) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule awf) freePath
    (canonicalFamily awf) epsilon
  letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) (canonicalSchedule lwf)
    (canonicalFamily lwf) epsilon
  have hRecover : Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF) =>
        Q (recoverOriginalCutPair data wf S d pair)) :=
    hQ.comp (measurable_recoverOriginalCutPair data wf S d)
  have support : ∀ᵐ free ∂backwardRegularStateKernel (canonicalSchedule awf) freePath
      (canonicalFamily awf) epsilon ((topSplit freePath).symm
        ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
          (freeComplementSplit data wf site parentless d).symm (u, c))),
      (fun edge : FixedBottomEdge (OutF) =>
        copiedBoundaryAt data wf S d fixed free ⟨edge.1.val, edge.property⟩) =
        copyBottomEquiv data wf site parentless noFixed d c := by
    filter_upwards [backwardRegularStateKernel_ae_originalTop (canonicalSchedule awf) freePath
        (canonicalFamily awf) epsilon _,
      backwardRegularStateKernel_ae_contact (canonicalSchedule awf) freePath
        (canonicalFamily awf) he _]
      with free readTop regular
    obtain ⟨_, _, newTops⟩ := (freeTop_iff data wf site parentless fixed u c free).mp readTop
    exact copiedBottom_of_newTops data wf site parentless noFixed (canonicalFamily awf) epsilon
      fixed c free (fun _ => 0, fun _ => 0) regular newTops
  calc
    _ = ∫⁻ free, ∫⁻ leaf, Q (recoverOriginalCutPair data wf S d (free, leaf))
          ∂retainedFixedBottomKernel (canonicalSchedule lwf) (canonicalFamily lwf) epsilon
            (copyBottomEquiv data wf site parentless noFixed d c)
          ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf)
            epsilon ((topSplit freePath).symm
              ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
                (freeComplementSplit data wf site parentless d).symm (u, c))) := by
      apply lintegral_congr_ae
      filter_upwards [support] with free same
      unfold copiedLeafIntegral
      rw [same]
    _ = ∫⁻ leaf, ∫⁻ free, Q (recoverOriginalCutPair data wf S d (free, leaf))
          ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf)
            epsilon ((topSplit freePath).symm
              ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
                (freeComplementSplit data wf site parentless d).symm (u, c)))
          ∂retainedFixedBottomKernel (canonicalSchedule lwf) (canonicalFamily lwf) epsilon
            (copyBottomEquiv data wf site parentless noFixed d c) :=
      lintegral_lintegral_swap hRecover.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [retainedFixedBottomKernel_ae_readback (canonicalSchedule lwf) fixedPath
        (canonicalFamily lwf) epsilon (copyBottomEquiv data wf site parentless noFixed d c)]
        with leaf read
      have phases := copyPhases_of_fixedBottom data wf site parentless noFixed c leaf read
      unfold leafFreeIntegral freeTopOfLeaf
      rw [phases]

/-- Step 3: the copy phases become the leaf's fixed bottoms, and the leaf's
native bottom and top disintegrations of the SAME regular joint law agree
(single-atom Liouville). The leaf has no fixed top. -/
theorem bottomPeel_step3 (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) :
    (∫⁻ c, ∫⁻ leaf, leafFreeIntegral data wf site parentless epsilon fixed Q u leaf
        ∂retainedFixedBottomKernel (canonicalSchedule lwf) (canonicalFamily lwf) epsilon
          (copyBottomEquiv data wf site parentless noFixed d c)) =
      ∫⁻ t, ∫⁻ leaf, leafFreeIntegral data wf site parentless epsilon fixed Q u leaf
        ∂backwardRegularStateKernel (canonicalSchedule lwf) fixedPath (canonicalFamily lwf) epsilon
          ((topSplit fixedPath).symm (emptyLeafTop data wf site parentless noFixed, t)) := by
  letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) (canonicalSchedule lwf)
    (canonicalFamily lwf) epsilon
  letI := isSFiniteKernel_retainedFixedTopKernel (d := d) (canonicalSchedule lwf) fixedPath
    (canonicalFamily lwf) epsilon
  have hH := measurable_leafFreeIntegral data wf site parentless epsilon fixed hQ u
  have hBottom : Measurable (fun bottom : FixedBottomPhase d (OutF) =>
      ∫⁻ leaf, leafFreeIntegral data wf site parentless epsilon fixed Q u leaf
        ∂retainedFixedBottomKernel (canonicalSchedule lwf) (canonicalFamily lwf) epsilon bottom) :=
    hH.lintegral_kernel
  have joint := lintegral_joint_eq_retainedFixedBottom (canonicalSchedule lwf) (canonicalFamily lwf)
    epsilon hH
  rw [volume_fixedBottomPhase_ofFinite] at joint
  rw [(measurePreserving_copyBottomEquiv data wf site parentless noFixed d).lintegral_comp hBottom,
    ← joint, lintegral_joint_eq_retainedFixedTop (canonicalSchedule lwf) fixedPath (canonicalFamily lwf)
      hd he hH]
  haveI : IsEmpty (FixedTopEdge (OutF)) := parentless_leaf_noFixedTop data wf site parentless noFixed
  have volumeTop : (volume : Measure (FixedTopPhase d (OutF))) =
      Measure.dirac (emptyLeafTop data wf site parentless noFixed) := by
    rw [volume_pi]
    exact Measure.pi_of_empty _ _
  rw [volumeTop, lintegral_dirac' _ hH.lintegral_kernel,
    lintegral_retainedFixedTopKernel _ _ _ _ _ hH]

/-- Step 4: the fiber identity and the original complementary split. -/
theorem bottomPeel_step4 (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (fixedAreTop : FixedEndsAreTop data) {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ u, ∫⁻ t, ∫⁻ leaf, leafFreeIntegral data wf site parentless epsilon fixed Q u leaf
        ∂backwardRegularStateKernel (canonicalSchedule lwf) fixedPath (canonicalFamily lwf) epsilon
          ((topSplit fixedPath).symm (emptyLeafTop data wf site parentless noFixed, t))) =
      ∫⁻ state, Q state ∂fixedSideKernel data wf (canonicalFamily wf) .top d epsilon fixed := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule wf) hp
    (canonicalFamily wf) epsilon
  rw [fixedSideKernel_top_eq, lintegral_retainedFixedTopKernel _ _ _ _ _ hQ]
  have hOriginal : Measurable (fun other : ComplementTopPhase d hp =>
      ∫⁻ state, Q state ∂backwardRegularStateKernel (canonicalSchedule wf) hp (canonicalFamily wf)
        epsilon ((topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩), other))) :=
    hQ.lintegral_kernel.comp ((topSplit hp).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  have transported := ((measurePreserving_originalComplementSplit data wf site parentless d).symm
    (originalComplementSplit data wf site parentless d)).lintegral_comp hOriginal
  have product := lintegral_prod
    (μ := (volume : Measure (FreeOriginalComplementTop data wf S → PhasePoint d)))
    (ν := (volume : Measure (ComplementTopPhase d fixedPath))) _
    (hOriginal.comp (originalComplementSplit data wf site parentless d).symm.measurable).aemeasurable
  rw [← transported]
  refine Eq.trans ?_ product.symm
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro t
  exact (bottomPeelFiber data wf site parentless noFixed fixedAreTop he fixed u t hQ).symm

/-- **The bottom-sided fixed-leaf step at EVERY fixed tuple.** For a
fixed-top source and a parentless site carrying no original fixed end, the
free output's native top law at its inherited fixed input, followed by the
leaf's native BOTTOM law at the copied boundary of the SAME free state, with
recovery, is the source's native top law. -/
theorem bottomPeel_law (parentless : Parentless data site) (noFixed : NoFixedAt data site)
    (fixedAreTop : FixedEndsAreTop data) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    topStepKernel data wf S d
        (fixedSideKernel (generalCutOutputData data wf S true) awf (canonicalFamily awf) .top d epsilon)
        (fixedSideKernel (generalCutOutputData data wf S false) lwf (canonicalFamily lwf) .bottom d
          epsilon) fixed =
      fixedSideKernel data wf (canonicalFamily wf) .top d epsilon fixed := by
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [bottomPeel_step1 data wf site parentless fixed hQ]
  calc
    _ = ∫⁻ u, ∫⁻ c, ∫⁻ leaf, leafFreeIntegral data wf site parentless epsilon fixed Q u leaf
          ∂retainedFixedBottomKernel (canonicalSchedule lwf) (canonicalFamily lwf) epsilon
            (copyBottomEquiv data wf site parentless noFixed d c) := by
      apply lintegral_congr
      intro u
      apply lintegral_congr
      intro c
      exact bottomPeel_step2 data wf site parentless noFixed he fixed hQ u c
    _ = ∫⁻ u, ∫⁻ t, ∫⁻ leaf, leafFreeIntegral data wf site parentless epsilon fixed Q u leaf
          ∂backwardRegularStateKernel (canonicalSchedule lwf) fixedPath (canonicalFamily lwf) epsilon
            ((topSplit fixedPath).symm (emptyLeafTop data wf site parentless noFixed, t)) := by
      apply lintegral_congr
      intro u
      exact bottomPeel_step3 data wf site parentless noFixed hd he fixed hQ u
    _ = _ := bottomPeel_step4 data wf site parentless noFixed fixedAreTop he fixed hQ

end Site

end

end Boltzmann.Molecule.Section14FixedTopBottomPeel
