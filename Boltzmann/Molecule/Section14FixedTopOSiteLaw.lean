module

public import Boltzmann.Molecule.Section14FixedTopOSiteFiber

/-!
# The O-site fixed-leaf step law of a fixed-top source (node B4)

Locked arXiv:2408.07818v3, Proposition 8.14, Definition 8.16/(8.7) and
Proposition 8.18 (printed pp. 72--74), for sources whose fixed ends are all
top ends (the Section 14 root convention, printed p. 169), cut at an O-site
peel (`OSitePeel`).

`oSitePeel_law` / `fixedTopOSitePeel`: at EVERY fixed tuple, the free output's
native top law at its inherited fixed input, followed by the leaf's O-site law
(`oSiteLeafKernel`) at the copied boundary of the SAME free state, with
recovery, is the source's native top law. Proof:
1. the leaf's O-site law at a fixed tuple `F` is the integral over the U-line
   tops `w` of the leaf's raw forward law at `leafBottom F w`
   (`lintegral_oSiteLeafKernel`: if the leaf has a fixed top end there is no
   U-line and the pinned law is that raw law; otherwise the U-line bottoms are
   exactly the leaf's non-fixed bottom ends and the native bottom law
   integrates them);
2. the free output's complementary tops split as `(u, b)` (`oFreeSplit`);
3. Tonelli over the free state and `w`;
4. the fiber identity `oSiteFiber`;
5. the original complementary tops split as `(u, b, w)` (`oOriginalSplit`).

Not claimed: any estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopOSite

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery ActualNativeFreeSpine
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration TerminalCutTopCoordinates
open TerminalOutputComplementTop
open RegularJointBackwardAssembly BackwardRawTopReadback
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open scoped ENNReal

noncomputable section

section Law

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "hp" => wf.linePathWellFormed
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

private instance piVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-! ## The leaf's O-site law as an integral over the U-line tops -/

/-- The bottom disintegration file enumerates the complementary bottoms through
`Fintype.ofFinite`; the native volume is the same. -/
theorem volume_complementBottomPhase_ofFinite (M : RawIncidence) :
    (letI : Fintype (ComplementBottomEdge M) := Fintype.ofFinite _;
      (volume : Measure (ComplementBottomPhase d M))) =
      (volume : Measure (ComplementBottomPhase d M)) := by
  have same : Fintype.ofFinite (ComplementBottomEdge M) =
      (inferInstance : Fintype (ComplementBottomEdge M)) :=
    Subsingleton.elim _ _
  exact congrArg (fun enumeration : Fintype (ComplementBottomEdge M) =>
    (show Measure (ComplementBottomPhase d M) from
      @volume (ComplementBottomPhase d M)
        (@MeasureSpace.pi (ComplementBottomEdge M) enumeration (fun _ => PhasePoint d)
          (fun _ => inferInstance)))) same

/-- Without a fixed top end, the bottom boundary built from the leaf's fixed
bottoms and the U-line tops `w` is `leafBottom`. -/
theorem bottomSplit_symm_leafBottom (kind : data.incidence.atomKind site = .O)
    (fixedAreTop : FixedEndsAreTop data)
    (noFixedTop : ¬ ∃ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ∧ (OutF).IsTopEnd edge)
    (fixedValues : Definition73FixedPhaseConfiguration d (OutF)) (w : ULine data wf site → PhasePoint d) :
    (bottomSplit d (OutF)).symm
        ((fun edge : FixedBottomEdge (OutF) => fixedValues ⟨edge.1.val, edge.property⟩),
          MeasurableEquiv.piCongrLeft (fun _ : ComplementBottomEdge (OutF) => PhasePoint d)
            (uEquiv data wf site kind fixedAreTop noFixedTop) w) =
      leafBottom data wf site fixedValues w := by
  apply (bottomSplit d (OutF)).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · funext edge
    change fixedValues ⟨edge.1.val, edge.property⟩ = leafBottom data wf site fixedValues w edge.1
    rw [leafBottom_fixed data wf site fixedAreTop fixedValues w edge.1 edge.property]
  · funext edge
    change MeasurableEquiv.piCongrLeft (fun _ : ComplementBottomEdge (OutF) => PhasePoint d)
        (uEquiv data wf site kind fixedAreTop noFixedTop) w edge =
      leafBottom data wf site fixedValues w edge.1
    obtain ⟨line, rfl⟩ := (uEquiv data wf site kind fixedAreTop noFixedTop).surjective edge
    rw [MeasurableEquiv.piCongrLeft_apply_apply, uEquiv_apply, leafBottom_uLine]

/-- **The leaf's O-site law** at a fixed tuple `F` is the integral over the
U-line tops `w` of the leaf's raw forward law at `leafBottom F w`. -/
theorem lintegral_oSiteLeafKernel (kind : data.incidence.atomKind site = .O)
    (bottomBond : ∃ port : data.incidence.Port, data.incidence.portAtom port = site ∧
      data.incidence.portSide port = .bottom ∧
      data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (fixedAreTop : FixedEndsAreTop data) (epsilon : ℝ)
    (fixedValues : Definition73FixedPhaseConfiguration d (OutF))
    {G : Definition73AllEdgeRealAssociatedVariables d (OutF) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ leaf, G leaf ∂oSiteLeafKernel (generalCutOutputData data wf S false) lwf d epsilon fixedValues =
      ∫⁻ w, ∫⁻ leaf, G leaf
          ∂(canonicalSchedule lwf).definition73RawBottomBoundaryKernel (canonicalFamily lwf) epsilon
            (leafBottom data wf site fixedValues w)
        ∂(volume : Measure (ULine data wf site → PhasePoint d)) := by
  letI := (canonicalSchedule lwf).isSFiniteKernel_definition73RawBottomBoundaryKernel (d := d)
    (canonicalFamily lwf) epsilon
  have hInner : Measurable (fun w : ULine data wf site → PhasePoint d =>
      ∫⁻ leaf, G leaf ∂(canonicalSchedule lwf).definition73RawBottomBoundaryKernel
        (canonicalFamily lwf) epsilon (leafBottom data wf site fixedValues w)) :=
    hG.lintegral_kernel.comp (Measurable.comp
      (f := fun w : ULine data wf site → PhasePoint d => (fixedValues, w))
      (g := fun pair : Definition73FixedPhaseConfiguration d (OutF) × (ULine data wf site → PhasePoint d) =>
        leafBottom data wf site pair.1 pair.2)
      (measurable_leafBottom data wf site) (measurable_const.prodMk measurable_id))
  by_cases fixedTop : ∃ edge : (OutF).Edge, edge ∈ (OutF).fixedEndEdges ∧ (OutF).IsTopEnd edge
  · haveI := isEmpty_uLine data wf site kind bottomBond pins fixedTop
    have kernelEq : oSiteLeafKernel (generalCutOutputData data wf S false) lwf d epsilon =
        pinnedOKernel (generalCutOutputData data wf S false) lwf d epsilon := by
      unfold oSiteLeafKernel
      rw [ite_eq_left fixedTop]
    have volumeU : (volume : Measure (ULine data wf site → PhasePoint d)) =
        Measure.dirac (fun line => isEmptyElim line) := by
      rw [volume_pi]
      exact Measure.pi_of_empty _ _
    have bottomEq : leafBottom data wf site fixedValues (fun line => isEmptyElim line) =
        pinnedBottom (generalCutOutputData data wf S false) d fixedValues := by
      funext edge
      exact leafBottom_of_not_uLine data wf site fixedValues _ edge
        (fun ⟨line, _⟩ => isEmptyElim line)
    rw [kernelEq, volumeU, lintegral_dirac' _ hInner, bottomEq]
    unfold pinnedOKernel
    rw [Kernel.comap_apply]
  · have kernelEq : oSiteLeafKernel (generalCutOutputData data wf S false) lwf d epsilon =
        fixedSideKernel (generalCutOutputData data wf S false) lwf (canonicalFamily lwf) .bottom d
          epsilon := by
      unfold oSiteLeafKernel
      rw [ite_eq_right fixedTop]
    rw [kernelEq]
    change ∫⁻ leaf, G leaf ∂retainedFixedBottomKernel (canonicalSchedule lwf) (canonicalFamily lwf) epsilon
      (fun edge : FixedBottomEdge (OutF) => fixedValues ⟨edge.1.val, edge.property⟩) = _
    rw [lintegral_retainedFixedBottomKernel _ _ _ _ hG, volume_complementBottomPhase_ofFinite]
    have hOther : Measurable (fun other : ComplementBottomPhase d (OutF) =>
        ∫⁻ leaf, G leaf ∂(canonicalSchedule lwf).definition73RawBottomBoundaryKernel
          (canonicalFamily lwf) epsilon ((bottomSplit d (OutF)).symm
            ((fun edge : FixedBottomEdge (OutF) => fixedValues ⟨edge.1.val, edge.property⟩), other))) :=
      hG.lintegral_kernel.comp ((bottomSplit d (OutF)).symm.measurable.comp
        (measurable_const.prodMk measurable_id))
    have preserving := volume_measurePreserving_piCongrLeft
      (fun _ : ComplementBottomEdge (OutF) => PhasePoint d)
      (uEquiv data wf site kind fixedAreTop fixedTop)
    rw [← preserving.lintegral_comp hOther]
    apply lintegral_congr
    intro w
    rw [bottomSplit_symm_leafBottom data wf site kind fixedAreTop fixedTop fixedValues w]

/-! ## The three steps -/

/-- Step 1: the step integral through the leaf's O-site law and the free
output's complementary split `(u, b)`. -/
theorem oSite_step1 (kind : data.incidence.atomKind site = .O)
    (bottomBond : ∃ port : data.incidence.Port, data.incidence.portAtom port = site ∧
      data.incidence.portSide port = .bottom ∧
      data.incidence.edgeForm (data.incidence.portEdge port) = .bond)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (fixedAreTop : FixedEndsAreTop data) {epsilon : ℝ}
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂topStepKernel data wf S d
        (fixedSideKernel (generalCutOutputData data wf S true) awf (canonicalFamily awf) .top d epsilon)
        (oSiteLeafKernel (generalCutOutputData data wf S false) lwf d epsilon) fixed) =
      ∫⁻ u, ∫⁻ b, ∫⁻ free, ∫⁻ w, oLeafIntegral data wf site epsilon fixed Q w free
          ∂(volume : Measure (ULine data wf site → PhasePoint d))
        ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
          ((topSplit freePath).symm ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
            (oFreeSplit data wf site kind pins d).symm (u, b)))
        ∂(volume : Measure (BLine data wf site → PhasePoint d))
        ∂(volume : Measure (FreeOriginalComplementTop data wf S → PhasePoint d)) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule awf) freePath
    (canonicalFamily awf) epsilon
  letI := isSFiniteKernel_oSiteLeafKernel (generalCutOutputData data wf S false) lwf d epsilon
  have hR := measurable_oLeafIntegral_pair data wf site epsilon fixed hQ
  have hL : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d (OutT) =>
      ∫⁻ w, oLeafIntegral data wf site epsilon fixed Q w free
        ∂(volume : Measure (ULine data wf site → PhasePoint d))) :=
    hR.lintegral_prod_right'
  have leafLaw : ∀ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
      (∫⁻ leaf, Q (recoverOriginalCutPair data wf S d (free, leaf))
        ∂oSiteLeafKernel (generalCutOutputData data wf S false) lwf d epsilon
          (copiedBoundaryAt data wf S d fixed free)) =
        ∫⁻ w, oLeafIntegral data wf site epsilon fixed Q w free
          ∂(volume : Measure (ULine data wf site → PhasePoint d)) := fun free =>
    lintegral_oSiteLeafKernel data wf site kind bottomBond pins fixedAreTop epsilon _
      (hQ.comp ((measurable_recoverOriginalCutPair data wf S d).comp
        (measurable_const.prodMk measurable_id)))
  have hOuter : Measurable (fun other : ComplementTopPhase d freePath =>
      ∫⁻ free, ∫⁻ w, oLeafIntegral data wf site epsilon fixed Q w free
          ∂(volume : Measure (ULine data wf site → PhasePoint d))
        ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
          ((topSplit freePath).symm
            ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩), other))) :=
    hL.lintegral_kernel.comp ((topSplit freePath).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  have transported := ((measurePreserving_oFreeSplit data wf site kind pins d).symm
    (oFreeSplit data wf site kind pins d)).lintegral_comp hOuter
  rw [lintegral_topStepKernel data wf S d _ _ fixed hQ, fixedSideKernel_top_eq]
  calc _ = ∫⁻ free, ∫⁻ w, oLeafIntegral data wf site epsilon fixed Q w free
          ∂(volume : Measure (ULine data wf site → PhasePoint d))
        ∂retainedFixedTopKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
          (fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩) :=
        lintegral_congr leafLaw
    _ = _ := lintegral_retainedFixedTopKernel _ _ _ _ _ hL
    _ = _ := transported.symm
    _ = _ := lintegral_prod _
        (hOuter.comp (oFreeSplit data wf site kind pins d).symm.measurable).aemeasurable

/-- Step 2: Tonelli over the free state and the U-line tops, then the fiber
identity. -/
theorem oSite_step2 (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (fixedAreTop : FixedEndsAreTop data) {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (b : BLine data wf site → PhasePoint d) :
    (∫⁻ free, ∫⁻ w, oLeafIntegral data wf site epsilon fixed Q w free
          ∂(volume : Measure (ULine data wf site → PhasePoint d))
        ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
          ((topSplit freePath).symm ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
            (oFreeSplit data wf site kind pins d).symm (u, b)))) =
      ∫⁻ w, ∫⁻ state, Q state ∂backwardRegularStateKernel (canonicalSchedule wf) hp
          (canonicalFamily wf) epsilon
          ((topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
            (oOriginalSplit data wf site d).symm (u, (b, w))))
        ∂(volume : Measure (ULine data wf site → PhasePoint d)) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule awf) freePath
    (canonicalFamily awf) epsilon
  have hR := measurable_oLeafIntegral_pair data wf site epsilon fixed hQ
  rw [lintegral_lintegral_swap hR.aemeasurable]
  apply lintegral_congr
  intro w
  exact (oSiteFiber data wf site kind pins fixedAreTop he fixed u b w hQ).symm

/-- Step 3: the source's native top law through the original complementary
split `(u, b, w)`. -/
theorem oSite_step3 {epsilon : ℝ} (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂fixedSideKernel data wf (canonicalFamily wf) .top d epsilon fixed) =
      ∫⁻ u, ∫⁻ b, ∫⁻ w, ∫⁻ state, Q state ∂backwardRegularStateKernel (canonicalSchedule wf) hp
          (canonicalFamily wf) epsilon
          ((topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
            (oOriginalSplit data wf site d).symm (u, (b, w))))
        ∂(volume : Measure (ULine data wf site → PhasePoint d))
        ∂(volume : Measure (BLine data wf site → PhasePoint d))
        ∂(volume : Measure (FreeOriginalComplementTop data wf S → PhasePoint d)) := by
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) (canonicalSchedule wf) hp
    (canonicalFamily wf) epsilon
  rw [fixedSideKernel_top_eq, lintegral_retainedFixedTopKernel _ _ _ _ _ hQ]
  have hOriginal : Measurable (fun other : ComplementTopPhase d hp =>
      ∫⁻ state, Q state ∂backwardRegularStateKernel (canonicalSchedule wf) hp (canonicalFamily wf)
        epsilon ((topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩), other))) :=
    hQ.lintegral_kernel.comp ((topSplit hp).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  have hSplit := hOriginal.comp (oOriginalSplit data wf site d).symm.measurable
  have transported := ((measurePreserving_oOriginalSplit data wf site d).symm
    (oOriginalSplit data wf site d)).lintegral_comp hOriginal
  rw [← transported]
  refine Eq.trans (lintegral_prod _ hSplit.aemeasurable) ?_
  apply lintegral_congr
  intro u
  have hu : Measurable (fun pair : (BLine data wf site → PhasePoint d) × (ULine data wf site → PhasePoint d) =>
      ((u, pair) : (FreeOriginalComplementTop data wf S → PhasePoint d) ×
        ((BLine data wf site → PhasePoint d) × (ULine data wf site → PhasePoint d)))) :=
    measurable_const.prodMk measurable_id
  exact lintegral_prod _ (hSplit.comp hu).aemeasurable

/-- **The O-site fixed-leaf step at EVERY fixed tuple.** For a fixed-top source
and an O-site peel, the free output's native top law at its inherited fixed
input, followed by the leaf's O-site law at the copied boundary of the SAME
free state, with recovery, is the source's native top law. -/
theorem oSitePeel_law (oSite : OSitePeel data site) (fixedAreTop : FixedEndsAreTop data)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    topStepKernel data wf S d
        (fixedSideKernel (generalCutOutputData data wf S true) awf (canonicalFamily awf) .top d epsilon)
        (oSiteLeafKernel (generalCutOutputData data wf S false) lwf d epsilon) fixed =
      fixedSideKernel data wf (canonicalFamily wf) .top d epsilon fixed := by
  obtain ⟨kind, bottomBond, pins⟩ := oSite
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [oSite_step1 data wf site kind bottomBond pins fixedAreTop fixed hQ,
    oSite_step3 data wf site fixed hQ]
  apply lintegral_congr
  intro u
  apply lintegral_congr
  intro b
  exact oSite_step2 data wf site kind pins fixedAreTop he fixed hQ u b

end Law

/-- **Target (O): the O-site fixed-leaf step law**, proved. -/
theorem fixedTopOSitePeel : FixedTopOSitePeelStatement := by
  intro data wf site fixedAreTop oSite d _ epsilon he fixed
  exact oSitePeel_law data wf site oSite fixedAreTop he fixed

end

end Boltzmann.Molecule.Section14FixedTopOSite
