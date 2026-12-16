module

public import Boltzmann.Molecule.Section14FixedTopOSiteTransfer

/-!
# The O-site cut at every top configuration (node B4)

Locked arXiv:2408.07818v3, Definition 8.12 and Proposition 8.14 (printed
pp. 71--73), for a source whose fixed ends are all top ends, cut at an O-site
peel. The backward law of the source at a top configuration, and the free
output's backward law, are Dirac masses at the unique regular-contact state
with that top boundary, or zero; the leaf's raw forward law at a full bottom
boundary is the Dirac mass at the unique regular-contact state with that
bottom boundary, or zero.

`oSiteFiber`: at EVERY original top configuration `(fixed, u, b, w)`, the
source's backward law is the free output's backward law at
`(inheritedFixed fixed, u, b)` followed by the leaf's raw forward law at the
bottom boundary `leafBottom (copied boundary of the SAME free state) w`, with
the complete source state recovered before the test. Proof: the cut direction
(`cut_freeTop`, `cut_leafBottom`) and the reverse direction
(`recovered_of_outputs`) of `Section14FixedTopOSiteTransfer`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FixedTopOSite

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open GeneralCutRawStateRecovery ActualNativeFreeSpine
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalOutputComplementTop
open RegularJointBackwardAssembly BackwardRawTopReadback Section14BackwardFixedPoint
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open scoped ENNReal

noncomputable section

section Fiber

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

/-- The leaf integral at the bottom boundary `leafBottom (copied boundary of a
free state) w`. -/
def oLeafIntegral (epsilon : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (w : ULine data wf site → PhasePoint d)
    (free : Definition73AllEdgeRealAssociatedVariables d (OutT)) : ℝ≥0∞ :=
  ∫⁻ leaf, Q (recoverOriginalCutPair data wf S d (free, leaf))
    ∂(canonicalSchedule lwf).definition73RawBottomBoundaryKernel (canonicalFamily lwf) epsilon
      (leafBottom data wf site (copiedBoundaryAt data wf S d fixed free) w)

/-- Joint measurability of the leaf integral in the free state and `w`. -/
theorem measurable_oLeafIntegral_pair (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
        (ULine data wf site → PhasePoint d) =>
      oLeafIntegral data wf site epsilon fixed Q pair.2 pair.1) := by
  letI := (canonicalSchedule lwf).isSFiniteKernel_definition73RawBottomBoundaryKernel (d := d)
    (canonicalFamily lwf) epsilon
  have hpair : Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      (ULine data wf site → PhasePoint d) =>
        (copiedBoundaryAt data wf S d fixed pair.1, pair.2)) :=
    ((measurable_copiedBoundaryAt data wf S fixed).comp measurable_fst).prodMk measurable_snd
  have hinput : Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      (ULine data wf site → PhasePoint d) =>
        leafBottom data wf site (copiedBoundaryAt data wf S d fixed pair.1) pair.2) :=
    Measurable.comp (f := fun pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
        (ULine data wf site → PhasePoint d) => (copiedBoundaryAt data wf S d fixed pair.1, pair.2))
      (g := fun pair : Definition73FixedPhaseConfiguration d (OutF) × (ULine data wf site → PhasePoint d) =>
        leafBottom data wf site pair.1 pair.2)
      (measurable_leafBottom data wf site) hpair
  have htest : Measurable (fun x : (Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      (ULine data wf site → PhasePoint d)) × Definition73AllEdgeRealAssociatedVariables d (OutF) =>
        Q (recoverOriginalCutPair data wf S d (x.1.1, x.2))) :=
    hQ.comp ((measurable_recoverOriginalCutPair data wf S d).comp
      (measurable_fst.fst.prodMk measurable_snd))
  have key := measurable_parameter_lintegral
    ((canonicalSchedule lwf).definition73RawBottomBoundaryKernel (d := d) (canonicalFamily lwf) epsilon)
    _ hinput htest
  unfold oLeafIntegral
  exact key

theorem measurable_oLeafIntegral (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (w : ULine data wf site → PhasePoint d) :
    Measurable (oLeafIntegral data wf site epsilon fixed Q w) :=
  Measurable.comp (f := fun free : Definition73AllEdgeRealAssociatedVariables d (OutT) => (free, w))
    (g := fun pair : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
        (ULine data wf site → PhasePoint d) => oLeafIntegral data wf site epsilon fixed Q pair.2 pair.1)
    (measurable_oLeafIntegral_pair data wf site epsilon fixed hQ)
    (measurable_id.prodMk measurable_const)

/-- **The O-site cut at every top configuration.** The source's backward law
at `(fixed, oOriginalSplit⁻¹(u, b, w))` is the free output's backward law at
`(inheritedFixed fixed, oFreeSplit⁻¹(u, b))`, followed by the leaf's raw
forward law at `leafBottom (copied boundary of the SAME free state) w`, with
the complete source state recovered before `Q`. -/
theorem oSiteFiber (kind : data.incidence.atomKind site = .O)
    (pins : ∀ p q : data.incidence.Port, data.incidence.portAtom p = site →
      data.incidence.SerialPortsAt p q → data.incidence.portSide q = .bottom →
      data.incidence.edgeForm (data.incidence.portEdge q) = .bond →
      data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed)
    (fixedAreTop : FixedEndsAreTop data) {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (u : FreeOriginalComplementTop data wf S → PhasePoint d) (b : BLine data wf site → PhasePoint d)
    (w : ULine data wf site → PhasePoint d)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂backwardRegularStateKernel (canonicalSchedule wf) hp
        (canonicalFamily wf) epsilon
        ((topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
          (oOriginalSplit data wf site d).symm (u, (b, w))))) =
      ∫⁻ free, oLeafIntegral data wf site epsilon fixed Q w free
        ∂backwardRegularStateKernel (canonicalSchedule awf) freePath (canonicalFamily awf) epsilon
          ((topSplit freePath).symm ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
            (oFreeSplit data wf site kind pins d).symm (u, b))) := by
  have hOuter := measurable_oLeafIntegral data wf site epsilon fixed hQ w
  have hInner : ∀ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
      Measurable (fun leaf => Q (recoverOriginalCutPair data wf S d (free, leaf))) :=
    fun free => hQ.comp ((measurable_recoverOriginalCutPair data wf S d).comp
      (measurable_const.prodMk measurable_id))
  by_cases originalExists : ∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      originalTopReader hp state =
          (topSplit hp).symm ((fun edge => fixed ⟨edge.1.1, edge.2⟩),
            (oOriginalSplit data wf site d).symm (u, (b, w))) ∧
        ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, htop, hregular⟩ := originalExists
    have freeTop := cut_freeTop data wf site kind pins fixedAreTop (canonicalFamily wf) epsilon fixed
      u b w state hregular htop
    have leafBot := cut_leafBottom data wf site kind fixedAreTop (canonicalFamily wf) epsilon fixed
      u b w state hregular htop
    obtain ⟨freeRegular, leafRegular⟩ := cut_outputs_regular data wf S (canonicalFamily wf)
      (canonicalFamily awf) (canonicalFamily lwf) epsilon state hregular
    rw [← htop, backwardRegularStateKernel_at_contact_state (canonicalSchedule wf) hp
        (canonicalFamily wf) he state hregular,
      lintegral_dirac' _ hQ, ← freeTop,
      backwardRegularStateKernel_at_contact_state (canonicalSchedule awf) freePath
        (canonicalFamily awf) he _ freeRegular,
      lintegral_dirac' _ hOuter]
    unfold oLeafIntegral
    rw [← leafBot, (canonicalSchedule lwf).definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        fixedPath (canonicalFamily lwf) epsilon _ _ rfl leafRegular,
      lintegral_dirac' _ (hInner _)]
    exact congrArg Q (recoverOriginalCutPair_read data wf S d state).symm
  · rw [backwardRegularStateKernel_eq_zero_of_no_contact (canonicalSchedule wf) hp
      (canonicalFamily wf) he _ originalExists, lintegral_zero_measure]
    by_cases freeExists : ∃ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
        originalTopReader freePath free =
            (topSplit freePath).symm ((fun edge => inheritedFixed data wf S d fixed ⟨edge.1.1, edge.2⟩),
              (oFreeSplit data wf site kind pins d).symm (u, b)) ∧
          ∀ atom, free ∈ (canonicalFamily awf atom).definition73RegularContactStateSet epsilon
    · obtain ⟨free, freeTop, freeRegular⟩ := freeExists
      rw [← freeTop, backwardRegularStateKernel_at_contact_state (canonicalSchedule awf) freePath
          (canonicalFamily awf) he free freeRegular,
        lintegral_dirac' _ hOuter]
      unfold oLeafIntegral
      by_cases leafExists : ∃ leaf : Definition73AllEdgeRealAssociatedVariables d (OutF),
          definition73BottomEndPhaseRestriction leaf.1 =
              leafBottom data wf site (copiedBoundaryAt data wf S d fixed free) w ∧
            ∀ atom, leaf ∈ (canonicalFamily lwf atom).definition73RegularContactStateSet epsilon
      · exfalso
        obtain ⟨leaf, leafBot, leafRegular⟩ := leafExists
        obtain ⟨regular, top⟩ := recovered_of_outputs data wf site kind pins fixedAreTop
          (canonicalFamily wf) (canonicalFamily awf) (canonicalFamily lwf) epsilon fixed u b w free leaf
          freeRegular leafRegular freeTop leafBot
        exact originalExists ⟨_, top, regular⟩
      · rw [(canonicalSchedule lwf).definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
          fixedPath (canonicalFamily lwf) epsilon _ leafExists, lintegral_zero_measure]
    · rw [backwardRegularStateKernel_eq_zero_of_no_contact (canonicalSchedule awf) freePath
        (canonicalFamily awf) he _ freeExists, lintegral_zero_measure]

end Fiber

end

end Boltzmann.Molecule.Section14FixedTopOSite
