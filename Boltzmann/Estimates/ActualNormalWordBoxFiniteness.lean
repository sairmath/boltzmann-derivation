module

public import Boltzmann.Estimates.ActualNormalOBoxTrace
public import Boltzmann.Estimates.ActualTerminalSpatialBox
public import Boltzmann.Estimates.ActualCBoxTrace
public import Boltzmann.Estimates.ActualCappedSectorConsumer
public import Boltzmann.Estimates.ActualSelectedCBoxTrace
public import Boltzmann.Estimates.ActualSelectedOBoxTrace

/-!
# Finite actual normal C/O words with selected and kept steps

The existing Selection and normalized trace are unchanged. Selected C/O steps use their actual restored-original graph to
derive exact free readback; they retain the same next graph and current
boxes with coefficient one. Kept steps use the genuine normalized kernels.
The actual full-leaf bound preserves empty edges and its epsilon factor.

The direct capped literal input uses original sector boxes and earlier
P6.1 internally. No remaining-trace finiteness or source-AE transfer is
assumed. Special two-end O constructors are excluded by an explicit syntax
predicate; its physical producer, integrated angular estimates, sharp
(9.77), uncapped coverage/tails and P6.2/Theorem1 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualNormalWordBoxFiniteness

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualFreeOriginalPositionTube ActualFreeSpatialBoxDescent ActualOriginalClockHorizon
open ActualBottomSectorTrace ActualBottomLocalizationWeights ActualCappedSectorConsumer
open scoped ENNReal

noncomputable section

/-- Only the constructor range of the EXISTING Selection; no analytic law. -/
def NormalOnly {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) : Prop :=
  match selection with
  | .leaf _ _ => True
  | .normalKeep _ _ _ next => NormalOnly next
  | .normalSelect _ _ _ next => NormalOnly next
  | .sameSideTwo _ _ _ _ _ => False
  | .mixedTwo _ _ _ _ _ _ _ _ _ _ => False
  | .collisionKeep _ _ _ _ _ next => NormalOnly next
  | .collisionSelect _ _ _ _ _ next => NormalOnly next

/-- The same boxed graph/clock/cap trace is finite for any actual normal-
C/O selection with kept or selected steps. Arbitrary real radii and full-real events are allowed.
Every step transports the current fields by its literal originalFreeEdge;
the terminal is the actual unrestricted full leaf, not an assumed empty one. -/
theorem normalWord_box_trace_lt_top
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) {d : ℕ} (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth)
    (L : ℝ) (hL : 0 ≤ L) :
    ∀ (_kept : NormalOnly selection) (full : data.IsFull)
      (choices : Choices selection) (orientations : Orientations selection)
      (theta : Angles selection d) (center : data.incidence.Edge → Position d)
      (radius : data.incidence.Edge → ℝ)
      (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
      (event : Set (Definition73RealAssociatedVariables d data.incidence)),
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let whole : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
      {state | (parameterProjection selection d theta, state) ∈
          readbackGraph selection choices orientations full d epsilon presentations ∧
        state ∈ edgePositionBox data.incidence center radius ∧
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
        (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧ chart.symm state ∈ event}
    normalizedUnweightedTracePairing selection choices full d epsilon theta
      (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) < ∞ := by
  have localFinite : (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
      HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) L)) < ∞ := by
    apply lt_top_iff_ne_top.mpr
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)) measure_closedBall_lt_top.ne
  induction selection with
  | leaf data wf =>
      intro _ full choices orientations theta center radius presentations event
      cases choices
      cases orientations
      cases theta
      simpa only [edgePositionBox, Set.mem_ofPred_eq] using
        (ActualTerminalSpatialBox.leaf_box_unit_le_and_lt_top
          data wf full epsilon tau L center radius presentations event).2
  | normalKeep deletion shape free next ih =>
      intro kept full choices orientations theta center radius presentations event
      let child := canonicalFamily (generalCutOutputData_wellFormed _
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
      have tail := ih kept (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices orientations theta
        (center ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) child Set.univ
      have step := ActualNormalOBoxTrace.normalKeep_box_graph_bound
        deletion full shape free next choices orientations hd he tau L hL
        center radius presentations child event theta
      exact step.trans_lt (ENNReal.mul_lt_top localFinite
        (by simpa only [Set.mem_univ, and_true] using tail))
  | collisionKeep path site kind shape free next ih =>
      intro kept full choices orientations theta center radius presentations event
      rcases choices with ⟨geometry, choices⟩
      let child := canonicalFamily
        (generalCutOutputData_wellFormed _ path (Finset.univ.erase site) true)
      have tail := ih kept
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        choices orientations theta
        (center ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
        (radius ∘ originalFreeEdge _ path (Finset.univ.erase site) full) child Set.univ
      have step := ActualCBoxTrace.collisionKeep_box_graph_bound
        _ path site full kind shape free next geometry choices orientations hd he
        tau L hL center radius presentations child event theta
      exact step.trans_lt (ENNReal.mul_lt_top localFinite
        (by simpa only [Set.mem_univ, and_true] using tail))
  | normalSelect deletion shape free next ih =>
      intro kept full choices orientations theta center radius presentations event
      let child := canonicalFamily (generalCutOutputData_wellFormed _
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
      have tail := ih kept (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 orientations.2 theta.2
        (center ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full) child Set.univ
      have step := ActualSelectedOBoxTrace.normalSelect_box_graph_bound
        deletion full shape free next choices orientations epsilon tau L
        center radius presentations child event theta
      exact step.trans_lt (by simpa only [Set.mem_univ, and_true] using tail)
  | sameSideTwo _ _ _ _ _ _ => intro kept; exact False.elim kept
  | mixedTwo _ _ _ _ _ _ _ _ _ _ _ => intro kept; exact False.elim kept
  | collisionSelect path site kind shape free next ih =>
      intro kept full choices orientations theta center radius presentations event
      rcases choices with ⟨geometry, choices⟩
      let child := canonicalFamily
        (generalCutOutputData_wellFormed _ path (Finset.univ.erase site) true)
      have tail := ih kept
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        choices orientations theta.2
        (center ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
        (radius ∘ originalFreeEdge _ path (Finset.univ.erase site) full) child Set.univ
      have step := ActualSelectedCBoxTrace.collisionSelect_box_graph_bound
        _ path site full kind shape free next geometry choices orientations epsilon
        tau L center radius presentations child event theta
      exact step.trans_lt (by simpa only [Set.mem_univ, and_true] using tail)

/-- Direct actual C2490 capped literal-input finiteness for this same word.
The sector produces original edge boxes pointwise; the bottom coefficient
is finite from earlier actual P6.1. No remaining finite-trace hypothesis is
introduced. Both kept and selected normal C/O constructors are admitted. -/
theorem normalWord_capped_literal_sector_lt_top {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (ell : ℕ) (highest : data.layers.bounds.ellHi ≤ ell) (layer : ell ≤ ctx.layerCount)
    (h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (bolConstant horizonTime : ℝ)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta bolConstant horizonTime ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ horizonTime)
    {tree : CutTree data wf} (selection : Selection tree)
    (kept : NormalOnly selection)
    (choices : Choices selection) (orientations : Orientations selection)
    (theta : Angles selection d) (hd : 0 < d) (he : 0 < ctx.parameters.epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (n : ↥data.incidence.endEdges → ℕ) (L : ℝ) (hL : 0 ≤ L) :
    normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
      (cappedSectorLiteralTest ctx data wf full lowest labels initialLinks alpha gamma
        selection choices orientations theta presentations event n L) < ∞ := by
  let center : data.incidence.Edge → Position d := fun edge => latticePosition
    (alpha (wf.linePathWellFormed.lineEnds.bottomEndOf (data.incidence.lineOfEdge edge)))
  let radius : data.incidence.Edge → ℝ := fun edge =>
    originalLineTubeRadius d data wf.linePathWellFormed ctx.parameters.tau L
      (data.incidence.lineOfEdge edge)
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let boxed : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
    {state | (parameterProjection selection d theta, state) ∈
        readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations ∧
      state ∈ edgePositionBox data.incidence center radius ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau ∧
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧ chart.symm state ∈ event}
  have boxFinite : normalizedUnweightedTracePairing selection choices full d
      ctx.parameters.epsilon theta
      (fun obs => boxed.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) < ∞ :=
    normalWord_box_trace_lt_top selection hd he ctx.parameters.tau L hL kept full
      choices orientations theta center radius presentations event
  have wholeBound : normalizedUnweightedTracePairing selection choices full d
      ctx.parameters.epsilon theta
      (fun obs => (originalCappedSector ctx data wf full lowest alpha selection
        choices orientations theta presentations event n L).indicator
          (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        (fun obs => boxed.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
    apply ActualUnweightedFluxDomination.normalizedUnweightedTracePairing_mono
      selection d ctx.parameters.epsilon full choices theta
    intro obs
    by_cases member : obs.2 ∈ originalCappedSector ctx data wf full lowest alpha
        selection choices orientations theta presentations event n L
    · have box : obs.2 ∈ edgePositionBox data.incidence center radius := by
        intro edge
        exact original_edge_position_fixed_tube_of_sector ctx data wf.linePathWellFormed
          lowest alpha presentations obs.2 member.1.1 member.2.1 member.2.2.1
          L hL member.2.2.2.1 edge
      have boxedMember : obs.2 ∈ boxed :=
        ⟨member.1, box, member.2.2.1, member.2.2.2.1, member.2.2.2.2.2⟩
      rw [Set.indicator_of_mem member, Set.indicator_of_mem boxedMember]
    · rw [Set.indicator_of_notMem member]
      exact bot_le
  have massBound := tsum_bottomLocalizationCoefficient_le_of_earlier ctx data wf lowest
    ell highest layer h61 bolConstant horizonTime gradientBound standing horizon
  have coefficientFinite : bottomLocalizationCoefficient ctx data lowest alpha < ∞ :=
    lt_of_le_of_lt ((ENNReal.le_tsum alpha).trans massBound)
      (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)))
  have compensated := capped_sector_trace_le_coefficient_mul_whole_trace
    ctx data wf full lowest labels initialLinks alpha gamma comparison ell highest layer
    h61 bolConstant horizonTime gradientBound standing horizon selection choices
    orientations theta presentations event n L
  exact compensated.trans_lt
    (ENNReal.mul_lt_top coefficientFinite (wholeBound.trans_lt boxFinite))

end

end Boltzmann.Estimates.ActualNormalWordBoxFiniteness
