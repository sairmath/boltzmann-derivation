module

public import Boltzmann.Estimates.ActualNormalOBoxTrace
public import Boltzmann.Estimates.ActualTerminalSpatialBox
public import Boltzmann.Estimates.ActualCBoxTrace
public import Boltzmann.Estimates.ActualCappedSectorConsumer
public import Boltzmann.Estimates.ActualSelectedCBoxTrace
public import Boltzmann.Estimates.ActualSelectedOBoxTrace
public import Boltzmann.Estimates.ActualSameSideTwoBoxTrace
public import Boltzmann.Estimates.ActualMixedTwoBoxTrace

/-!
# Uniform actual boxed trace bounds for every existing Selection

The bound is chosen BEFORE all choices, orientations, selected
parameters, presentations and original events.
It comes from a literal finite bottom-box volume at the arbitrary full
leaf and the actual constructor inequalities, not pointwise finiteness.
Every current box, complete clock/cap test and exact epsilon factor is
retained. This is not an angularly integrated or sharp (9.77) estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualWordBoxUniformBound

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualFreeOriginalPositionTube ActualFreeSpatialBoxDescent ActualOriginalClockHorizon
open ActualBottomSectorTrace ActualBottomLocalizationWeights ActualCappedSectorConsumer
open scoped ENNReal

noncomputable section

attribute [local instance] Fintype.ofFinite

/-- A single finite bound controls all choices, orientations, selected
parameters, presentations and arbitrary full-real events for the SAME
actual boxed word. Centers and radii are fixed before choosing the bound. -/
theorem exists_uniform_box_trace_bound
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (selection : Selection tree) {d : ℕ} (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth)
    (L : ℝ) (hL : 0 ≤ L) :
    ∀ (full : data.IsFull) (center : data.incidence.Edge → Position d)
      (radius : data.incidence.Edge → ℝ),
    ∃ bound : ℝ≥0∞, bound < ∞ ∧
      ∀ (choices : Choices selection) (orientations : Orientations selection)
        (theta : Angles selection d)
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
        (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤ bound := by
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
    HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) L)
  have localFinite : c < ∞ := by
    apply lt_top_iff_ne_top.mpr
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)) measure_closedBall_lt_top.ne
  induction selection with
  | leaf data wf =>
      intro full center radius
      let bottomBox : Set (Definition73BottomEndPhaseConfiguration d data.incidence) :=
        Set.univ.pi (fun bottom : data.incidence.BottomEnd =>
          Metric.closedBall (center bottom.1) (radius bottom.1) ×ˢ
            Metric.closedBall (0 : Velocity d) L)
      let bound : ℝ≥0∞ :=
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
          (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) bottomBox
      have compactBox : IsCompact bottomBox :=
        isCompact_univ_pi (fun _ => (isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      have finite : bound < ∞ := lt_top_iff_ne_top.mpr
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top compactBox.measure_lt_top.ne)
      refine ⟨bound, finite, ?_⟩
      intro choices orientations theta presentations event
      cases choices
      cases orientations
      cases theta
      simpa only [bound, bottomBox, edgePositionBox, Set.mem_ofPred_eq] using
        (ActualTerminalSpatialBox.leaf_box_unit_le_and_lt_top
          data wf full epsilon tau L center radius presentations event).1
  | normalKeep deletion shape free next ih =>
      intro full center radius
      obtain ⟨bound, finite, uniform⟩ := ih
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (center ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
      refine ⟨c * bound, ENNReal.mul_lt_top localFinite finite, ?_⟩
      intro choices orientations theta presentations event
      let child := canonicalFamily (generalCutOutputData_wellFormed _
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
      have tail := uniform choices orientations theta child Set.univ
      have step := ActualNormalOBoxTrace.normalKeep_box_graph_bound
        deletion full shape free next choices orientations hd he tau L hL
        center radius presentations child event theta
      exact step.trans (mul_le_mul' le_rfl
        (by simpa only [Set.mem_univ, and_true] using tail))
  | collisionKeep path site kind shape free next ih =>
      intro full center radius
      obtain ⟨bound, finite, uniform⟩ := ih
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        (center ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
        (radius ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
      refine ⟨c * bound, ENNReal.mul_lt_top localFinite finite, ?_⟩
      intro choices orientations theta presentations event
      rcases choices with ⟨geometry, choices⟩
      let child := canonicalFamily
        (generalCutOutputData_wellFormed _ path (Finset.univ.erase site) true)
      have tail := uniform choices orientations theta child Set.univ
      have step := ActualCBoxTrace.collisionKeep_box_graph_bound
        _ path site full kind shape free next geometry choices orientations hd he
        tau L hL center radius presentations child event theta
      exact step.trans (mul_le_mul' le_rfl
        (by simpa only [Set.mem_univ, and_true] using tail))
  | normalSelect deletion shape free next ih =>
      intro full center radius
      obtain ⟨bound, finite, uniform⟩ := ih
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (center ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
      refine ⟨bound, finite, ?_⟩
      intro choices orientations theta presentations event
      let child := canonicalFamily (generalCutOutputData_wellFormed _
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
      have tail := uniform choices.2 orientations.2 theta.2 child Set.univ
      have step := ActualSelectedOBoxTrace.normalSelect_box_graph_bound
        deletion full shape free next choices orientations epsilon tau L
        center radius presentations child event theta
      exact step.trans (by simpa only [Set.mem_univ, and_true] using tail)
  | sameSideTwo deletion shape sameSide free next ih =>
      intro full center radius
      obtain ⟨bound, finite, uniform⟩ := ih
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (center ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
      refine ⟨bound, finite, ?_⟩
      intro choices orientations theta presentations event
      let child := canonicalFamily (generalCutOutputData_wellFormed _
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
      have tail := uniform choices orientations theta child Set.univ
      have step := ActualSameSideTwoBoxTrace.sameSideTwo_box_graph_bound
        deletion full shape sameSide free next choices orientations epsilon tau L
        center radius presentations child event theta
      exact step.trans (by simpa only [Set.mem_univ, and_true] using tail)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro full center radius
      obtain ⟨bound, finite, uniform⟩ := ih
        (generalCutOutput_free_isFull _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (center ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
        (radius ∘ originalFreeEdge _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) full)
      refine ⟨bound, finite, ?_⟩
      intro choices orientations theta presentations event
      let child := canonicalFamily (generalCutOutputData_wellFormed _
        deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom) true)
      have tail := uniform choices orientations theta child Set.univ
      have step := ActualMixedTwoBoxTrace.mixedTwo_box_graph_bound
        deletion full shape upper lower upperSide lowerSide upperFixed lowerFixed
        free next choices orientations epsilon tau L
        center radius presentations child event theta
      exact step.trans (by simpa only [Set.mem_univ, and_true] using tail)
  | collisionSelect path site kind shape free next ih =>
      intro full center radius
      obtain ⟨bound, finite, uniform⟩ := ih
        (generalCutOutput_free_isFull _ path (Finset.univ.erase site) full)
        (center ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
        (radius ∘ originalFreeEdge _ path (Finset.univ.erase site) full)
      refine ⟨bound, finite, ?_⟩
      intro choices orientations theta presentations event
      rcases choices with ⟨geometry, choices⟩
      let child := canonicalFamily
        (generalCutOutputData_wellFormed _ path (Finset.univ.erase site) true)
      have tail := uniform choices orientations theta.2 child Set.univ
      have step := ActualSelectedCBoxTrace.collisionSelect_box_graph_bound
        _ path site full kind shape free next geometry choices orientations epsilon
        tau L center radius presentations child event theta
      exact step.trans (by simpa only [Set.mem_univ, and_true] using tail)

/-- For the SAME actual capped C855 input and fixed bottom sector, a finite
bound is independent of all selected parameters, choices, orientations,
presentations, events and dyadic indices. The earlier P6.1 coefficient and
actual original-edge tube produce the bound internally. -/
theorem exists_uniform_capped_literal_bound {d : ℕ}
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
    (hd : 0 < d) (he : 0 < ctx.parameters.epsilon) (L : ℝ) (hL : 0 ≤ L) :
    ∃ bound : ℝ≥0∞, bound < ∞ ∧
      ∀ (choices : Choices selection) (orientations : Orientations selection)
        (theta : Angles selection d)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d data.incidence))
        (n : ↥data.incidence.endEdges → ℕ),
      normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        (cappedSectorLiteralTest ctx data wf full lowest labels initialLinks alpha gamma
          selection choices orientations theta presentations event n L) ≤ bound := by
  let center : data.incidence.Edge → Position d := fun edge => latticePosition
    (alpha (wf.linePathWellFormed.lineEnds.bottomEndOf (data.incidence.lineOfEdge edge)))
  let radius : data.incidence.Edge → ℝ := fun edge =>
    originalLineTubeRadius d data wf.linePathWellFormed ctx.parameters.tau L
      (data.incidence.lineOfEdge edge)
  obtain ⟨boxBound, boxFinite, uniform⟩ := exists_uniform_box_trace_bound
    selection hd he ctx.parameters.tau L hL full center radius
  have massBound := tsum_bottomLocalizationCoefficient_le_of_earlier ctx data wf lowest
    ell highest layer h61 bolConstant horizonTime gradientBound standing horizon
  have coefficientFinite : bottomLocalizationCoefficient ctx data lowest alpha < ∞ :=
    lt_of_le_of_lt ((ENNReal.le_tsum alpha).trans massBound)
      (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)))
  refine ⟨bottomLocalizationCoefficient ctx data lowest alpha * boxBound,
    ENNReal.mul_lt_top coefficientFinite boxFinite, ?_⟩
  intro choices orientations theta presentations event n
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let boxed : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
    {state | (parameterProjection selection d theta, state) ∈
        readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations ∧
      state ∈ edgePositionBox data.incidence center radius ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau ∧
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧ chart.symm state ∈ event}
  have boxedBound : normalizedUnweightedTracePairing selection choices full d
      ctx.parameters.epsilon theta
      (fun obs => boxed.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤ boxBound :=
    uniform choices orientations theta presentations event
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
  have compensated := capped_sector_trace_le_coefficient_mul_whole_trace
    ctx data wf full lowest labels initialLinks alpha gamma comparison ell highest layer
    h61 bolConstant horizonTime gradientBound standing horizon selection choices
    orientations theta presentations event n L
  exact compensated.trans (mul_le_mul' le_rfl (wholeBound.trans boxedBound))

end

end Boltzmann.Estimates.ActualWordBoxUniformBound
