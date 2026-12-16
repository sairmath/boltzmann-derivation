module

public import Boltzmann.Estimates.ActualUniformSpatialSectors
public import Boltzmann.Estimates.ActualNormalOExternalClockBox

/-!
# The actual normal-O clock gain on the SAME original capped sector

C855's compensated literal input is used with its original event
intersected with the actual two-original-clock window.
The original regular graph and minus-shifted bottom sector produce the
current spatial tube. C2512 consumes that window with its exact native
coefficient and the single child epsilon factor. C2510 supplies the SAME
next-word bound before alpha, choices, selected parameters, presentations,
event, dyadics, the external free atom or the window exponent are chosen.

Only the leaf-volume majorant is translation invariant. No source/state
is re-centered, no finite continuation or regularity law is assumed, and
no arbitrary event measurability is required. This is one concrete clock
branch, not a good-event classification, sharp whole-word product, cap
removal, spatial covering or original high-velocity-tail estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualClockSectorGain

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualFreeOriginalPositionTube ActualFreeSpatialBoxDescent ActualOriginalClockHorizon
open ActualBottomSectorTrace ActualBottomLocalizationWeights ActualCappedSectorConsumer
open ActualUniformSpatialSectors ActualNormalOExternalClockBox
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- A finite bound for the actual remaining word is chosen BEFORE every
sector, parameter, presentation, event, dyadic radius, external atom and
window exponent. The original compensated normalKeep trace gains exactly
the two-clock width, with its unchanged original coefficient and epsilon. -/
theorem exists_normalKeep_clock_sector_gain_bound {d : ℕ}
    (ctx : MainEstimateCommonContext d)
    (full : source.IsFull) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (ell : ℕ) (highest : source.layers.bounds.ellHi ≤ ell) (layer : ell ≤ ctx.layerCount)
    (h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (bolConstant horizonTime : ℝ)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta bolConstant horizonTime ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ horizonTime)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (hd : 0 < d) (he : 0 < ctx.parameters.epsilon) (L : ℝ) (hL : 0 ≤ L) :
    ∃ tailBound : ℝ≥0∞, tailBound < ∞ ∧
      ∀ (alpha : source.incidence.BottomEnd → (Fin d → ℤ))
        (choices : Choices next) (orientations : Orientations next)
        (theta : Angles next d)
        (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.incidence))
        (n : ↥source.incidence.endEdges → ℕ) (other : (A).incidence.Atom) (upsilon : ℝ),
      let clockWindow : Set (Definition73RealAssociatedVariables d source.incidence) :=
        {input | |input.2 deletion.site.atom - input.2
          (generalCutOutputAtomEquiv source wf S true other).val| ≤
            ctx.parameters.epsilon ^ upsilon}
      normalizedUnweightedTracePairing (.normalKeep deletion shape free next)
        choices full d ctx.parameters.epsilon theta
        (cappedSectorLiteralTest ctx source wf full lowest labels initialLinks alpha gamma
          (.normalKeep deletion shape free next) choices orientations theta presentations
          (event ∩ clockWindow) n L) ≤
        bottomLocalizationCoefficient ctx source lowest alpha *
          (ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * ctx.parameters.epsilon ^ upsilon) *
            HardSphere.collisionSphereMeasure d Set.univ *
            volume (Metric.closedBall (0 : Velocity d) L)) * tailBound := by
  let radius : source.incidence.Edge → ℝ := fun edge =>
    originalLineTubeRadius d source deletion.sourceWellFormed.linePathWellFormed
      ctx.parameters.tau L (source.incidence.lineOfEdge edge)
  obtain ⟨tailBound, finite, uniform⟩ := exists_center_uniform_box_trace_bound
    next hd he ctx.parameters.tau L hL
    (generalCutOutput_free_isFull source wf S full)
    (radius ∘ originalFreeEdge source wf S full)
  refine ⟨tailBound, finite, ?_⟩
  intro alpha choices orientations theta presentations event n other upsilon clockWindow
  let center : source.incidence.Edge → Position d := fun edge => latticePosition
    (alpha (deletion.sourceWellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (source.incidence.lineOfEdge edge)))
  let child := canonicalFamily (awf)
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let whole := originalCappedSector ctx source wf full lowest alpha
    (.normalKeep deletion shape free next) choices orientations theta presentations
    (event ∩ clockWindow) n L
  let boxed : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {output | (parameterProjection (.normalKeep deletion shape free next) d theta, output) ∈
        readbackGraph (.normalKeep deletion shape free next) choices orientations full d
          ctx.parameters.epsilon presentations ∧
      output ∈ edgePositionBox source.incidence center radius ∧
      output.2 ∈ definition73RealAssociatedTimeDomain source.layers ctx.parameters.tau ∧
      (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
      |output.2 deletion.site.atom - output.2
        (generalCutOutputAtomEquiv source wf S true other).val| ≤
          ctx.parameters.epsilon ^ upsilon ∧
      chart.symm output ∈ event}
  let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
    {state | (parameterProjection next d theta, state) ∈
        readbackGraph next choices orientations (generalCutOutput_free_isFull source wf S full)
          d ctx.parameters.epsilon child ∧
      state ∈ edgePositionBox (A).incidence
        (center ∘ originalFreeEdge source wf S full)
        (radius ∘ originalFreeEdge source wf S full) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain (A).layers ctx.parameters.tau ∧
      ∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L}
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * L) *
    ENNReal.ofReal (2 * ctx.parameters.epsilon ^ upsilon) *
    HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) L)
  have tail : normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d ctx.parameters.epsilon theta
      (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤ tailBound := by
    have known := uniform (center ∘ originalFreeEdge source wf S full)
      choices orientations theta child Set.univ
    simpa only [Set.mem_univ, and_true] using known
  have enlarge : normalizedUnweightedTracePairing (.normalKeep deletion shape free next)
      choices full d ctx.parameters.epsilon theta
      (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
    normalizedUnweightedTracePairing (.normalKeep deletion shape free next)
      choices full d ctx.parameters.epsilon theta
      (fun obs => boxed.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
    apply ActualUnweightedFluxDomination.normalizedUnweightedTracePairing_mono
      (.normalKeep deletion shape free next) d ctx.parameters.epsilon full choices theta
    intro obs
    by_cases member : obs.2 ∈ whole
    · have box : obs.2 ∈ edgePositionBox source.incidence center radius := by
        intro edge
        exact original_edge_position_fixed_tube_of_sector ctx source
          deletion.sourceWellFormed.linePathWellFormed lowest alpha presentations obs.2
          member.1.1 member.2.1 member.2.2.1 L hL member.2.2.2.1 edge
      have inWindow : chart.symm obs.2 ∈ clockWindow := member.2.2.2.2.2.2
      change |obs.2.2 deletion.site.atom - obs.2.2
        (generalCutOutputAtomEquiv source wf S true other).val| ≤
          ctx.parameters.epsilon ^ upsilon at inWindow
      have inside : obs.2 ∈ boxed :=
        ⟨member.1, box, member.2.2.1, member.2.2.2.1, inWindow, member.2.2.2.2.2.1⟩
      rw [Set.indicator_of_mem member, Set.indicator_of_mem inside]
    · rw [Set.indicator_of_notMem member]
      exact bot_le
  have step : normalizedUnweightedTracePairing (.normalKeep deletion shape free next)
      choices full d ctx.parameters.epsilon theta
      (fun obs => boxed.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
    c * normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d ctx.parameters.epsilon theta
      (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) :=
    normalKeep_external_clock_box_graph_bound deletion full shape free next choices orientations
      hd he ctx.parameters.tau L hL other upsilon center radius presentations child event theta
  have compensated := capped_sector_trace_le_coefficient_mul_whole_trace
    ctx source wf full lowest labels initialLinks alpha gamma comparison ell highest layer h61
    bolConstant horizonTime gradientBound standing horizon
    (.normalKeep deletion shape free next) choices orientations theta presentations
    (event ∩ clockWindow) n L
  calc
    _ ≤ bottomLocalizationCoefficient ctx source lowest alpha *
        normalizedUnweightedTracePairing (.normalKeep deletion shape free next)
          choices full d ctx.parameters.epsilon theta
          (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := compensated
    _ ≤ bottomLocalizationCoefficient ctx source lowest alpha * (c * tailBound) :=
      mul_le_mul' le_rfl (enlarge.trans (step.trans (mul_le_mul' le_rfl tail)))
    _ = _ := (mul_assoc _ _ _).symm

end

end Boltzmann.Estimates.ActualClockSectorGain
