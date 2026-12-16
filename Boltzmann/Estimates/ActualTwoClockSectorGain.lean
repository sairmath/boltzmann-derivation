module

public import Boltzmann.Estimates.ActualTwoClockBoxGain
public import Boltzmann.Estimates.ActualClockSectorGain

/-!
# Two actual O clock gains in the SAME original capped spatial sector

C855 compensation and the original fixed tube are applied once to the
original event intersected with BOTH original clock windows. The actual
two-step native product consumes those windows in order. The same twice-
pulled radius field supplies a finite tail bound before alpha, all
selected parameters, dyadics, later atoms and exponents.

No source is re-centered, initial-link factor duplicated or epsilon
normalization reinserted. This is a two-clock capped-source consumer, not
physical goodness, a counted sharp whole-word estimate or cap removal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualTwoClockSectorGain

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open ActualProfileCutTree ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualFreeOriginalPositionTube ActualFreeSpatialBoxDescent ActualOriginalClockHorizon
open ActualBottomSectorTrace ActualBottomLocalizationWeights ActualCappedSectorConsumer
open ActualUniformSpatialSectors ActualTwoClockBoxGain
open scoped ENNReal

noncomputable section

variable {source target secondTarget : MoleculeData}

private abbrev freeOutput {M N : MoleculeData} (deletion : ODeletion M N) : MoleculeData :=
  generalCutOutputData M deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true

private abbrev normalThreeShape {M N : MoleculeData} (deletion : ODeletion M N) : Prop :=
  (generalCutOutputData M deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
      Finset.univ Finset.univ

/-- One finite actual tail bound precedes every original sector and both
clock-window exponents. The SAME capped C855 input has one original
localization coefficient and exactly the two native window coefficients. -/
theorem exists_two_normalKeep_clock_sector_gain_bound (first : ODeletion source target) :
    let A := freeOutput first
    ∀ (second : ODeletion A secondTarget),
    let A₂ := freeOutput second
    ∀ {d : ℕ} (ctx : MainEstimateCommonContext d)
    (full : source.IsFull) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) first.sourceWellFormed labels
      ctx.parameters.epsilon)
    (gamma : ℝ) (_comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (ell : ℕ) (_highest : source.layers.bounds.ellHi ≤ ell) (_layer : ell ≤ ctx.layerCount)
    (_h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (bolConstant horizonTime : ℝ)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (_standing : StandingBolBound ctx.beta bolConstant horizonTime ctx.solution gradientBound)
    (_horizon : ctx.time ctx.layerCount ≤ horizonTime)
    (shape₁ : normalThreeShape first) (shape₂ : normalThreeShape second)
    (free : CutTree A₂ (generalCutOutputData_wellFormed A second.sourceWellFormed
      (Finset.univ.erase second.site.atom) true)) (next : Selection free)
    (_hd : 0 < d) (_he : 0 < ctx.parameters.epsilon) (L : ℝ) (_hL : 0 ≤ L),
    let middle := Selection.normalKeep second shape₂ free next
    let selection := Selection.normalKeep first shape₁ _ middle
    ∃ tailBound : ℝ≥0∞, tailBound < ∞ ∧
      ∀ (alpha : source.incidence.BottomEnd → (Fin d → ℤ))
        (choices : Choices next) (orientations : Orientations next)
        (theta : Angles next d)
        (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
        (event : Set (Definition73RealAssociatedVariables d source.incidence))
        (n : ↥source.incidence.endEdges → ℕ) (later : (A₂).incidence.Atom)
        (upsilon₁ upsilon₂ : ℝ),
      let j₁ := fun atom : (A).incidence.Atom =>
        (generalCutOutputAtomEquiv source first.sourceWellFormed
          (Finset.univ.erase first.site.atom) true atom).val
      let j₂ := fun atom : (A₂).incidence.Atom =>
        (generalCutOutputAtomEquiv A second.sourceWellFormed
          (Finset.univ.erase second.site.atom) true atom).val
      let window₁ : Set (Definition73RealAssociatedVariables d source.incidence) :=
        {input | |input.2 first.site.atom - input.2 (j₁ second.site.atom)| ≤
          ctx.parameters.epsilon ^ upsilon₁}
      let window₂ : Set (Definition73RealAssociatedVariables d source.incidence) :=
        {input | |input.2 (j₁ second.site.atom) - input.2 (j₁ (j₂ later))| ≤
          ctx.parameters.epsilon ^ upsilon₂}
      let coefficient := fun upsilon : ℝ =>
        ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * ctx.parameters.epsilon ^ upsilon) *
          HardSphere.collisionSphereMeasure d Set.univ *
          volume (Metric.closedBall (0 : Velocity d) L)
      normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        (cappedSectorLiteralTest ctx source first.sourceWellFormed full lowest labels initialLinks
          alpha gamma selection choices orientations theta presentations
          ((event ∩ window₁) ∩ window₂) n L) ≤
        bottomLocalizationCoefficient ctx source lowest alpha *
          (coefficient upsilon₁ * coefficient upsilon₂) * tailBound := by
  intro A second A₂ d ctx full lowest labels initialLinks gamma comparison ell highest layer
    h61 bolConstant horizonTime gradientBound standing horizon shape₁ shape₂ free next hd he L hL
    middle selection
  let full₁ := generalCutOutput_free_isFull source first.sourceWellFormed
    (Finset.univ.erase first.site.atom) full
  let full₂ := generalCutOutput_free_isFull A second.sourceWellFormed
    (Finset.univ.erase second.site.atom) full₁
  let radius : source.incidence.Edge → ℝ := fun edge =>
    originalLineTubeRadius d source first.sourceWellFormed.linePathWellFormed
      ctx.parameters.tau L (source.incidence.lineOfEdge edge)
  let edge₁ := originalFreeEdge source first.sourceWellFormed
    (Finset.univ.erase first.site.atom) full
  let edge₂ := originalFreeEdge A second.sourceWellFormed
    (Finset.univ.erase second.site.atom) full₁
  obtain ⟨tailBound, finite, uniform⟩ := exists_center_uniform_box_trace_bound
    next hd he ctx.parameters.tau L hL full₂ ((radius ∘ edge₁) ∘ edge₂)
  refine ⟨tailBound, finite, ?_⟩
  intro alpha choices orientations theta presentations event n later upsilon₁ upsilon₂
    j₁ j₂ window₁ window₂ coefficient
  let center : source.incidence.Edge → Position d := fun edge => latticePosition
    (alpha (first.sourceWellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (source.incidence.lineOfEdge edge)))
  let middlePresentations := canonicalFamily second.sourceWellFormed
  let childPresentations := canonicalFamily (generalCutOutputData_wellFormed A
    second.sourceWellFormed (Finset.univ.erase second.site.atom) true)
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let whole := originalCappedSector ctx source first.sourceWellFormed full lowest alpha
    selection choices orientations theta presentations ((event ∩ window₁) ∩ window₂) n L
  let boxed : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {output | (parameterProjection selection d theta, output) ∈
        readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations ∧
      output ∈ edgePositionBox source.incidence center radius ∧
      output.2 ∈ definition73RealAssociatedTimeDomain source.layers ctx.parameters.tau ∧
      (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
      |output.2 first.site.atom - output.2 (j₁ second.site.atom)| ≤
        ctx.parameters.epsilon ^ upsilon₁ ∧
      |output.2 (j₁ second.site.atom) - output.2 (j₁ (j₂ later))| ≤
        ctx.parameters.epsilon ^ upsilon₂ ∧
      chart.symm output ∈ event}
  let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A₂).incidence) :=
    {state | (parameterProjection next d theta, state) ∈
        readbackGraph next choices orientations full₂ d ctx.parameters.epsilon childPresentations ∧
      state ∈ edgePositionBox (A₂).incidence
        ((center ∘ edge₁) ∘ edge₂) ((radius ∘ edge₁) ∘ edge₂) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain (A₂).layers ctx.parameters.tau ∧
      ∀ edge : (A₂).incidence.Edge, ‖(state.1 edge).2‖ ≤ L}
  have tail : normalizedUnweightedTracePairing next choices full₂ d ctx.parameters.epsilon theta
      (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤ tailBound := by
    have known := uniform ((center ∘ edge₁) ∘ edge₂)
      choices orientations theta childPresentations Set.univ
    simpa only [Set.mem_univ, and_true] using known
  have enlarge : normalizedUnweightedTracePairing selection choices full d
      ctx.parameters.epsilon theta (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
    normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
      (fun obs => boxed.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
    apply ActualUnweightedFluxDomination.normalizedUnweightedTracePairing_mono
      selection d ctx.parameters.epsilon full choices theta
    intro obs
    by_cases member : obs.2 ∈ whole
    · have box : obs.2 ∈ edgePositionBox source.incidence center radius := by
        intro edge
        exact original_edge_position_fixed_tube_of_sector ctx source
          first.sourceWellFormed.linePathWellFormed lowest alpha presentations obs.2
          member.1.1 member.2.1 member.2.2.1 L hL member.2.2.2.1 edge
      have eventMember : chart.symm obs.2 ∈ (event ∩ window₁) ∩ window₂ :=
        member.2.2.2.2.2
      have firstWindow : |obs.2.2 first.site.atom - obs.2.2 (j₁ second.site.atom)| ≤
          ctx.parameters.epsilon ^ upsilon₁ := eventMember.1.2
      have secondWindow : |obs.2.2 (j₁ second.site.atom) - obs.2.2 (j₁ (j₂ later))| ≤
          ctx.parameters.epsilon ^ upsilon₂ := eventMember.2
      have inside : obs.2 ∈ boxed :=
        ⟨member.1, box, member.2.2.1, member.2.2.2.1,
          firstWindow, secondWindow, eventMember.1.1⟩
      rw [Set.indicator_of_mem member, Set.indicator_of_mem inside]
    · rw [Set.indicator_of_notMem member]
      exact bot_le
  have step : normalizedUnweightedTracePairing selection choices full d
      ctx.parameters.epsilon theta (fun obs => boxed.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
    (coefficient upsilon₁ * coefficient upsilon₂) *
      normalizedUnweightedTracePairing next choices full₂ d ctx.parameters.epsilon theta
        (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) :=
    two_normalKeep_clock_box_graph_bound first second full shape₁ shape₂ free next choices
      orientations hd he ctx.parameters.tau L hL later upsilon₁ upsilon₂ center radius
      presentations middlePresentations childPresentations event theta
  have compensated := capped_sector_trace_le_coefficient_mul_whole_trace
    ctx source first.sourceWellFormed full lowest labels initialLinks alpha gamma comparison
    ell highest layer h61 bolConstant horizonTime gradientBound standing horizon
    selection choices orientations theta presentations ((event ∩ window₁) ∩ window₂) n L
  calc
    _ ≤ bottomLocalizationCoefficient ctx source lowest alpha *
        normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
          (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := compensated
    _ ≤ bottomLocalizationCoefficient ctx source lowest alpha *
        ((coefficient upsilon₁ * coefficient upsilon₂) * tailBound) :=
      mul_le_mul' le_rfl (enlarge.trans (step.trans (mul_le_mul' le_rfl tail)))
    _ = _ := (mul_assoc _ _ _).symm

end

end Boltzmann.Estimates.ActualTwoClockSectorGain
