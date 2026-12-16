module

public import Boltzmann.Estimates.ActualClockWordProduct
public import Boltzmann.Estimates.ActualCappedSectorConsumer

/-!
# Actual clock-word product in the SAME original capped spatial sector

C855 compensation is applied once to the original event intersected with
the literal finite list of original clock windows. Original regular contact,
the original minus-shifted bottom sector, full clocks and all-edge cap give
the existing fixed original-line boxes. The actual seven-constructor word
bound then supplies its explicit clock product and terminal box factor.

The original source, radius, epsilon, dyadic indices and initial-link factor
are unchanged. The product and terminal factor have no alpha, chosen geometry,
angular parameter, presentation or event argument. No finite-tail, source
matching or supplied estimate premise is added. This is a capped clock-list
consumer, not physical goodCount, a sharp terminal classification, cap removal
or the complete paper (9.77)--(9.79). UNCOMPILED scratch draft.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualClockWordSectorGain

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedUnweightedTrace ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualFreeSpatialBoxDescent ActualOriginalClockHorizon
open ActualBottomSectorTrace ActualBottomLocalizationWeights ActualCappedSectorConsumer
open ActualClockWindowDescent ActualClockWordProduct
open scoped ENNReal

noncomputable section

/-- The SAME original capped C855 test with every supplied literal clock
window is bounded by one original localization coefficient, the actual
recursive clock-word product, and its explicit native terminal box factor.
The terminal radius uses only the original line, horizon and SAME cap. -/
theorem capped_clock_word_sector_gain_bound {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (ell : ℕ) (highest : data.layers.bounds.ellHi ≤ ell) (layer : ell ≤ ctx.layerCount)
    (h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (bolConstant horizonTime : ℝ)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta bolConstant horizonTime ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ horizonTime)
    {tree : CutTree data wf} (selection : Selection tree)
    (hd : 0 < d) (he : 0 < ctx.parameters.epsilon) (L : ℝ) (hL : 0 ≤ L)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (windows : List (ClockWindow data))
    (choices : Choices selection) (orientations : Orientations selection)
    (theta : Angles selection d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (n : ↥data.incidence.endEdges → ℕ) :
    normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
      (cappedSectorLiteralTest ctx data wf full lowest labels initialLinks alpha gamma
        selection choices orientations theta presentations
        (event ∩ {input | clockWindowsHold ctx.parameters.epsilon input.2 windows}) n L) ≤
      bottomLocalizationCoefficient ctx data lowest alpha *
        clockWordProduct selection d ctx.parameters.epsilon ctx.parameters.tau L windows *
        terminalBoxFactor selection d ctx.parameters.epsilon L full
          (fun edge => originalLineTubeRadius d data wf.linePathWellFormed
            ctx.parameters.tau L (data.incidence.lineOfEdge edge)) := by
  let clockEvent : Set (Definition73RealAssociatedVariables d data.incidence) :=
    event ∩ {input | clockWindowsHold ctx.parameters.epsilon input.2 windows}
  let center : data.incidence.Edge → Position d := fun edge => latticePosition
    (alpha (wf.linePathWellFormed.lineEnds.bottomEndOf (data.incidence.lineOfEdge edge)))
  let radius : data.incidence.Edge → ℝ := fun edge =>
    originalLineTubeRadius d data wf.linePathWellFormed ctx.parameters.tau L
      (data.incidence.lineOfEdge edge)
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let whole := originalCappedSector ctx data wf full lowest alpha selection
    choices orientations theta presentations clockEvent n L
  let boxed := clockBoxSet selection choices orientations full d ctx.parameters.epsilon
    ctx.parameters.tau L center radius windows presentations event theta
  have enlarge : normalizedUnweightedTracePairing selection choices full d
      ctx.parameters.epsilon theta (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
    normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
      (fun obs => boxed.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
    apply ActualUnweightedFluxDomination.normalizedUnweightedTracePairing_mono
      selection d ctx.parameters.epsilon full choices theta
    intro obs
    by_cases member : obs.2 ∈ whole
    · have box : obs.2 ∈ edgePositionBox data.incidence center radius := by
        intro edge
        exact original_edge_position_fixed_tube_of_sector ctx data wf.linePathWellFormed
          lowest alpha presentations obs.2 member.1.1 member.2.1 member.2.2.1
          L hL member.2.2.2.1 edge
      have eventMember : chart.symm obs.2 ∈ clockEvent := member.2.2.2.2.2
      have clocks : clockWindowsHold ctx.parameters.epsilon obs.2.2 windows := eventMember.2
      have inside : obs.2 ∈ boxed :=
        ⟨member.1, box, member.2.2.1, member.2.2.2.1, clocks, eventMember.1⟩
      rw [Set.indicator_of_mem member, Set.indicator_of_mem inside]
    · rw [Set.indicator_of_notMem member]
      exact bot_le
  have word : normalizedUnweightedTracePairing selection choices full d
      ctx.parameters.epsilon theta (fun obs => boxed.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
    clockWordProduct selection d ctx.parameters.epsilon ctx.parameters.tau L windows *
      terminalBoxFactor selection d ctx.parameters.epsilon L full radius :=
    clock_box_trace_le_product selection hd he ctx.parameters.tau L hL
      full center radius windows choices orientations theta presentations event
  have compensated := capped_sector_trace_le_coefficient_mul_whole_trace
    ctx data wf full lowest labels initialLinks alpha gamma comparison ell highest layer
    h61 bolConstant horizonTime gradientBound standing horizon selection choices
    orientations theta presentations clockEvent n L
  calc
    _ ≤ bottomLocalizationCoefficient ctx data lowest alpha *
        normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
          (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := compensated
    _ ≤ bottomLocalizationCoefficient ctx data lowest alpha *
        (clockWordProduct selection d ctx.parameters.epsilon ctx.parameters.tau L windows *
          terminalBoxFactor selection d ctx.parameters.epsilon L full radius) :=
      mul_le_mul' le_rfl (enlarge.trans word)
    _ = _ := (mul_assoc _ _ _).symm

end

end Boltzmann.Estimates.ActualClockWordSectorGain
