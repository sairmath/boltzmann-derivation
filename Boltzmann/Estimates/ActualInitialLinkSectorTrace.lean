module

public import Boltzmann.Estimates.ActualInitialLinkCompensation
public import Boltzmann.Estimates.ActualBottomSectorTrace
public import Boltzmann.Estimates.ActualCappedSectorConsumer
public import Boltzmann.Molecule.Definition73LiteralRealInputHistory
public import Boltzmann.Molecule.ActualMixedCommonScalar
public import Boltzmann.Molecule.ActualUnweightedFluxDomination

/-!
# The original initial-link factor stays inside the actual native trace

For paper (9.77)--(9.78), strengthen the existing one-sector compensation
without replacing its source: only the approximation/Gaussian factors
are bounded by the original localization coefficient. The SAME original
initial-link weight remains inside the SAME graph/event/clock trace.
No link factorization, physical realization, tail bound or native sharp
terminal estimate is assumed. UNCOMPILED ROOT draft.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualInitialLinkSectorTrace

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open ActualBottomLocalizationWeights ActualInitialLinkCompensation ActualBottomSectorTrace
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualMixedUnweightedTrace ActualUnweightedFluxDomination ActualMixedCommonScalar
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The original link factor evaluated on the SAME original normalized
bottom configuration, before or after any native word integration. -/
def originalInitialLinkWeight {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ≥0∞ :=
  ENNReal.ofReal (initialLinks.value
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      wf.lineEndWellFormed labels d (definition73BottomEndPhaseRestriction state.1)))

/-- Pointwise compensation on the actual full-real carrier, retaining
the original entire real strict-clock domain, including its zero sector. -/
theorem full_real_input_compensation_le_initialLink_mul_coefficient {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (inside : state ∈ originalBottomCellSector ctx data lowest alpha) :
    ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels
          ctx.parameters.tau ctx.data.fA initialLinks)
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state)) *
      ENNReal.ofReal (Real.exp (2 * gamma *
        ∑ bottom ∈ data.incidence.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2)) ≤
      originalInitialLinkWeight ctx data wf labels initialLinks state *
        bottomLocalizationCoefficient ctx data lowest alpha := by
  rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight]
  simp only [MeasurableEquiv.apply_symm_apply]
  split_ifs with inTime
  · have bound := literal_bottomWeight_compensation_le_initialLink_mul_coefficient
      ctx data wf lowest labels initialLinks alpha
      (definition73BottomEndPhaseRestriction state.1) gamma comparison inside
    have energyEq :
        (∑ bottom ∈ data.incidence.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2) =
          ∑ bottom : data.incidence.BottomEnd, ‖(state.1 bottom.1).2‖ ^ 2 :=
      Finset.sum_subtype data.incidence.bottomEndEdges (fun _ => Iff.rfl)
        (fun edge => ‖(state.1 edge).2‖ ^ 2)
    simpa only [energyEq, definition73BottomEndPhaseRestriction, originalInitialLinkWeight] using bound
  · simp only [ENNReal.ofReal_zero, zero_mul]
    exact bot_le

/-- The actual compensated J in one bottom sector is bounded by the SAME
coefficient times its original-link-weighted test. Coefficient finiteness is produced from
earlier actual P6.1, not assumed. The graph, dyadic end radii, event, real
clock domain and every native kernel/epsilon factor retain their order. -/
theorem sector_trace_le_coefficient_mul_initialLink_trace {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (ell : ℕ) (highest : data.layers.bounds.ellHi ≤ ell)
    (layer : ell ≤ ctx.layerCount)
    (h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (B T : ℝ) (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta B T ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ T)
    (tree : CutTree data wf) (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection)
    (theta : Angles selection d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (n : ↥data.incidence.endEdges → ℕ) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let base := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowest labels
        ctx.parameters.tau ctx.data.fA initialLinks) input)
    let radiusSector := {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ∀ edge : ↥data.incidence.endEdges, ‖(state.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge} ∩
        originalBottomCellSector ctx data lowest alpha
    let graph := fun state => (parameterProjection selection d theta, state) ∈
      readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
    let linkTest := fun obs : ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      if graph obs.2 then radiusSector.indicator (fun state =>
        if chart.symm state ∈ event ∧ (chart.symm state).2 ∈
            definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau
        then originalInitialLinkWeight ctx data wf labels initialLinks state else 0) obs.2 else 0
    normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        (fun obs => if graph obs.2 then radiusSector.indicator
          (fun state => event.indicator base (chart.symm state) *
            ENNReal.ofReal (Real.exp (2 * gamma *
              ∑ bottom ∈ data.incidence.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2))) obs.2
          else 0) ≤
      bottomLocalizationCoefficient ctx data lowest alpha *
        normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
          linkTest := by
  intro chart base radiusSector graph linkTest
  let coefficient := bottomLocalizationCoefficient ctx data lowest alpha
  have massBound := tsum_bottomLocalizationCoefficient_le_of_earlier ctx data wf lowest
    ell highest layer h61 B T gradientBound standing horizon
  have coefficientFinite : coefficient ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt ((ENNReal.le_tsum alpha).trans massBound)
      (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)))
  calc
    _ ≤ normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        (fun obs => coefficient * linkTest obs) := by
      apply normalizedUnweightedTracePairing_mono selection d ctx.parameters.epsilon
        full choices theta
      intro obs
      by_cases onGraph : graph obs.2
      · simp only [ite_eq_left onGraph, linkTest]
        by_cases inRadius : obs.2 ∈ radiusSector
        · simp only [Set.indicator_of_mem inRadius]
          by_cases member : chart.symm obs.2 ∈ event
          · rw [Set.indicator_of_mem member]
            by_cases inTime : (chart.symm obs.2).2 ∈
                definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau
            · have both : chart.symm obs.2 ∈ event ∧ (chart.symm obs.2).2 ∈
                  definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau :=
                ⟨member, inTime⟩
              simp only [ite_eq_left both]
              exact (full_real_input_compensation_le_initialLink_mul_coefficient ctx data wf full lowest
                labels initialLinks alpha gamma comparison obs.2 inRadius.2).trans_eq
                  (mul_comm _ _)
            · have vanishes : base (chart.symm obs.2) = 0 := by
                dsimp only [base, chart]
                rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight,
                  ite_eq_right inTime, ENNReal.ofReal_zero]
              rw [vanishes, zero_mul]
              exact bot_le
          · rw [Set.indicator_of_notMem member, zero_mul]
            exact bot_le
        · rw [Set.indicator_of_notMem inRadius]
          exact bot_le
      · simp only [ite_eq_right onGraph]
        exact bot_le
    _ = _ := normalizedUnweightedTracePairing_const_mul selection d ctx.parameters.epsilon
      coefficient coefficientFinite full choices theta linkTest

/-- The SAME original capped literal input keeps its initial-link weight
inside the actual graph/sector/clock/cap/dyadic/event trace. No kernel or
event-weight correspondence premise is supplied. -/
theorem capped_sector_trace_le_coefficient_mul_initialLink_trace {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (ell : ℕ) (highest : data.layers.bounds.ellHi ≤ ell) (layer : ell ≤ ctx.layerCount)
    (h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (B T : ℝ) (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta B T ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ T)
    {tree : CutTree data wf} (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection)
    (theta : Angles selection d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (n : ↥data.incidence.endEdges → ℕ) (L : ℝ) :
    normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        (ActualCappedSectorConsumer.cappedSectorLiteralTest ctx data wf full lowest
          labels initialLinks alpha gamma selection choices orientations theta presentations
          event n L) ≤
      bottomLocalizationCoefficient ctx data lowest alpha *
        normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
          (fun obs => (ActualCappedSectorConsumer.originalCappedSector ctx data wf full
            lowest alpha selection choices orientations theta presentations event n L).indicator
              (originalInitialLinkWeight ctx data wf labels initialLinks) obs.2) := by
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let radiusSector := {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
    ∀ edge : ↥data.incidence.endEdges, ‖(state.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge} ∩
      originalBottomCellSector ctx data lowest alpha
  let unitTest := fun obs : ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    if (parameterProjection selection d theta, obs.2) ∈
        readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
    then radiusSector.indicator (fun state =>
      if chart.symm state ∈ event ∩ ActualLiteralCapEvent.fullAllEdgeVelocityCap full d L ∧
          (chart.symm state).2 ∈ definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau
      then (1 : ℝ≥0∞) else 0) obs.2 else 0
  let linkTest := fun obs : ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    if (parameterProjection selection d theta, obs.2) ∈
        readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
    then radiusSector.indicator (fun state =>
      if chart.symm state ∈ event ∩ ActualLiteralCapEvent.fullAllEdgeVelocityCap full d L ∧
          (chart.symm state).2 ∈ definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau
      then originalInitialLinkWeight ctx data wf labels initialLinks state else 0) obs.2 else 0
  have unitEq : unitTest = fun obs =>
      (ActualCappedSectorConsumer.originalCappedSector ctx data wf full lowest alpha selection
        choices orientations theta presentations event n L).indicator
          (fun _ => (1 : ℝ≥0∞)) obs.2 := by
    funext obs
    exact ActualCappedSectorConsumer.capped_sector_unit_indicator_eq ctx data wf full lowest
      alpha selection choices orientations theta presentations event n L obs.2
  have linkEq : linkTest = fun obs =>
      (ActualCappedSectorConsumer.originalCappedSector ctx data wf full lowest alpha selection
        choices orientations theta presentations event n L).indicator
          (originalInitialLinkWeight ctx data wf labels initialLinks) obs.2 := by
    funext obs
    have factor : linkTest obs = unitTest obs *
        originalInitialLinkWeight ctx data wf labels initialLinks obs.2 := by
      simp only [linkTest, unitTest, Set.indicator_apply]
      split_ifs <;> simp only [zero_mul, one_mul]
    rw [factor, unitEq]
    dsimp only
    by_cases inside : obs.2 ∈ ActualCappedSectorConsumer.originalCappedSector ctx data wf full
        lowest alpha selection choices orientations theta presentations event n L
    · rw [Set.indicator_of_mem inside, Set.indicator_of_mem inside, one_mul]
    · rw [Set.indicator_of_notMem inside, Set.indicator_of_notMem inside, zero_mul]
  have compensated := sector_trace_le_coefficient_mul_initialLink_trace ctx data wf full
    lowest labels initialLinks alpha gamma comparison ell highest layer h61 B T
    gradientBound standing horizon tree selection choices orientations theta presentations
    (event ∩ ActualLiteralCapEvent.fullAllEdgeVelocityCap full d L) n
  dsimp only at compensated
  have exactSource : normalizedUnweightedTracePairing selection choices full d
      ctx.parameters.epsilon theta
      (ActualCappedSectorConsumer.cappedSectorLiteralTest ctx data wf full lowest
        labels initialLinks alpha gamma selection choices orientations theta presentations
        event n L) ≤ bottomLocalizationCoefficient ctx data lowest alpha *
      normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        linkTest := by
    convert compensated using 1
    congr 2
    apply congrArg (fun test => bottomLocalizationCoefficient ctx data lowest alpha *
      normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta test)
    funext obs
    simp only [linkTest, chart, radiusSector, Set.indicator_apply]
    split_ifs <;> rfl
  rw [linkEq] at exactSource
  exact exactSource

end

end Boltzmann.Estimates.ActualInitialLinkSectorTrace
