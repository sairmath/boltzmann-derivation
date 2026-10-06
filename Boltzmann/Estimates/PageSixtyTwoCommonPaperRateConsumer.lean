module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.PageSixtyTwoCommonFinalRateAllocation
public import Boltzmann.Estimates.PageSixtyTwoCommonFinalRateClosure
public import Boltzmann.Estimates.PageSixtyTwoCommonPaperRateThreshold
public import Boltzmann.Estimates.PageSixtyTwoCommonRemainderL1Boundary
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Molecule.AssociatedTransport
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Statistical.CorrelationError

/-!
# Consume the canonical common allocation at selected final time

This module combines the canonical common allocation threshold with the
representation-neutral final assembly.  The former public endpoints keep the
all-dimensional common remainder L1 boundary and every measurability,
pointwise-finiteness, unit-mass, flow, and Maxwellian premise explicit after
the threshold.  The appended cores delete only explicit `fA` measurability
and pointwise solution finiteness by using the minimal final-rate closure;
all other premises remain explicit.  Their generated-evolution conclusion is
the equation-(1.18) correlation error at the selected final time, with
exponent `paperTheta d = paperThetaZero d / 2`.

The complete inherited source map is equation (1.18) on printed page 6;
Definition 1.6 and equations (1.32), (1.34) on printed page 14;
Proposition 3.25 and equations (3.14)--(3.19) on printed pages 33--34;
Proposition 5.16 on printed page 49; Propositions 6.1--6.3 and equations
(6.1)--(6.5) on printed page 61; and Steps 1--5 on printed page 62.  The
positive minimum threshold is Lean-derived and is not stated verbatim in the
paper.  The common Step-2 factor `2` from equation (3.19) remains unchanged.

The almost-everywhere finiteness reduction is Lean-derived: it neither
strengthens a representative pointwise nor removes the supplied
measurability or exact unit-mass premise.

The threshold still fixes the dimension, layer count, width bound, beta,
Maxwellian amplitude, and `Cstar 14` before later common contexts and analytic
data.  The bounded-width theorem does not construct the width comparison;
the exact-width theorem is its forward equality specialization.  No
declaration constructs a context or family, proves the common remainder
premise, inverts the allocation's aggregate inequality, reconstructs Formulae,
covers zero time, establishes uniformity in time or later paper inputs, proves
Proposition 5.18, or proves Theorem 1.  It assumes exactly `2 <= d`, with no
upper-dimensional or lattice-cover premise.  The real Maxwellian amplitude
remains under `ENNReal.ofReal`; no sign or actual-bound identification is
manufactured.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule Boltzmann.Kinetic
open scoped ENNReal NNReal

noncomputable section

/-- The canonical bounded-width common threshold reaches the paper exponent
for every later supplied representation-neutral estimate package and exact
common remainder boundary. -/
theorem exists_pos_commonCorrelationErrorL1_selectedFinalTime_le_paperTheta_boundedWidth_of_remainderL1
    (d L : ℕ) (tauMax : PositiveLayerWidth)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htauMax_one : (((tauMax.1 : NNReal) : ℝ)) < 1)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateCommonContext d,
        ctx.layerCount = L →
        (((ctx.parameters.tau.1 : NNReal) : ℝ)) ≤
          (((tauMax.1 : NNReal) : ℝ)) →
        ctx.beta = beta →
        ctx.Cstar 14 = Cstar14 →
        ctx.parameters.epsilon ≤ ε₀ →
        RepresentationNeutralMainEstimates ctx →
          ∀ (initial : Proposition325InitialLaw d ctx.parameters)
            (originalFlow : Proposition325OriginalFlowRealization d),
            ctx.data.MatchesOriginalFlow initial originalFlow →
            ∀ s : ℕ, 1 ≤ s →
              (s : ℝ) ≤ |Real.log ctx.parameters.epsilon| →
              (∀ ell : ℕ,
                AEMeasurable
                  (fun z : PaperConfiguration d s ↦
                    ENNReal.ofReal
                      |ctx.data.errorOne s
                        (ctx.parameters.layerTime ell) z|) volume) →
              AEMeasurable
                (ctx.data.truncatedCorrelation s ctx.parameters.finalTime)
                volume →
              Measurable
                (ctx.data.fA
                  (ctx.parameters.layerTime ctx.layerCount)) →
              (∀ H : PaperLabelSubset s, H.1.Nonempty →
                Measurable
                  (ctx.data.cumulant H.1
                    (ctx.parameters.layerTime ctx.layerCount))) →
              CommonProposition61L1RemainderBoundAt ctx ctx.layerCount →
              Measurable (ctx.solution (ctx.time ctx.layerCount)) →
              (∀ z : Boltzmann.PhasePoint d,
                ctx.solution (ctx.time ctx.layerCount) z ≠ ⊤) →
              (∫⁻ z : Boltzmann.PhasePoint d,
                ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1 →
              essSup (fun z : Boltzmann.PhasePoint d ↦
                maxwellianWeight (2 * ctx.beta) z *
                  ctx.solution (ctx.time ctx.layerCount) z) volume ≤
                ENNReal.ofReal maxwellianA →
              Boltzmann.Statistical.correlationErrorL1
                  ctx.parameters.epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two
                    ctx.parameters.epsilon_positive
                    initial.oneParticleDensity)
                  s ctx.parameters.finalTime
                  (ctx.solution (ctx.time ctx.layerCount)) ≤
                ENNReal.ofReal
                  (Real.rpow ctx.parameters.epsilon
                    (paperThetaZero d / 2)) := by
  obtain ⟨ε₀, hε₀, hallocation⟩ :=
    exists_pos_commonFinalLayerPaperRateAllocation_boundedWidth_paperRates
      d L tauMax beta maxwellianA Cstar14 hd hL htauMax_one hbeta hCstar14
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTauMax hctxBeta hctxCstar hctxEpsilon estimates
    initial originalFlow hflow s hs1 hslog hmeasErrorOne hmeasTruncated
    hmeasFA hmeasCumulant hremainder hmeasSolution hfiniteSolution
    hmassSolution hmaxwellian
  obtain ⟨allocation⟩ :=
    hallocation ctx hctxL hctxTauMax hctxBeta hctxCstar hctxEpsilon s hslog
  have hsA : s ≤ ctx.parameters.A ctx.layerCount :=
    (ctx.parameters.A_terminal_spec s).2 hslog
  exact
    estimates.finalLayerCorrelationErrorL1_le_epsilonPower_of_explicitBudgetClosure_of_remainderL1
      hflow hs1 hsA hmeasErrorOne hmeasTruncated hmeasFA hmeasCumulant
      hremainder hmeasSolution hfiniteSolution hmassSolution hmaxwellian
      allocation.to_explicitBudgetClosureAtPaperTheta

/-- Taking the fixed positive width itself as the upper bound gives the exact-
width canonical common selected-final-time endpoint. -/
theorem exists_pos_commonCorrelationErrorL1_selectedFinalTime_le_paperTheta_fixedScales_of_remainderL1
    (d L : ℕ) (tau : PositiveLayerWidth)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htau_one : (((tau.1 : NNReal) : ℝ)) < 1)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateCommonContext d,
        ctx.layerCount = L →
        ctx.parameters.tau = tau →
        ctx.beta = beta →
        ctx.Cstar 14 = Cstar14 →
        ctx.parameters.epsilon ≤ ε₀ →
        RepresentationNeutralMainEstimates ctx →
          ∀ (initial : Proposition325InitialLaw d ctx.parameters)
            (originalFlow : Proposition325OriginalFlowRealization d),
            ctx.data.MatchesOriginalFlow initial originalFlow →
            ∀ s : ℕ, 1 ≤ s →
              (s : ℝ) ≤ |Real.log ctx.parameters.epsilon| →
              (∀ ell : ℕ,
                AEMeasurable
                  (fun z : PaperConfiguration d s ↦
                    ENNReal.ofReal
                      |ctx.data.errorOne s
                        (ctx.parameters.layerTime ell) z|) volume) →
              AEMeasurable
                (ctx.data.truncatedCorrelation s ctx.parameters.finalTime)
                volume →
              Measurable
                (ctx.data.fA
                  (ctx.parameters.layerTime ctx.layerCount)) →
              (∀ H : PaperLabelSubset s, H.1.Nonempty →
                Measurable
                  (ctx.data.cumulant H.1
                    (ctx.parameters.layerTime ctx.layerCount))) →
              CommonProposition61L1RemainderBoundAt ctx ctx.layerCount →
              Measurable (ctx.solution (ctx.time ctx.layerCount)) →
              (∀ z : Boltzmann.PhasePoint d,
                ctx.solution (ctx.time ctx.layerCount) z ≠ ⊤) →
              (∫⁻ z : Boltzmann.PhasePoint d,
                ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1 →
              essSup (fun z : Boltzmann.PhasePoint d ↦
                maxwellianWeight (2 * ctx.beta) z *
                  ctx.solution (ctx.time ctx.layerCount) z) volume ≤
                ENNReal.ofReal maxwellianA →
              Boltzmann.Statistical.correlationErrorL1
                  ctx.parameters.epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two
                    ctx.parameters.epsilon_positive
                    initial.oneParticleDensity)
                  s ctx.parameters.finalTime
                  (ctx.solution (ctx.time ctx.layerCount)) ≤
                ENNReal.ofReal
                  (Real.rpow ctx.parameters.epsilon
                    (paperThetaZero d / 2)) := by
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_commonCorrelationErrorL1_selectedFinalTime_le_paperTheta_boundedWidth_of_remainderL1
      d L tau beta maxwellianA Cstar14 hd hL htau_one hbeta hCstar14
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTau hctxBeta hctxCstar hctxEpsilon
  exact hall ctx hctxL (by rw [hctxTau]) hctxBeta hctxCstar hctxEpsilon

/-- The bounded-width endpoint consumes the minimal common final-rate
closure, deleting only explicit `fA` measurability and pointwise solution
finiteness. -/
theorem exists_pos_commonCorrelationErrorL1_selectedFinalTime_le_paperTheta_boundedWidth_of_remainderL1_core
    (d L : ℕ) (tauMax : PositiveLayerWidth)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htauMax_one : (((tauMax.1 : NNReal) : ℝ)) < 1)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateCommonContext d,
        ctx.layerCount = L →
        (((ctx.parameters.tau.1 : NNReal) : ℝ)) ≤
          (((tauMax.1 : NNReal) : ℝ)) →
        ctx.beta = beta →
        ctx.Cstar 14 = Cstar14 →
        ctx.parameters.epsilon ≤ ε₀ →
        RepresentationNeutralMainEstimates ctx →
          ∀ (initial : Proposition325InitialLaw d ctx.parameters)
            (originalFlow : Proposition325OriginalFlowRealization d),
            ctx.data.MatchesOriginalFlow initial originalFlow →
            ∀ s : ℕ, 1 ≤ s →
              (s : ℝ) ≤ |Real.log ctx.parameters.epsilon| →
              (∀ ell : ℕ,
                AEMeasurable
                  (fun z : PaperConfiguration d s ↦
                    ENNReal.ofReal
                      |ctx.data.errorOne s
                        (ctx.parameters.layerTime ell) z|) volume) →
              AEMeasurable
                (ctx.data.truncatedCorrelation s ctx.parameters.finalTime)
                volume →
              (∀ H : PaperLabelSubset s, H.1.Nonempty →
                Measurable
                  (ctx.data.cumulant H.1
                    (ctx.parameters.layerTime ctx.layerCount))) →
              CommonProposition61L1RemainderBoundAt ctx ctx.layerCount →
              Measurable (ctx.solution (ctx.time ctx.layerCount)) →
              (∫⁻ z : Boltzmann.PhasePoint d,
                ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1 →
              essSup (fun z : Boltzmann.PhasePoint d ↦
                maxwellianWeight (2 * ctx.beta) z *
                  ctx.solution (ctx.time ctx.layerCount) z) volume ≤
                ENNReal.ofReal maxwellianA →
              Boltzmann.Statistical.correlationErrorL1
                  ctx.parameters.epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two
                    ctx.parameters.epsilon_positive
                    initial.oneParticleDensity)
                  s ctx.parameters.finalTime
                  (ctx.solution (ctx.time ctx.layerCount)) ≤
                ENNReal.ofReal
                  (Real.rpow ctx.parameters.epsilon
                    (paperThetaZero d / 2)) := by
  obtain ⟨ε₀, hε₀, hallocation⟩ :=
    exists_pos_commonFinalLayerPaperRateAllocation_boundedWidth_paperRates
      d L tauMax beta maxwellianA Cstar14 hd hL htauMax_one hbeta hCstar14
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTauMax hctxBeta hctxCstar hctxEpsilon estimates
    initial originalFlow hflow s hs1 hslog hmeasErrorOne hmeasTruncated
    hmeasCumulant hremainder hmeasSolution hmassSolution hmaxwellian
  obtain ⟨allocation⟩ :=
    hallocation ctx hctxL hctxTauMax hctxBeta hctxCstar hctxEpsilon s hslog
  have hsA : s ≤ ctx.parameters.A ctx.layerCount :=
    (ctx.parameters.A_terminal_spec s).2 hslog
  exact
    estimates.finalLayerCorrelationErrorL1_le_epsilonPower_of_explicitBudgetClosure_of_remainderL1_core
      hflow hs1 hsA hmeasErrorOne hmeasTruncated hmeasCumulant hremainder
      hmeasSolution hmassSolution hmaxwellian
      allocation.to_explicitBudgetClosureAtPaperTheta

/-- The fixed-width core is the forward equality specialization of the
minimal bounded-width endpoint. -/
theorem exists_pos_commonCorrelationErrorL1_selectedFinalTime_le_paperTheta_fixedScales_of_remainderL1_core
    (d L : ℕ) (tau : PositiveLayerWidth)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htau_one : (((tau.1 : NNReal) : ℝ)) < 1)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateCommonContext d,
        ctx.layerCount = L →
        ctx.parameters.tau = tau →
        ctx.beta = beta →
        ctx.Cstar 14 = Cstar14 →
        ctx.parameters.epsilon ≤ ε₀ →
        RepresentationNeutralMainEstimates ctx →
          ∀ (initial : Proposition325InitialLaw d ctx.parameters)
            (originalFlow : Proposition325OriginalFlowRealization d),
            ctx.data.MatchesOriginalFlow initial originalFlow →
            ∀ s : ℕ, 1 ≤ s →
              (s : ℝ) ≤ |Real.log ctx.parameters.epsilon| →
              (∀ ell : ℕ,
                AEMeasurable
                  (fun z : PaperConfiguration d s ↦
                    ENNReal.ofReal
                      |ctx.data.errorOne s
                        (ctx.parameters.layerTime ell) z|) volume) →
              AEMeasurable
                (ctx.data.truncatedCorrelation s ctx.parameters.finalTime)
                volume →
              (∀ H : PaperLabelSubset s, H.1.Nonempty →
                Measurable
                  (ctx.data.cumulant H.1
                    (ctx.parameters.layerTime ctx.layerCount))) →
              CommonProposition61L1RemainderBoundAt ctx ctx.layerCount →
              Measurable (ctx.solution (ctx.time ctx.layerCount)) →
              (∫⁻ z : Boltzmann.PhasePoint d,
                ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1 →
              essSup (fun z : Boltzmann.PhasePoint d ↦
                maxwellianWeight (2 * ctx.beta) z *
                  ctx.solution (ctx.time ctx.layerCount) z) volume ≤
                ENNReal.ofReal maxwellianA →
              Boltzmann.Statistical.correlationErrorL1
                  ctx.parameters.epsilon
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two
                    ctx.parameters.epsilon_positive
                    initial.oneParticleDensity)
                  s ctx.parameters.finalTime
                  (ctx.solution (ctx.time ctx.layerCount)) ≤
                ENNReal.ofReal
                  (Real.rpow ctx.parameters.epsilon
                    (paperThetaZero d / 2)) := by
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_commonCorrelationErrorL1_selectedFinalTime_le_paperTheta_boundedWidth_of_remainderL1_core
      d L tau beta maxwellianA Cstar14 hd hL htau_one hbeta hCstar14
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTau hctxBeta hctxCstar hctxEpsilon
  exact hall ctx hctxL (by rw [hctxTau]) hctxBeta hctxCstar hctxEpsilon

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.exists_pos_commonCorrelationErrorL1_selectedFinalTime_le_paperTheta_boundedWidth_of_remainderL1
#print axioms Boltzmann.Estimates.exists_pos_commonCorrelationErrorL1_selectedFinalTime_le_paperTheta_fixedScales_of_remainderL1
#print axioms Boltzmann.Estimates.exists_pos_commonCorrelationErrorL1_selectedFinalTime_le_paperTheta_boundedWidth_of_remainderL1_core
#print axioms Boltzmann.Estimates.exists_pos_commonCorrelationErrorL1_selectedFinalTime_le_paperTheta_fixedScales_of_remainderL1_core
