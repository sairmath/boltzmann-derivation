module

public import Boltzmann.Estimates.PageSixtyTwoPaperRateThreshold
public import Boltzmann.Main.FinalLayerRateBridge

/-!
# Rate-free bounded-width and fixed thresholds for the selected-time Main error

The exact page-62 intermediate exponent supplies all four scalar allocation
rates and their seven strict gaps before the selected-final-time Main bridge is
applied.  Thus these endpoints are rate-free only in the precise sense that
those rate and gap binders disappear.  The bounded-width theorem fixes an
upper positive width before the threshold, then quantifies each compatible
context and its actual-width comparison afterward.  The previous exact-width
interfaces remain available unchanged.  Every analytic or representation
premise is later still, so `epsilon_0` cannot depend on those contexts or proof
objects.

This module does not choose the upper width, construct its relation to a later
actual width, choose the other fixed inputs, construct a `MainEstimateContext`,
`MainEstimates`, an original-flow match, measurability, finiteness, mass, or a
Maxwellian estimate.  It does not prove an all-dimensional Step-3 remainder
boundary: both remainder endpoints keep that boundary explicit.  No
bounded-width cover wrapper is introduced here.  Only the pre-existing
fixed-width compatibility wrapper derives the boundary from its visible
lattice-cover and Proposition-6.1 premises.  No sign condition on
`maxwellianA` is manufactured: a paper-facing caller still owes `0 <= A` and
the proof that `A` is the actual Maxwellian bound.  The theorems also do not
prove `tau = t_fin / L`, cover `t = 0`, construct a uniform-time context
family, or establish that the fixed inputs have only Theorem 1's allowed
threshold dependencies.  Their conclusions concern only the generated
evolution at the selected final time of each supplied compatible context.
-/

@[expose] public section

namespace Boltzmann.Main

open MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-! ## Bounded-width canonical-rate remainder endpoint -/

/-- The canonical page-62 rate gives one threshold for every later compatible
context whose actual positive width is at most the fixed upper width.  The
width relation and exact final-layer remainder boundary remain explicit later
premises.  This theorem constructs neither, proves no `tau = t_fin / L`
identity, and supplies no zero-time or uniform-time family. -/
theorem exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_boundedWidth_paperRates_of_remainderL1
    (d L : ℕ) (tauMax : PositiveLayerWidth)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htauMax_one : (((tauMax.1 : NNReal) : ℝ)) < 1)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : Boltzmann.Estimates.MainEstimateContext d,
        ctx.layerCount = L →
        (((ctx.parameters.tau.1 : NNReal) : ℝ)) ≤
          (((tauMax.1 : NNReal) : ℝ)) →
        ctx.beta = beta →
        ctx.Cstar 14 = Cstar14 →
        ctx.parameters.epsilon ≤ ε₀ →
        ∀ (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop),
          Boltzmann.Estimates.MainEstimates ctx →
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
              Boltzmann.Estimates.Proposition61L1RemainderBoundAt
                ctx ctx.layerCount →
              Measurable (ctx.solution (ctx.time ctx.layerCount)) →
              (∀ z : Boltzmann.PhasePoint d,
                ctx.solution (ctx.time ctx.layerCount) z ≠ ⊤) →
              (∫⁻ z : Boltzmann.PhasePoint d,
                ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1 →
              essSup (fun z : Boltzmann.PhasePoint d ↦
                maxwellianWeight (2 * ctx.beta) z *
                  ctx.solution (ctx.time ctx.layerCount) z) volume ≤
                ENNReal.ofReal maxwellianA →
              (concreteMainStatementModel gradientBound).correlationError
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two
                    ctx.parameters.epsilon_positive
                    initial.oneParticleDensity)
                  ctx.parameters.epsilon s (ctx.time ctx.layerCount)
                  (fun z ↦ initial.oneParticleDensity z) ctx.solution ≤
                Real.rpow ctx.parameters.epsilon (paperTheta d) := by
  obtain ⟨ε₀, hε₀, hallocation⟩ :=
    Boltzmann.Estimates.exists_pos_finalLayerPaperRateAllocation_boundedWidth_paperRates
      d L tauMax beta maxwellianA Cstar14 hd hL htauMax_one hbeta hCstar14
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTauMax hctxBeta hctxCstar hctxEpsilon
    gradientBound estimates initial originalFlow hflow s hs1 hslog
    hmeasErrorOne hmeasTruncated hmeasFA hmeasCumulant hremainder
    hmeasSolution hfiniteSolution hmassSolution hmaxwellian
  obtain ⟨allocation⟩ :=
    hallocation ctx hctxL hctxTauMax hctxBeta hctxCstar hctxEpsilon s hslog
  exact
    concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_of_rateAllocation_of_remainderL1
      gradientBound estimates hflow hs1 hslog hmeasErrorOne
      hmeasTruncated hmeasFA hmeasCumulant hremainder hmeasSolution
      hfiniteSolution hmassSolution hmaxwellian allocation

/-- The canonical page-62 rate removes all arbitrary rate and gap binders from
the exact fixed-scale selected-final-time Main threshold.  The threshold still
precedes the compatible context and every analytic and representation
premise. -/
theorem exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_fixedScales_paperRates_of_remainderL1
    (d L : ℕ) (tau : PositiveLayerWidth)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htau_one : (((tau.1 : NNReal) : ℝ)) < 1)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : Boltzmann.Estimates.MainEstimateContext d,
        ctx.layerCount = L →
        ctx.parameters.tau = tau →
        ctx.beta = beta →
        ctx.Cstar 14 = Cstar14 →
        ctx.parameters.epsilon ≤ ε₀ →
        ∀ (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop),
          Boltzmann.Estimates.MainEstimates ctx →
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
              Boltzmann.Estimates.Proposition61L1RemainderBoundAt
                ctx ctx.layerCount →
              Measurable (ctx.solution (ctx.time ctx.layerCount)) →
              (∀ z : Boltzmann.PhasePoint d,
                ctx.solution (ctx.time ctx.layerCount) z ≠ ⊤) →
              (∫⁻ z : Boltzmann.PhasePoint d,
                ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1 →
              essSup (fun z : Boltzmann.PhasePoint d ↦
                maxwellianWeight (2 * ctx.beta) z *
                  ctx.solution (ctx.time ctx.layerCount) z) volume ≤
                ENNReal.ofReal maxwellianA →
              (concreteMainStatementModel gradientBound).correlationError
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two
                    ctx.parameters.epsilon_positive
                    initial.oneParticleDensity)
                  ctx.parameters.epsilon s (ctx.time ctx.layerCount)
                  (fun z ↦ initial.oneParticleDensity z) ctx.solution ≤
                Real.rpow ctx.parameters.epsilon (paperTheta d) := by
  obtain ⟨ε₀, hε₀, hallocation⟩ :=
    Boltzmann.Estimates.exists_pos_finalLayerPaperRateAllocation_fixedScales_paperRates
      d L tau beta maxwellianA Cstar14 hd hL htau_one hbeta hCstar14
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTau hctxBeta hctxCstar hctxEpsilon
    gradientBound estimates initial originalFlow hflow s hs1 hslog
    hmeasErrorOne hmeasTruncated hmeasFA hmeasCumulant hremainder
    hmeasSolution hfiniteSolution hmassSolution hmaxwellian
  obtain ⟨allocation⟩ :=
    hallocation ctx hctxL hctxTau hctxBeta hctxCstar hctxEpsilon s hslog
  exact
    concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_of_rateAllocation_of_remainderL1
      gradientBound estimates hflow hs1 hslog hmeasErrorOne
      hmeasTruncated hmeasFA hmeasCumulant hremainder hmeasSolution
      hfiniteSolution hmassSolution hmaxwellian allocation

/-- The original lattice-cover interface to the canonical paper-rate
threshold.  It constructs the exact final-layer remainder boundary and calls
the generalized theorem. -/
theorem exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_fixedScales_paperRates
    (d L : ℕ) (tau : PositiveLayerWidth)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htau_one : (((tau.1 : NNReal) : ℝ)) < 1)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : Boltzmann.Estimates.MainEstimateContext d,
        ctx.layerCount = L →
        ctx.parameters.tau = tau →
        ctx.beta = beta →
        ctx.Cstar 14 = Cstar14 →
        ctx.parameters.epsilon ≤ ε₀ →
        ∀ (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop),
          Boltzmann.Estimates.MainEstimates ctx →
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
              Boltzmann.Estimates.LatticeBallsCover d →
              Measurable (ctx.solution (ctx.time ctx.layerCount)) →
              (∀ z : Boltzmann.PhasePoint d,
                ctx.solution (ctx.time ctx.layerCount) z ≠ ⊤) →
              (∫⁻ z : Boltzmann.PhasePoint d,
                ctx.solution (ctx.time ctx.layerCount) z ∂volume) = 1 →
              essSup (fun z : Boltzmann.PhasePoint d ↦
                maxwellianWeight (2 * ctx.beta) z *
                  ctx.solution (ctx.time ctx.layerCount) z) volume ≤
                ENNReal.ofReal maxwellianA →
              (concreteMainStatementModel gradientBound).correlationError
                  (Boltzmann.Statistical.originalGrandCanonicalEvolution
                    originalFlow.regularity
                    originalFlow.dimension_at_least_two
                    ctx.parameters.epsilon_positive
                    initial.oneParticleDensity)
                  ctx.parameters.epsilon s (ctx.time ctx.layerCount)
                  (fun z ↦ initial.oneParticleDensity z) ctx.solution ≤
                Real.rpow ctx.parameters.epsilon (paperTheta d) := by
  obtain ⟨ε₀, hε₀, hboundary⟩ :=
    exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_fixedScales_paperRates_of_remainderL1
      d L tau beta maxwellianA Cstar14 hd hL htau_one hbeta hCstar14
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTau hctxBeta hctxCstar hctxEpsilon
    gradientBound estimates initial originalFlow hflow s hs1 hslog
    hmeasErrorOne hmeasTruncated hmeasFA hmeasCumulant hcov
    hmeasSolution hfiniteSolution hmassSolution hmaxwellian
  have h61Final : Boltzmann.Estimates.Proposition61At ctx ctx.layerCount :=
    estimates.proposition61 ctx.layerCount le_rfl
  exact
    hboundary ctx hctxL hctxTau hctxBeta hctxCstar hctxEpsilon
      gradientBound estimates initial originalFlow hflow s hs1 hslog
      hmeasErrorOne hmeasTruncated hmeasFA hmeasCumulant
      (Boltzmann.Estimates.proposition61L1RemainderBoundAt_of_latticeBallsCover
        hcov h61Final)
      hmeasSolution hfiniteSolution hmassSolution hmaxwellian

end

end Boltzmann.Main
