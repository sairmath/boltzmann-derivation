module

public import Boltzmann.Estimates.PageSixtyTwoCommonRateThreshold
public import Boltzmann.Main.FinalLayerRateBridge

/-!
# Bounded-width and fixed common thresholds for the selected-final-time error

This module first chooses the common scalar threshold from fixed dimension,
layer count, an upper positive width, and fixed allocation rates.  In the
bounded-width endpoint, every compatible `MainEstimateContext` is quantified
after that threshold and its actual-width comparison with the upper width is
then explicit.  Every analytic and representation premise is quantified after
the context.  The previous exact-width interfaces remain available unchanged.
The resulting rate allocation is consumed by the existing exact
selected-final-time concrete Main bridge.

No sign condition on `maxwellianA` is manufactured here: the scalar Step-5
budget uses `ENNReal.ofReal maxwellianA`, while the exact Maxwellian estimate
remains a later premise.  A paper-facing caller must still supply `0 <= A` and
prove that this `A` is the actual bound required by Theorem 1.

This module does not choose the upper width, construct its relation to a later
actual width, construct a `MainEstimateContext`, `MainEstimates`, an
original-flow match, measurability, finiteness, mass, or Maxwellian premises.
It does not prove an all-dimensional Step-3 remainder boundary: both remainder
endpoints keep that boundary explicit.  No bounded-width cover wrapper is
introduced here.  Only the pre-existing fixed-width compatibility wrapper
derives the boundary from its visible lattice-cover and Proposition-6.1
premises.  The module does not select the other paper parameters or allocation
rates, prove `tau = t_fin / L`, cover `t = 0`, construct a context family
uniform over time, or establish Theorem 1 with its allowed threshold
dependencies.  Its conclusion concerns only the generated evolution at the
selected final time of each supplied compatible context.
-/

@[expose] public section

namespace Boltzmann.Main

open MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-! ## Bounded-width remainder endpoint -/

/-- Fixed scalar inputs and a positive upper width below one give one threshold
for every later compatible context whose actual width is at most that bound.
The width comparison, context, and exact final-layer remainder boundary remain
later premises.  This theorem constructs none of them, proves no
`tau = t_fin / L` identity, and supplies no zero-time or uniform-time family. -/
theorem exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_boundedWidth_of_remainderL1
    (d L : ℕ) (tauMax : PositiveLayerWidth)
    (beta maxwellianA Cstar14 : ℝ)
    (stepFourRate stepTwoRate stepThreeRate stepFiveRate : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htauMax_one : (((tauMax.1 : NNReal) : ℝ)) < 1)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14)
    (hstepFourPaper : paperThetaZero d / 2 < stepFourRate)
    (hstepTwoPaper : paperThetaZero d / 2 < stepTwoRate)
    (hstepThreePaper : paperThetaZero d / 2 < stepThreeRate)
    (hstepFivePaper : paperThetaZero d / 2 < stepFiveRate)
    (hstepFourSource : stepFourRate <
      Boltzmann.Estimates.mainEstimateBaseExponent d)
    (hstepThreeSource : stepThreeRate < 9 / 10 * paperThetaZero d)
    (hstepFiveSource : stepFiveRate < (d : ℝ)) :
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
    Boltzmann.Estimates.exists_pos_finalLayerPaperRateAllocation_boundedWidth
      d L tauMax beta maxwellianA Cstar14 stepFourRate stepTwoRate
      stepThreeRate stepFiveRate hd hL htauMax_one hbeta hCstar14
      hstepFourPaper hstepTwoPaper hstepThreePaper hstepFivePaper
      hstepFourSource hstepThreeSource hstepFiveSource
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

/-- Fixed scalar scales and rate gaps give one threshold for the exact
selected-final-time concrete correlation error.  The threshold precedes every
compatible context and all later analytic and representation premises. -/
theorem exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_fixedScales_of_remainderL1
    (d L : ℕ) (tau : PositiveLayerWidth)
    (beta maxwellianA Cstar14 : ℝ)
    (stepFourRate stepTwoRate stepThreeRate stepFiveRate : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htau_one : (((tau.1 : NNReal) : ℝ)) < 1)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14)
    (hstepFourPaper : paperThetaZero d / 2 < stepFourRate)
    (hstepTwoPaper : paperThetaZero d / 2 < stepTwoRate)
    (hstepThreePaper : paperThetaZero d / 2 < stepThreeRate)
    (hstepFivePaper : paperThetaZero d / 2 < stepFiveRate)
    (hstepFourSource : stepFourRate <
      Boltzmann.Estimates.mainEstimateBaseExponent d)
    (hstepThreeSource : stepThreeRate < 9 / 10 * paperThetaZero d)
    (hstepFiveSource : stepFiveRate < (d : ℝ)) :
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
    Boltzmann.Estimates.exists_pos_finalLayerPaperRateAllocation_fixedScales
      d L tau beta maxwellianA Cstar14 stepFourRate stepTwoRate
      stepThreeRate stepFiveRate hd hL htau_one hbeta hCstar14
      hstepFourPaper hstepTwoPaper hstepThreePaper hstepFivePaper
      hstepFourSource hstepThreeSource hstepFiveSource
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

/-- The original lattice-cover interface to the fixed-scale threshold.  It is
a thin wrapper that constructs the final-layer remainder boundary from the
cover and the supplied Proposition-6.1 estimate. -/
theorem exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_fixedScales
    (d L : ℕ) (tau : PositiveLayerWidth)
    (beta maxwellianA Cstar14 : ℝ)
    (stepFourRate stepTwoRate stepThreeRate stepFiveRate : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htau_one : (((tau.1 : NNReal) : ℝ)) < 1)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14)
    (hstepFourPaper : paperThetaZero d / 2 < stepFourRate)
    (hstepTwoPaper : paperThetaZero d / 2 < stepTwoRate)
    (hstepThreePaper : paperThetaZero d / 2 < stepThreeRate)
    (hstepFivePaper : paperThetaZero d / 2 < stepFiveRate)
    (hstepFourSource : stepFourRate <
      Boltzmann.Estimates.mainEstimateBaseExponent d)
    (hstepThreeSource : stepThreeRate < 9 / 10 * paperThetaZero d)
    (hstepFiveSource : stepFiveRate < (d : ℝ)) :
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
    exists_pos_concreteMainStatementModel_correlationError_selectedFinalTime_le_paperTheta_fixedScales_of_remainderL1
      d L tau beta maxwellianA Cstar14 stepFourRate stepTwoRate
      stepThreeRate stepFiveRate hd hL htau_one hbeta hCstar14
      hstepFourPaper hstepTwoPaper hstepThreePaper hstepFivePaper
      hstepFourSource hstepThreeSource hstepFiveSource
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
