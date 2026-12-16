module

public import Boltzmann.Estimates.PageSixtyTwoCommonRateThreshold

/-!
# The explicit page-62 rate for the bounded-width allocation threshold

On page 62 the paper chooses the common intermediate exponent
`(theta + theta_L) / 2`.  Equation (1.34) gives `theta = theta_0 / 2`, while
its last-layer identity gives `theta_L = (9 / 10) * theta_0`; hence the exact
scalar is `(7 / 10) * theta_0`.  The private equality bridge below records this
calculation against the formal last-layer sequence.  Specializing all four
rate slots of the common bounded-width theorem to this scalar discharges every
lower and source gap.

The result remains an auxiliary bounded-width theorem, not the paper's uniform
Main theorem.  It does not choose `L`, `tauMax`, or a later actual width; prove
`tauMax < 1` or that the actual width is at most `tauMax`; construct a
`MainEstimateContext`; choose any analytic constant; prove
`tau = t_fin / L`; cover the zero-time case; or construct a context family and
one threshold uniform over time and later paper inputs.  Its natural-number
conclusion still permits `s = 0`; a paper-facing caller must separately supply
`1 <= s`.  No sign condition on `maxwellianA` is manufactured: such a caller
must separately provide `0 <= maxwellianA` and identify it with the actual
Maxwellian bound required by Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-- The explicit intermediate rate `(theta + theta_L) / 2` on page 62. -/
private def pageSixtyTwoIntermediateRate (d : ℕ) : ℝ :=
  7 / 10 * paperThetaZero d

/-- Exact bridge from the chosen scalar to the paper's average, using
`theta = theta_0 / 2` and the exact last-layer `theta_L`. -/
private theorem pageSixtyTwoIntermediateRate_eq_average (L d : ℕ) :
    pageSixtyTwoIntermediateRate d =
      (paperThetaZero d / 2 + layerTheta L d L) / 2 := by
  rw [layerTheta_last]
  unfold pageSixtyTwoIntermediateRate
  ring

private theorem paper_lower_lt_pageSixtyTwoIntermediateRate (d : ℕ) :
    paperThetaZero d / 2 < pageSixtyTwoIntermediateRate d := by
  have htheta := paperThetaZero_pos d
  unfold pageSixtyTwoIntermediateRate
  nlinarith

private theorem pageSixtyTwoIntermediateRate_lt_lastLayer (d : ℕ) :
    pageSixtyTwoIntermediateRate d < 9 / 10 * paperThetaZero d := by
  have htheta := paperThetaZero_pos d
  unfold pageSixtyTwoIntermediateRate
  nlinarith

private theorem paperThetaZero_le_mainEstimateBaseExponent (d : ℕ) :
    paperThetaZero d ≤ mainEstimateBaseExponent d := by
  unfold paperThetaZero mainEstimateBaseExponent
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

private theorem pageSixtyTwoIntermediateRate_lt_mainEstimateBaseExponent
    (d : ℕ) :
    pageSixtyTwoIntermediateRate d < mainEstimateBaseExponent d := by
  have htheta := paperThetaZero_pos d
  have hceiling := paperThetaZero_le_mainEstimateBaseExponent d
  unfold pageSixtyTwoIntermediateRate
  nlinarith

private theorem paperThetaZero_lt_one (d : ℕ) :
    paperThetaZero d < 1 := by
  unfold paperThetaZero
  apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
  have hdnonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  linarith

private theorem pageSixtyTwoIntermediateRate_lt_dimension
    (d : ℕ) (hd : 2 ≤ d) :
    pageSixtyTwoIntermediateRate d < (d : ℝ) := by
  have htheta_pos := paperThetaZero_pos d
  have htheta_one := paperThetaZero_lt_one d
  have hdreal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold pageSixtyTwoIntermediateRate
  nlinarith

/-- At a fixed upper positive width, the exact page-62 intermediate rate
supplies all four scalar allocation rates and removes their rate-gap premises
from the common-threshold theorem for every later context whose actual width
is at most the upper width. -/
theorem exists_pos_finalLayerPaperRateAllocation_boundedWidth_paperRates
    (d L : ℕ) (tauMax : PositiveLayerWidth)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htauMax_one : (((tauMax.1 : NNReal) : ℝ)) < 1)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateContext d,
        ctx.layerCount = L →
        (((ctx.parameters.tau.1 : NNReal) : ℝ)) ≤
          (((tauMax.1 : NNReal) : ℝ)) →
        ctx.beta = beta →
        ctx.Cstar 14 = Cstar14 →
        ctx.parameters.epsilon ≤ ε₀ →
        ∀ s : ℕ, (s : ℝ) ≤ |Real.log ctx.parameters.epsilon| →
          Nonempty (FinalLayerPaperRateAllocation ctx s maxwellianA) := by
  apply exists_pos_finalLayerPaperRateAllocation_boundedWidth
    d L tauMax beta maxwellianA Cstar14
    (pageSixtyTwoIntermediateRate d)
    (pageSixtyTwoIntermediateRate d)
    (pageSixtyTwoIntermediateRate d)
    (pageSixtyTwoIntermediateRate d)
    hd hL htauMax_one hbeta hCstar14
  · exact paper_lower_lt_pageSixtyTwoIntermediateRate d
  · exact paper_lower_lt_pageSixtyTwoIntermediateRate d
  · exact paper_lower_lt_pageSixtyTwoIntermediateRate d
  · exact paper_lower_lt_pageSixtyTwoIntermediateRate d
  · exact pageSixtyTwoIntermediateRate_lt_mainEstimateBaseExponent d
  · exact pageSixtyTwoIntermediateRate_lt_lastLayer d
  · exact pageSixtyTwoIntermediateRate_lt_dimension d hd

/-- The original exact-width canonical allocation threshold is recovered by
taking that width itself as the fixed upper bound. -/
theorem exists_pos_finalLayerPaperRateAllocation_fixedScales_paperRates
    (d L : ℕ) (tau : PositiveLayerWidth)
    (beta maxwellianA Cstar14 : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htau_one : (((tau.1 : NNReal) : ℝ)) < 1)
    (hbeta : 0 < beta) (hCstar14 : 0 < Cstar14) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateContext d,
        ctx.layerCount = L →
        ctx.parameters.tau = tau →
        ctx.beta = beta →
        ctx.Cstar 14 = Cstar14 →
        ctx.parameters.epsilon ≤ ε₀ →
        ∀ s : ℕ, (s : ℝ) ≤ |Real.log ctx.parameters.epsilon| →
          Nonempty (FinalLayerPaperRateAllocation ctx s maxwellianA) := by
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_finalLayerPaperRateAllocation_boundedWidth_paperRates
      d L tau beta maxwellianA Cstar14 hd hL htau_one hbeta hCstar14
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTau hctxBeta hctxCstar hctxEpsilon s hslog
  exact hall ctx hctxL (by rw [hctxTau]) hctxBeta hctxCstar
    hctxEpsilon s hslog

end

end Boltzmann.Estimates
