module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.Main
public import Boltzmann.Estimates.PageSixtyTwoCombinedCommonRateThreshold
public import Boltzmann.Estimates.PageSixtyTwoCommonFinalRateAllocation
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Molecule.AssociatedTransport
public import Boltzmann.Molecule.CumulantFormula

/-!
# Canonical paper rate for the common allocation threshold

Printed page 62 chooses `(theta + theta_L) / 2`.  Definition 1.6 and
equation (1.34) on printed page 14 give `theta = theta_0 / 2`, while the exact
last-layer identity gives `theta_L = 9 * theta_0 / 10`.  Thus every one of
the four allocation rates can be the exact scalar `7 * theta_0 / 10`.

The full inherited source map is equation (1.18) on printed page 6;
Definition 1.6 and equations (1.32), (1.34) on printed page 14; Proposition
3.25 and equations (3.14)--(3.19) on printed pages 33--34, with equations
(3.15), (3.18), and (3.19) all on printed page 34; Proposition 5.16 on
printed page 49; Propositions 6.1--6.3 and equations (6.1)--(6.5) on printed
page 61; and Steps 1--5 on printed page 62.  The quantified positive threshold
is Lean-derived and is not stated verbatim in the paper.

The two theorems specialize the arbitrary-rate common threshold without any
legacy context or allocation.  They preserve its bounded-width and exact-
width quantifier orders, the explicit hypotheses `2 <= d`, `1 <= L`, and
`tauMax < 1`, and every later common-context equality.  The result has no
upper-dimensional restriction.  It does not choose the layer count or width,
construct a context or context family, prove the width comparison, consume
the resulting allocation, invert an aggregate inequality, reconstruct
Formulae, or prove Proposition 5.18 or Theorem 1.  The real Maxwellian
amplitude remains arbitrary because the inherited Step-5 expression uses
`ENNReal.ofReal`; neither its nonnegativity nor its identification with the
actual paper bound is proved.  The natural particle-number conclusion still
permits `s = 0`, while a paper-facing consumer must separately supply
`1 <= s`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

private def commonPageSixtyTwoIntermediateRate (d : ℕ) : ℝ :=
  7 / 10 * paperThetaZero d

private theorem commonPageSixtyTwoIntermediateRate_eq_average (L d : ℕ) :
    commonPageSixtyTwoIntermediateRate d =
      (paperThetaZero d / 2 + layerTheta L d L) / 2 := by
  rw [layerTheta_last]
  unfold commonPageSixtyTwoIntermediateRate
  ring

private theorem commonPaper_lower_lt_intermediateRate (d : ℕ) :
    paperThetaZero d / 2 < commonPageSixtyTwoIntermediateRate d := by
  have htheta := paperThetaZero_pos d
  unfold commonPageSixtyTwoIntermediateRate
  nlinarith

private theorem commonIntermediateRate_lt_lastLayer (d : ℕ) :
    commonPageSixtyTwoIntermediateRate d <
      9 / 10 * paperThetaZero d := by
  have htheta := paperThetaZero_pos d
  unfold commonPageSixtyTwoIntermediateRate
  nlinarith

private theorem commonPaperThetaZero_le_mainEstimateBaseExponent (d : ℕ) :
    paperThetaZero d ≤ mainEstimateBaseExponent d := by
  unfold paperThetaZero mainEstimateBaseExponent
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

private theorem commonIntermediateRate_lt_mainEstimateBaseExponent
    (d : ℕ) :
    commonPageSixtyTwoIntermediateRate d < mainEstimateBaseExponent d := by
  have htheta := paperThetaZero_pos d
  have hceiling := commonPaperThetaZero_le_mainEstimateBaseExponent d
  unfold commonPageSixtyTwoIntermediateRate
  nlinarith

private theorem commonPaperThetaZero_lt_one (d : ℕ) :
    paperThetaZero d < 1 := by
  unfold paperThetaZero
  apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
  have hdnonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  linarith

private theorem commonIntermediateRate_lt_dimension
    (d : ℕ) (hd : 2 ≤ d) :
    commonPageSixtyTwoIntermediateRate d < (d : ℝ) := by
  have htheta_pos := paperThetaZero_pos d
  have htheta_one := commonPaperThetaZero_lt_one d
  have hdreal : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  unfold commonPageSixtyTwoIntermediateRate
  nlinarith

/-- The exact page-62 intermediate rate discharges every rate gap in the
bounded-width common allocation theorem. -/
theorem exists_pos_commonFinalLayerPaperRateAllocation_boundedWidth_paperRates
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
        ∀ s : ℕ, (s : ℝ) ≤ |Real.log ctx.parameters.epsilon| →
          Nonempty
            (CommonFinalLayerPaperRateAllocation ctx s maxwellianA) := by
  apply exists_pos_commonFinalLayerPaperRateAllocation_boundedWidth
    d L tauMax beta maxwellianA Cstar14
    (commonPageSixtyTwoIntermediateRate d)
    (commonPageSixtyTwoIntermediateRate d)
    (commonPageSixtyTwoIntermediateRate d)
    (commonPageSixtyTwoIntermediateRate d)
    hd hL htauMax_one hbeta hCstar14
  · exact commonPaper_lower_lt_intermediateRate d
  · exact commonPaper_lower_lt_intermediateRate d
  · exact commonPaper_lower_lt_intermediateRate d
  · exact commonPaper_lower_lt_intermediateRate d
  · exact commonIntermediateRate_lt_mainEstimateBaseExponent d
  · exact commonIntermediateRate_lt_lastLayer d
  · exact commonIntermediateRate_lt_dimension d hd

/-- The exact-width canonical common threshold is the forward specialization
taking the chosen width itself as its upper bound. -/
theorem exists_pos_commonFinalLayerPaperRateAllocation_fixedScales_paperRates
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
        ∀ s : ℕ, (s : ℝ) ≤ |Real.log ctx.parameters.epsilon| →
          Nonempty
            (CommonFinalLayerPaperRateAllocation ctx s maxwellianA) := by
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_commonFinalLayerPaperRateAllocation_boundedWidth_paperRates
      d L tau beta maxwellianA Cstar14 hd hL htau_one hbeta hCstar14
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTau hctxBeta hctxCstar hctxEpsilon s hslog
  exact hall ctx hctxL (by rw [hctxTau]) hctxBeta hctxCstar
    hctxEpsilon s hslog

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.exists_pos_commonFinalLayerPaperRateAllocation_boundedWidth_paperRates
#print axioms Boltzmann.Estimates.exists_pos_commonFinalLayerPaperRateAllocation_fixedScales_paperRates
