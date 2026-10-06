module

public import Boltzmann.Estimates.PageSixtyTwoStepTwoFixedScales
public import Boltzmann.Estimates.PageSixtyTwoStepThreeLogRate
public import Boltzmann.Estimates.PageSixtyTwoStepFourLogRate
public import Boltzmann.Estimates.PageSixtyTwoStepFiveLogRate
public import Boltzmann.Estimates.PageSixtyTwoFinalRateAbsorption
public import Boltzmann.Estimates.PageSixtyTwoFinalRateConstructors

/-!
# A common bounded-width threshold for the page-62 rate allocation

This module intersects the five already proved small-epsilon thresholds: exact
bounded-width Step 2, terminal Steps 3--5, and the final five-power absorption.
It then uses the explicit scalar-bound constructor to obtain the exact
`FinalLayerPaperRateAllocation` at every compatible later context whose actual
positive layer width is at most the fixed upper width.

The result is an auxiliary bounded-width scalar theorem, not the paper's
uniform Main theorem.  Its conclusion also allows `s = 0`; this is a harmless
generalization of the scalar allocation machinery, while a paper-facing caller
must still supply the paper condition `1 <= s`.  The real amplitude
`maxwellianA` has no sign premise here because the exact Step-5 budget uses
`ENNReal.ofReal maxwellianA`; a paper-facing caller must separately supply
`0 <= A` and the fact that `A` is the actual Maxwellian bound required by
Theorem 1.

This module does not choose `L` or `tauMax`, prove `tauMax < 1`, construct a
later actual width, or prove that width is at most `tauMax`.  It also does not
construct a `MainEstimateContext`, discharge any analytic premise needed to
obtain such contexts, choose the other paper parameters or the four allocation
rates, prove `tau = t_fin / L`, cover the zero-time case, or supply a context
family and one threshold uniform in every time and every later paper input.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-- At fixed dimension, layer count, upper positive width, and allocation
rates, the minimum of the five available positive thresholds constructs the
exact final-layer allocation for every compatible later context whose actual
width is at most the upper width and every natural particle number under its
terminal logarithmic cap.  The natural-number generality includes the
auxiliary case `s = 0`; paper-facing use still requires `1 <= s`. -/
theorem exists_pos_finalLayerPaperRateAllocation_boundedWidth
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
    (hstepFourSource : stepFourRate < mainEstimateBaseExponent d)
    (hstepThreeSource : stepThreeRate < 9 / 10 * paperThetaZero d)
    (hstepFiveSource : stepFiveRate < (d : ℝ)) :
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
  obtain ⟨ε₂, hε₂, hstepTwo⟩ :=
    exists_pos_stepTwoClosureAtRate_boundedWidth
      d L tauMax stepTwoRate hd hL htauMax_one
  obtain ⟨ε₃, hε₃, hstepThree⟩ :=
    exists_pos_finalStepThreeBudget_terminal_le_epsilonPower
      d beta stepThreeRate hbeta hstepThreeSource
  obtain ⟨ε₄, hε₄, hstepFour⟩ :=
    exists_pos_finalLayerStepFourTerminalBinomial_le_epsilonPower
      d beta Cstar14 stepFourRate hbeta hCstar14 hstepFourSource
  obtain ⟨ε₅, hε₅, hstepFive⟩ :=
    exists_pos_finalStepFiveBudget_terminal_le_epsilonPower
      d beta maxwellianA stepFiveRate hbeta hstepFiveSource
  obtain ⟨εsum, hεsum, hsum⟩ :=
    exists_pos_finalLayerAllocatedPowers_le_paperTheta d
      hstepFourPaper hstepTwoPaper hstepThreePaper hstepFivePaper
  let ε₀ : ℝ := min ε₂ (min ε₃ (min ε₄ (min ε₅ εsum)))
  have hε₀ : 0 < ε₀ :=
    lt_min hε₂ (lt_min hε₃ (lt_min hε₄ (lt_min hε₅ hεsum)))
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTauMax hctxBeta hctxCstar hctxEpsilon s hslog
  refine ⟨?_⟩
  apply FinalLayerPaperRateAllocation.of_scalarBounds hslog
  · exact hstepFour ctx hctxBeta hctxCstar
      (hctxEpsilon.trans
        (min_le_right ε₂ _ |>.trans
          (min_le_right ε₃ _ |>.trans (min_le_left ε₄ _))))
  · simpa [hctxL] using hstepTwo ctx hctxL hctxTauMax
      (hctxEpsilon.trans (min_le_left ε₂ _))
  · exact hstepThree ctx hctxBeta
      (hctxEpsilon.trans
        (min_le_right ε₂ _ |>.trans (min_le_left ε₃ _)))
  · exact hstepFive ctx hctxBeta
      (hctxEpsilon.trans
        (min_le_right ε₂ _ |>.trans
          (min_le_right ε₃ _ |>.trans
            (min_le_right ε₄ _ |>.trans (min_le_left ε₅ _)))))
  · exact hsum ctx.parameters.epsilon ctx.parameters.epsilon_positive
      (hctxEpsilon.trans
        (min_le_right ε₂ _ |>.trans
          (min_le_right ε₃ _ |>.trans
            (min_le_right ε₄ _ |>.trans
              (min_le_right ε₅ _)))))

/-- The original exact-width common threshold is recovered by taking that
width itself as the fixed upper bound. -/
theorem exists_pos_finalLayerPaperRateAllocation_fixedScales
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
    (hstepFourSource : stepFourRate < mainEstimateBaseExponent d)
    (hstepThreeSource : stepThreeRate < 9 / 10 * paperThetaZero d)
    (hstepFiveSource : stepFiveRate < (d : ℝ)) :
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
    exists_pos_finalLayerPaperRateAllocation_boundedWidth
      d L tau beta maxwellianA Cstar14 stepFourRate stepTwoRate
      stepThreeRate stepFiveRate hd hL htau_one hbeta hCstar14
      hstepFourPaper hstepTwoPaper hstepThreePaper hstepFivePaper
      hstepFourSource hstepThreeSource hstepFiveSource
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTau hctxBeta hctxCstar hctxEpsilon s hslog
  exact hall ctx hctxL (by rw [hctxTau]) hctxBeta hctxCstar
    hctxEpsilon s hslog

end

end Boltzmann.Estimates
