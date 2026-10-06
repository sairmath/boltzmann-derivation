module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.Main
public import Boltzmann.Estimates.PageSixtyTwoCommonFinalRateAllocation
public import Boltzmann.Estimates.PageSixtyTwoCommonFinalRateConstructors
public import Boltzmann.Estimates.PageSixtyTwoCommonStepFiveLogRate
public import Boltzmann.Estimates.PageSixtyTwoCommonStepFourLogRate
public import Boltzmann.Estimates.PageSixtyTwoCommonStepThreeLogRate
public import Boltzmann.Estimates.PageSixtyTwoCommonStepTwoFixedScales
public import Boltzmann.Estimates.PageSixtyTwoFinalRateAbsorption
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Molecule.AssociatedTransport
public import Boltzmann.Molecule.CumulantFormula

/-!
# Combined common-context page-62 rate threshold

The bounded-width theorem intersects the common Step-2, Step-3, Step-4, and
Step-5 thresholds with the context-free five-power absorption threshold.  It
then uses only the common scalar constructor to inhabit the exact common
allocation.  The exact-width theorem is the forward specialization in which
the chosen width itself is used as the upper width.

Equation (1.18) on printed page 6 is the correlation-error target controlled
by the final-layer budget.  Definition 1.6 and equations (1.32), (1.34) on
printed page 14 supply the terminal cap and target rate.  Equations (3.15),
(3.18), and (3.19) on printed pages 33--34 supply the exact Step-4, Step-3,
and positive-layer Step-2 contributions.  Proposition 5.16 on printed page
49 supplies the inherited empty-subset normalization.  Proposition 6.1,
Proposition 6.2 with equations (6.3)--(6.4), and Proposition 6.3 with equation
(6.5) on printed page 61 supply the scalar inputs used in Steps 1--4; Steps
1--5 are assembled on printed page 62.

Every scalar rate and the same epsilon remain explicit.  The minimum of the
five positive thresholds is a Lean-derived construction, not a statement
printed verbatim in the paper.  The result is valid in every paper dimension
satisfying its explicit hypothesis `2 <= d`, with no upper-dimensional
restriction.  The real amplitude remains under `ENNReal.ofReal`, so no sign
premise is added.  This module does not choose the four rates, build a
parameter or context family, derive the width bound, invert an aggregate
inequality, reconstruct Formulae, or prove Proposition 5.18 or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-- Fixed dimension, layer count, upper positive width, and four allocated
rates determine one threshold for every later compatible common context. -/
theorem exists_pos_commonFinalLayerPaperRateAllocation_boundedWidth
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
  obtain ⟨ε₂, hε₂, hstepTwo⟩ :=
    exists_pos_commonStepTwoClosureAtRate_boundedWidth
      d L tauMax stepTwoRate hd hL htauMax_one
  obtain ⟨ε₃, hε₃, hstepThree⟩ :=
    exists_pos_commonFinalStepThreeBudget_terminal_le_epsilonPower
      d beta stepThreeRate hbeta hstepThreeSource
  obtain ⟨ε₄, hε₄, hstepFour⟩ :=
    exists_pos_commonFinalLayerStepFourTerminalBinomial_le_epsilonPower
      d beta Cstar14 stepFourRate hbeta hCstar14 hstepFourSource
  obtain ⟨ε₅, hε₅, hstepFive⟩ :=
    exists_pos_commonFinalStepFiveBudget_terminal_le_epsilonPower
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
  apply CommonFinalLayerPaperRateAllocation.of_scalarBounds hslog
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

/-- The exact-width common threshold is the forward specialization taking the
fixed positive width itself as the upper width. -/
theorem exists_pos_commonFinalLayerPaperRateAllocation_fixedScales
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
    exists_pos_commonFinalLayerPaperRateAllocation_boundedWidth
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

#print axioms Boltzmann.Estimates.exists_pos_commonFinalLayerPaperRateAllocation_boundedWidth
#print axioms Boltzmann.Estimates.exists_pos_commonFinalLayerPaperRateAllocation_fixedScales
