module

public import Boltzmann.Estimates.PageSixtyTwoFinalRateClosure
public import Boltzmann.Estimates.PageSixtyTwoStepTwoRate
public import Boltzmann.Estimates.PageSixtyTwoTerminalRate

/-!
# Allocating the five final-layer rate contributions

The named equation-(3.19)-based final-layer budget is split exactly into its
five page-62 contributions. Step 1 reaches `theta_0 / 2` directly from
`0 < epsilon < 1`. The remaining four terms are supplied with separate
epsilon-power bounds, and one final scalar allocation premise absorbs the five
powers into `theta_0 / 2`.

This module only packages stated scalar bounds. It does not construct the
unprinted epsilon-smallness thresholds, prove the terminal Step-3/5 gates,
derive the Step-2 hierarchy, or assert a uniform-time theorem.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- The final paper exponent is no larger than the exponent already present in
the Step-1 truncation estimate. -/
theorem paperThetaZero_div_two_le_mainEstimateBaseExponent (d : ℕ) :
    paperThetaZero d / 2 ≤ mainEstimateBaseExponent d := by
  have htheta : paperThetaZero d ≤ mainEstimateBaseExponent d := by
    unfold paperThetaZero mainEstimateBaseExponent
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hpos := paperThetaZero_pos d
  linarith

/-- Step 1 reaches the final paper exponent for every context, using only the
stored assumptions `0 < epsilon < 1`. -/
theorem finalLayerStepOneBudget_le_paperTheta
    {ctx : MainEstimateContext d} :
    ENNReal.ofReal
        (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) ≤
      ENNReal.ofReal
        (ctx.parameters.epsilon ^ (paperThetaZero d / 2)) := by
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow_of_exponent_ge
    ctx.parameters.epsilon_positive ctx.parameters.epsilon_lt_one.le
      (paperThetaZero_div_two_le_mainEstimateBaseExponent d)

/-- The exact Step-4 nonempty-subset contribution to the final-layer budget.
The common mass factor is the public one supplied by the terminal-rate module. -/
def finalLayerStepFourBudget
    (ctx : MainEstimateContext d) (s : ℕ) : ℝ≥0∞ :=
  ∑ H ∈ Finset.univ.filter
      (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
    ENNReal.ofReal
        (ctx.parameters.epsilon ^
          (mainEstimateBaseExponent d +
            (ctx.Cstar 14)⁻¹ * (H.1.card : ℝ))) *
      finalMassBound ctx ^ Fintype.card
        {label : PaperParticleLabel s // label.1 ∉ H.1}

/-- Exact representation bridge from the named final-layer budget to Step 1,
the Step-4 subset sum, the existing Step-2 budget, and the public terminal
Step-3 and Step-5 budgets. -/
theorem finalLayerExplicitBudget_eq_rateComponents
    (ctx : MainEstimateContext d) (s : ℕ) (A : ℝ) :
    finalLayerExplicitBudget ctx s A =
      ENNReal.ofReal
          (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) +
        finalLayerStepFourBudget ctx s +
        stepTwoLayerBudget ctx ctx.layerCount +
        finalStepThreeBudget ctx s +
        finalStepFiveBudget ctx s A := by
  rfl

/-- Per-term epsilon-power allocations for the four terms not already fixed at
the Step-1 source exponent. The final field is the single scalar absorption
of all five allocated powers into the paper rate. -/
structure FinalLayerPaperRateAllocation
    (ctx : MainEstimateContext d) (s : ℕ) (A : ℝ) where
  stepFourRate : ℝ
  stepTwoRate : ℝ
  stepThreeRate : ℝ
  stepFiveRate : ℝ
  stepFourBound :
    finalLayerStepFourBudget ctx s ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ stepFourRate)
  stepTwoBound :
    stepTwoLayerBudget ctx ctx.layerCount ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ stepTwoRate)
  stepThreeBound :
    finalStepThreeBudget ctx s ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ stepThreeRate)
  stepFiveBound :
    finalStepFiveBudget ctx s A ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ stepFiveRate)
  allocatedPowers_le_paperTheta :
    ENNReal.ofReal
        (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) +
      ENNReal.ofReal (ctx.parameters.epsilon ^ stepFourRate) +
      ENNReal.ofReal (ctx.parameters.epsilon ^ stepTwoRate) +
      ENNReal.ofReal (ctx.parameters.epsilon ^ stepThreeRate) +
      ENNReal.ofReal (ctx.parameters.epsilon ^ stepFiveRate) ≤
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ (paperThetaZero d / 2))

/-- Separately allocated term bounds imply the generic named-budget closure at
the exact paper exponent `theta_0 / 2`. -/
theorem FinalLayerPaperRateAllocation.to_explicitBudgetClosureAtPaperTheta
    {ctx : MainEstimateContext d} {s : ℕ} {A : ℝ}
    (allocation : FinalLayerPaperRateAllocation ctx s A) :
    FinalLayerExplicitBudgetClosureAtRate ctx s A
      (paperThetaZero d / 2) := by
  unfold FinalLayerExplicitBudgetClosureAtRate
  rw [finalLayerExplicitBudget_eq_rateComponents]
  calc
    ENNReal.ofReal
            (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) +
          finalLayerStepFourBudget ctx s +
          stepTwoLayerBudget ctx ctx.layerCount +
          finalStepThreeBudget ctx s +
          finalStepFiveBudget ctx s A ≤
        ENNReal.ofReal
            (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) +
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ allocation.stepFourRate) +
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ allocation.stepTwoRate) +
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ allocation.stepThreeRate) +
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ allocation.stepFiveRate) := by
      gcongr
      · exact allocation.stepFourBound
      · exact allocation.stepTwoBound
      · exact allocation.stepThreeBound
      · exact allocation.stepFiveBound
    _ ≤ ENNReal.ofReal
          (ctx.parameters.epsilon ^ (paperThetaZero d / 2)) :=
      allocation.allocatedPowers_le_paperTheta

end

end Boltzmann.Estimates
