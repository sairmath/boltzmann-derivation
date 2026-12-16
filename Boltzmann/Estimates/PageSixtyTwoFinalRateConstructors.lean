module

public import Boltzmann.Estimates.PageSixtyTwoFinalRateAllocation
public import Boltzmann.Estimates.PageSixtyTwoStepFourRate

/-!
# Constructors for the final-layer paper-rate allocation

This file transports explicit scalar gates through the existing Step-2,
Step-3, Step-4, and Step-5 endpoints.  It does not construct an epsilon
threshold, infer a scalar comparison from the qualitative parameter hierarchy,
or repeat any of the named final-layer budget definitions.

The Step-4 bridge accepts an arbitrary allocated exponent.  This distinction
is necessary: bounding Step 4 directly by the final paper power would leave no
room for the other four nonnegative contributions in the final absorption
gate.
-/

@[expose] public section

namespace Boltzmann.Estimates

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- An arbitrary-rate version of the Step-4 terminal-cap reduction, stated for
the exact named Step-4 budget used by the final allocation. -/
theorem finalLayerStepFourBudget_le_epsilonPower_of_terminal
    {ctx : MainEstimateContext d} {s : ℕ}
    (hslog : (s : ℝ) ≤ |Real.log ctx.parameters.epsilon|)
    {rho : ℝ}
    (hterminal :
      ENNReal.ofReal
          (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
        (finalMassBound ctx +
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
          ctx.parameters.A ctx.layerCount ≤
        ENNReal.ofReal (ctx.parameters.epsilon ^ rho)) :
    finalLayerStepFourBudget ctx s ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ rho) := by
  have hsA : s ≤ ctx.parameters.A ctx.layerCount :=
    (ctx.parameters.A_terminal_spec s).2 hslog
  have hmass : 1 ≤ finalMassBound ctx := by
    unfold finalMassBound
    exact le_add_right le_rfl
  have hbase :
      1 ≤ finalMassBound ctx +
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹) :=
    hmass.trans (le_add_right le_rfl)
  calc
    finalLayerStepFourBudget ctx s ≤
        ENNReal.ofReal
            (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
          (finalMassBound ctx +
              ENNReal.ofReal
                (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^ s :=
      stepFourNonemptySubsetSum_le_binomial
        ctx.parameters.epsilon_positive (finalMassBound ctx)
    _ ≤ ENNReal.ofReal
            (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
          (finalMassBound ctx +
              ENNReal.ofReal
                (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
            ctx.parameters.A ctx.layerCount := by
      exact mul_le_mul' le_rfl (pow_le_pow_right' hbase hsA)
    _ ≤ ENNReal.ofReal (ctx.parameters.epsilon ^ rho) := hterminal

/-- Assemble the final allocation from the Step-2 closure, the three
terminal-cap scalar comparisons, and the still-explicit five-power absorption
gate.  No field is manufactured from qualitative smallness. -/
def FinalLayerPaperRateAllocation.of_scalarBounds
    {ctx : MainEstimateContext d} {s : ℕ} {A : ℝ}
    (hslog : (s : ℝ) ≤ |Real.log ctx.parameters.epsilon|)
    {stepFourRate stepTwoRate stepThreeRate stepFiveRate : ℝ}
    (hstepFourTerminal :
      ENNReal.ofReal
          (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
        (finalMassBound ctx +
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
          ctx.parameters.A ctx.layerCount ≤
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ stepFourRate))
    (hstepTwo :
      StepTwoClosureAtRate ctx ctx.layerCount stepTwoRate)
    (hstepThreeTerminal :
      finalStepThreeBudget ctx (ctx.parameters.A ctx.layerCount) ≤
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ stepThreeRate))
    (hstepFiveTerminal :
      finalStepFiveBudget ctx (ctx.parameters.A ctx.layerCount) A ≤
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ stepFiveRate))
    (hallocated :
      ENNReal.ofReal
          (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) +
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ stepFourRate) +
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ stepTwoRate) +
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ stepThreeRate) +
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ stepFiveRate) ≤
          ENNReal.ofReal
            (ctx.parameters.epsilon ^ (paperThetaZero d / 2))) :
    FinalLayerPaperRateAllocation ctx s A := by
  have hsA : s ≤ ctx.parameters.A ctx.layerCount :=
    (ctx.parameters.A_terminal_spec s).2 hslog
  refine
    { stepFourRate := stepFourRate
      stepTwoRate := stepTwoRate
      stepThreeRate := stepThreeRate
      stepFiveRate := stepFiveRate
      stepFourBound := ?_
      stepTwoBound := ?_
      stepThreeBound := ?_
      stepFiveBound := ?_
      allocatedPowers_le_paperTheta := hallocated }
  · exact finalLayerStepFourBudget_le_epsilonPower_of_terminal
      hslog hstepFourTerminal
  · exact hstepTwo
  · exact finalStepThreeBudget_le_epsilonPower_of_terminal
      hsA hstepThreeTerminal
  · exact finalStepFiveBudget_le_epsilonPower_of_terminal
      hsA hstepFiveTerminal

end

end Boltzmann.Estimates
