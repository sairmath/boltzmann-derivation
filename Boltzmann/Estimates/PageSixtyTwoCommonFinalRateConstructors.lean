module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.Main
public import Boltzmann.Estimates.PageSixtyTwoCommonFinalRateAllocation
public import Boltzmann.Estimates.PageSixtyTwoCommonStepFourRate
public import Boltzmann.Estimates.PageSixtyTwoCommonStepTwoRate
public import Boltzmann.Estimates.PageSixtyTwoCommonTerminalRate
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Molecule.CumulantFormula

/-!
# Common-context final-rate constructors

## Source map and exact dependencies

Definition 1.6, equation (1.32), on printed page 14 supplies the natural
terminal cap.  Equation (3.15) on printed page 34 supplies the literal
nonempty paper-label subsets and complement tensor carrier used by Step 4.
Proposition 5.16 on printed page 49 supplies the empty-subset normalization
already inherited by the common terminal mass.  Proposition 6.1 on printed
page 61 supplies the upstream terminal gap.  Proposition 6.2, equations (6.3)
and (6.4), supplies the Step-4 nonempty-cumulant exponent and Step-2 closure.
Proposition 6.3, equation (6.5), supplies the Step-1 base exponent retained by
the five-power premise.  Steps 1--5 on printed page 62 use the exact four
component bounds assembled below.

The two constructors consume only explicit common scalar premises.  The
Step-4 proof uses the context-free paper-label binomial estimate and exactly
the direction `(s : Real) <= |log epsilon| -> s <= A_L` of the full
natural-floor equivalence.  The allocation constructor copies the same
epsilon and four requested rates into the four separate bounds and retains
the single five-power absorption premise.  The common Step-2 closure inherits
the literal positive-layer carrier and the factor `2` from equation (3.19),
rather than the shortened page-62 display.

The nine lexical imports directly own the paper exponent, common named
allocation, shared Step-4 binomial theorem, common Step-2 and terminal
budgets, common-context and representation-neutral interfaces, and the
paper parameter carriers used in the signatures.

## Nonclaims

Both declarations are all-dimensional.  This module constructs no scalar
premise, positive-epsilon threshold, parameter hierarchy, context, Formulae
package, legacy enumeration, reverse representation, high-dimensional
remainder estimate, Proposition 5.18 result, uniform-time statement, or
Theorem 1 conclusion.  It neither inverts the five-power aggregate premise nor
infers any component bound from it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Propagate an explicitly supplied common terminal-cap Step-4 comparison
to the requested paper particle number. -/
theorem commonFinalLayerStepFourBudget_le_epsilonPower_of_terminal
    {ctx : MainEstimateCommonContext d} {s : ℕ}
    (hslog : (s : ℝ) ≤ |Real.log ctx.parameters.epsilon|)
    {rho : ℝ}
    (hterminal :
      ENNReal.ofReal
          (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
        (commonFinalMassBound ctx +
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
          ctx.parameters.A ctx.layerCount ≤
        ENNReal.ofReal (ctx.parameters.epsilon ^ rho)) :
    commonFinalLayerStepFourBudget ctx s ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ rho) := by
  have hsA : s ≤ ctx.parameters.A ctx.layerCount :=
    (ctx.parameters.A_terminal_spec s).2 hslog
  have hmass : 1 ≤ commonFinalMassBound ctx := by
    unfold commonFinalMassBound
    exact le_add_right le_rfl
  have hbase :
      1 ≤ commonFinalMassBound ctx +
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹) :=
    hmass.trans (le_add_right le_rfl)
  calc
    commonFinalLayerStepFourBudget ctx s ≤
        ENNReal.ofReal
            (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
          (commonFinalMassBound ctx +
              ENNReal.ofReal
                (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^ s :=
      stepFourNonemptySubsetSum_le_binomial
        ctx.parameters.epsilon_positive (commonFinalMassBound ctx)
    _ ≤ ENNReal.ofReal
            (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
          (commonFinalMassBound ctx +
              ENNReal.ofReal
                (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
            ctx.parameters.A ctx.layerCount := by
      exact mul_le_mul' le_rfl (pow_le_pow_right' hbase hsA)
    _ ≤ ENNReal.ofReal (ctx.parameters.epsilon ^ rho) := hterminal

/-- Assemble the common five-term allocation from explicit Step-2, terminal,
and five-power scalar premises. -/
def CommonFinalLayerPaperRateAllocation.of_scalarBounds
    {ctx : MainEstimateCommonContext d} {s : ℕ} {A : ℝ}
    (hslog : (s : ℝ) ≤ |Real.log ctx.parameters.epsilon|)
    {stepFourRate stepTwoRate stepThreeRate stepFiveRate : ℝ}
    (hstepFourTerminal :
      ENNReal.ofReal
          (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
        (commonFinalMassBound ctx +
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
          ctx.parameters.A ctx.layerCount ≤
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ stepFourRate))
    (hstepTwo :
      CommonStepTwoClosureAtRate ctx ctx.layerCount stepTwoRate)
    (hstepThreeTerminal :
      commonFinalStepThreeBudget ctx (ctx.parameters.A ctx.layerCount) ≤
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ stepThreeRate))
    (hstepFiveTerminal :
      commonFinalStepFiveBudget ctx (ctx.parameters.A ctx.layerCount) A ≤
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
    CommonFinalLayerPaperRateAllocation ctx s A := by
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
  · exact commonFinalLayerStepFourBudget_le_epsilonPower_of_terminal
      hslog hstepFourTerminal
  · exact hstepTwo
  · exact commonFinalStepThreeBudget_le_epsilonPower_of_terminal
      hsA hstepThreeTerminal
  · exact commonFinalStepFiveBudget_le_epsilonPower_of_terminal
      hsA hstepFiveTerminal

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.commonFinalLayerStepFourBudget_le_epsilonPower_of_terminal
#print axioms Boltzmann.Estimates.CommonFinalLayerPaperRateAllocation.of_scalarBounds
