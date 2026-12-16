module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.Main
public import Boltzmann.Estimates.PageSixtyTwoCommonFinalAssembly
public import Boltzmann.Estimates.PageSixtyTwoCommonFinalRateClosure
public import Boltzmann.Estimates.PageSixtyTwoCommonStepTwoRate
public import Boltzmann.Estimates.PageSixtyTwoCommonTerminalRate
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Molecule.CumulantFormula

/-!
# Allocating the representation-neutral final-layer rate contributions

## Source map

Equation (1.18) on printed page 6 is the correlation error controlled by the
five-term final-layer budget.  Equations (3.14)--(3.19) on printed pages
33--34 provide its truncation, cumulant, and error decomposition.  In
particular, equation (3.15) supplies the nonempty-subset Step-4 sum, while the
positive-layer Step-2 sum retains the factor `2` printed in equation (3.19),
even though that factor is absent from the shorthand on printed page 62.

Proposition 5.16 on printed page 49 fixes `E_empty = 1` by convention, which
identifies the empty-subset tensor contribution separated from Step 4.
Propositions 6.1--6.3 on printed page 61 supply the quantitative inputs used by
Steps 1--4.  Printed page 62 then combines, in order of the exact named budget,
the Step-1 truncation power, Step-4 nonempty-cumulant sum, Step-2 positive-layer
sum, Step-3 tensor-difference term, and Step-5 excluded-overlap term.

The first theorem compares the Step-1 source exponent with the paper exponent
`theta_0 / 2`, using the same epsilon and `0 < epsilon < 1`.  The allocation
structure keeps four separate termwise bounds for Steps 2--5 and one explicit
absorption inequality for all five allocated powers.  Its consumer theorem
uses only those four bounds and that single absorption inequality to prove the
common aggregate closure at exactly `theta_0 / 2`.

## Representation boundary and nonclaims

Every context-dependent quantity is stated on `MainEstimateCommonContext`.
The nine lexical imports are the direct owners of the paper exponents, common
context and layer projections, exact five-term budget and closure, Step-2 and
terminal common quantities, and literal paper-label carriers.  No legacy rate
module or enumeration payload is imported, and every declaration remains
all-dimensional.

The five-term decomposition is definitional.  The proof direction is only
termwise-to-aggregate: no aggregate budget inequality is inverted into a
component bound.  This module constructs no allocation inhabitant, epsilon
threshold, qualitative hierarchy, legacy enumeration, reverse representation
map, complete Formulae package, high-dimensional remainder estimate,
Proposition 5.18 result, uniform-time statement, or Theorem 1 conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- Step 1 reaches the final paper exponent using only the common parameters. -/
theorem commonFinalLayerStepOneBudget_le_paperTheta
    {ctx : MainEstimateCommonContext d} :
    ENNReal.ofReal
        (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) ≤
      ENNReal.ofReal
        (ctx.parameters.epsilon ^ (paperThetaZero d / 2)) := by
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow_of_exponent_ge
    ctx.parameters.epsilon_positive ctx.parameters.epsilon_lt_one.le
      (by
        have htheta : paperThetaZero d ≤ mainEstimateBaseExponent d := by
          unfold paperThetaZero mainEstimateBaseExponent
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          linarith
        have hpos := paperThetaZero_pos d
        linarith)

/-- The exact Step-4 nonempty-subset contribution on the common context. -/
def commonFinalLayerStepFourBudget
    (ctx : MainEstimateCommonContext d) (s : ℕ) : ℝ≥0∞ :=
  ∑ H ∈ Finset.univ.filter
      (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
    ENNReal.ofReal
        (ctx.parameters.epsilon ^
          (mainEstimateBaseExponent d +
            (ctx.Cstar 14)⁻¹ * (H.1.card : ℝ))) *
      commonFinalMassBound ctx ^ Fintype.card
        {label : PaperParticleLabel s // label.1 ∉ H.1}

/-- Exact decomposition of the common final-layer budget into the five rate
components used on printed page 62. -/
theorem commonFinalLayerExplicitBudget_eq_rateComponents
    (ctx : MainEstimateCommonContext d) (s : ℕ) (A : ℝ) :
    commonFinalLayerExplicitBudget ctx s A =
      ENNReal.ofReal
          (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) +
        commonFinalLayerStepFourBudget ctx s +
        commonStepTwoLayerBudget ctx ctx.layerCount +
        commonFinalStepThreeBudget ctx s +
        commonFinalStepFiveBudget ctx s A := by
  rfl

/-- Per-term epsilon-power allocations for the common Steps 2--5.  The final
field is the explicit scalar absorption of all five allocated powers. -/
structure CommonFinalLayerPaperRateAllocation
    (ctx : MainEstimateCommonContext d) (s : ℕ) (A : ℝ) where
  stepFourRate : ℝ
  stepTwoRate : ℝ
  stepThreeRate : ℝ
  stepFiveRate : ℝ
  stepFourBound :
    commonFinalLayerStepFourBudget ctx s ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ stepFourRate)
  stepTwoBound :
    commonStepTwoLayerBudget ctx ctx.layerCount ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ stepTwoRate)
  stepThreeBound :
    commonFinalStepThreeBudget ctx s ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ stepThreeRate)
  stepFiveBound :
    commonFinalStepFiveBudget ctx s A ≤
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

/-- Separate common component bounds imply the common scalar closure at the
exact final paper exponent. -/
theorem CommonFinalLayerPaperRateAllocation.to_explicitBudgetClosureAtPaperTheta
    {ctx : MainEstimateCommonContext d} {s : ℕ} {A : ℝ}
    (allocation : CommonFinalLayerPaperRateAllocation ctx s A) :
    CommonFinalLayerExplicitBudgetClosureAtRate ctx s A
      (paperThetaZero d / 2) := by
  unfold CommonFinalLayerExplicitBudgetClosureAtRate
  rw [commonFinalLayerExplicitBudget_eq_rateComponents]
  calc
    ENNReal.ofReal
            (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) +
          commonFinalLayerStepFourBudget ctx s +
          commonStepTwoLayerBudget ctx ctx.layerCount +
          commonFinalStepThreeBudget ctx s +
          commonFinalStepFiveBudget ctx s A ≤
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

#print axioms Boltzmann.Estimates.commonFinalLayerStepOneBudget_le_paperTheta
#print axioms Boltzmann.Estimates.commonFinalLayerStepFourBudget
#print axioms Boltzmann.Estimates.commonFinalLayerExplicitBudget_eq_rateComponents
#print axioms Boltzmann.Estimates.CommonFinalLayerPaperRateAllocation
#print axioms Boltzmann.Estimates.CommonFinalLayerPaperRateAllocation.to_explicitBudgetClosureAtPaperTheta
