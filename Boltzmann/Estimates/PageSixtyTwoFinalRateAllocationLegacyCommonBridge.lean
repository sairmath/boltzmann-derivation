module

public import Boltzmann.Estimates.PageSixtyTwoCommonFinalRateAllocation
public import Boltzmann.Estimates.PageSixtyTwoFinalRateAllocation
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary

/-!
# Legacy-to-common final-rate allocation bridge

## Source map

Equation (1.18) on printed page 6 is the correlation error controlled by the
final five-term budget.  Equations (3.14)--(3.19) on printed pages 33--34 give
the truncation, cumulant, and layer-error components; Proposition 5.16 on
printed page 49 fixes the empty-cumulant normalization; Propositions 6.1--6.3
on printed page 61 provide the quantitative estimates; and Steps 1--5 on
printed page 62 assemble the five scalar contributions.  The committed common
and legacy allocation modules preserve the same component order, carriers,
normalizations, epsilon, and allocated exponents.

This module supplies the exact compatibility needed when an already supplied
legacy context and allocation are consumed by the representation-neutral
route.  The Step-4 budgets are definitionally equal after the lossless common
projection of that legacy context.  The allocation map copies the four rates,
the four separate component bounds, and the single five-power absorption
field without changing any scalar expression.

## Direction and nonclaims

Every declaration starts from a supplied `MainEstimateContext` or
`FinalLayerPaperRateAllocation`.  Although the flat legacy context has the
existing common/payload decomposition equivalence, this module does not use
its inverse to extend arbitrary common data.  It constructs no legacy
enumeration, legacy context, or legacy allocation from common data and gives
no reverse allocation map.

The bridge does not infer a componentwise bound from an aggregate budget,
construct a small-epsilon threshold or a standalone allocation inhabitant
from a common context alone, absorb the five powers, reconstruct a Formulae
package, prove a high-dimensional remainder estimate, or establish
Proposition 5.18, a uniform-time statement, or Theorem 1.  Its three lexical
imports are the direct owners of the common allocation, legacy allocation,
and common-context projection used below.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The Step-4 budget is definitionally unchanged by the lossless
legacy-to-common context projection. -/
theorem commonFinalLayerStepFourBudget_legacy_eq
    (ctx : MainEstimateContext d) (s : ℕ) :
    commonFinalLayerStepFourBudget
        (mainEstimateContextEquivCommonLegacy d ctx).1 s =
      finalLayerStepFourBudget ctx s := by
  rfl

/-- Project a supplied legacy allocation to the identical scalar allocation
on its common context.  No reverse allocation map is asserted. -/
def FinalLayerPaperRateAllocation.toCommon
    {ctx : MainEstimateContext d} {s : ℕ} {A : ℝ}
    (allocation : FinalLayerPaperRateAllocation ctx s A) :
    CommonFinalLayerPaperRateAllocation
      (mainEstimateContextEquivCommonLegacy d ctx).1 s A where
  stepFourRate := allocation.stepFourRate
  stepTwoRate := allocation.stepTwoRate
  stepThreeRate := allocation.stepThreeRate
  stepFiveRate := allocation.stepFiveRate
  stepFourBound := allocation.stepFourBound
  stepTwoBound := allocation.stepTwoBound
  stepThreeBound := allocation.stepThreeBound
  stepFiveBound := allocation.stepFiveBound
  allocatedPowers_le_paperTheta :=
    allocation.allocatedPowers_le_paperTheta

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.commonFinalLayerStepFourBudget_legacy_eq
#print axioms Boltzmann.Estimates.FinalLayerPaperRateAllocation.toCommon
