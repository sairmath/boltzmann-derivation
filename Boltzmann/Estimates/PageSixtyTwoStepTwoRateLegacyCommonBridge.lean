module

public import Boltzmann.Estimates.PageSixtyTwoCommonStepTwoRate
public import Boltzmann.Estimates.PageSixtyTwoStepTwoRate
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary

/-!
# Legacy-to-common page-62 Step-2 rate bridge

## Source map

Equation (3.18) on printed page 34 gives the zero-layer identity and error
split, while equation (3.19) on the same page gives the positive-layer
amplification.  Equation (6.4) in Proposition 6.2 on printed page 61 supplies
the first-error estimate used in that iteration.  Step 2 on printed page 62
then calls the resulting layer sum negligible without printing a quantitative
`tau`--`epsilon` threshold.

Both committed Step-2 modules preserve the source-exact positive-layer carrier
`Finset.Icc 1 ell`, the factor `tau^(Lambda_k / 10)` in the `k`-summand, and
the future-layer product over `Finset.Icc (k + 1) ell`.  In particular, their
layer factors retain the factor `2` from equation (3.19) in the exponent
`-2(d-1) Lambda_j^2 A_j`; the shorthand display on printed page 62 omits that
factor.  This module changes none of those carriers, factors, exponents, or
normalizations.

The declarations below state the exact definitional compatibility of the
legacy quantities with their common counterparts after the lossless common
projection of an already supplied `MainEstimateContext`.  They preserve the
same `ell`, `rho`, and `epsilon`, and they are meaningful in every dimension;
no lattice-cover or upper-dimensional premise is introduced.

## Direction and nonclaims

Every declaration starts from a supplied legacy context.  Although the flat
legacy context has the existing common/payload decomposition equivalence,
this module does not use its inverse to extend arbitrary common data.  It
constructs no legacy enumeration or legacy context from common data and
provides no common-to-legacy rate bridge.

The four bridges do not prove either closure predicate, construct the
unprinted small-parameter threshold, infer pointwise estimates from an
aggregate budget, build a rate or allocation package, absorb the final five
powers, reconstruct a Formulae package, prove a high-dimensional remainder
estimate, or establish Proposition 5.18, a uniform-time statement, or
Theorem 1.  Its three lexical imports are the direct owners of the common
Step-2 rate API, legacy Step-2 rate API, and common-context projection used
below.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

noncomputable section

variable {d : ℕ}

/-- The common and legacy Step-2 summands agree definitionally. -/
theorem commonStepTwoLayerSummand_legacy_eq
    (ctx : MainEstimateContext d) (ell k : ℕ) :
    commonStepTwoLayerSummand
        (mainEstimateContextEquivCommonLegacy d ctx).1 ell k =
      stepTwoLayerSummand ctx ell k := by
  rfl

/-- The common and legacy Step-2 budgets agree definitionally. -/
theorem commonStepTwoLayerBudget_legacy_eq
    (ctx : MainEstimateContext d) (ell : ℕ) :
    commonStepTwoLayerBudget
        (mainEstimateContextEquivCommonLegacy d ctx).1 ell =
      stepTwoLayerBudget ctx ell := by
  rfl

/-- The legacy and common aggregate closure predicates are definitionally
identical for a supplied legacy context. -/
theorem stepTwoClosureAtRate_legacy_iff_common
    (ctx : MainEstimateContext d) (ell : ℕ) (rho : ℝ) :
    StepTwoClosureAtRate ctx ell rho ↔
      CommonStepTwoClosureAtRate
        (mainEstimateContextEquivCommonLegacy d ctx).1 ell rho := by
  rfl

/-- The legacy and common pointwise threshold predicates are definitionally
identical for a supplied legacy context. -/
theorem stepTwoPointwiseThresholdAtRate_legacy_iff_common
    (ctx : MainEstimateContext d) (ell : ℕ) (rho : ℝ) :
    StepTwoPointwiseThresholdAtRate ctx ell rho ↔
      CommonStepTwoPointwiseThresholdAtRate
        (mainEstimateContextEquivCommonLegacy d ctx).1 ell rho := by
  rfl

end


end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.commonStepTwoLayerSummand_legacy_eq
#print axioms Boltzmann.Estimates.commonStepTwoLayerBudget_legacy_eq
#print axioms Boltzmann.Estimates.stepTwoClosureAtRate_legacy_iff_common
#print axioms Boltzmann.Estimates.stepTwoPointwiseThresholdAtRate_legacy_iff_common
