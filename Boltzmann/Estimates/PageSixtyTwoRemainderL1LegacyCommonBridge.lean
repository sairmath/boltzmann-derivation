module

public import Boltzmann.Estimates.PageSixtyTwoCommonRemainderL1Boundary
public import Boltzmann.Estimates.PageSixtyTwoRemainderL1Boundary
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary

/-!
# Legacy/common page-62 remainder compatibility

Proposition 6.1 on printed page 61 states equations (6.1)--(6.2), and Step 3
on printed page 62 consumes the resulting field-specific `L1` remainder
boundary.  The legacy and common-context predicates preserve exactly the same
phase-point carrier, measure, closed-radius-sqrt(d)-ball volume, Gaussian mass, and
epsilon exponent.  This module records that they are definitionally identical
under the lossless flat/common-legacy context decomposition.

The three lexical imports name the direct owners of the common predicate, the
legacy predicate, and the context equivalence.  The bridge changes only a
record presentation.  It constructs no legacy context from common or
exact-root-fiber data, extends no fixed-root enumeration, reconstructs no
formula package from a consumer view, and proves no all-dimensional remainder
estimate.  In particular, it performs no aggregate-to-termwise inference The author radius correction discharges the lattice-cover premise in every
dimension through the separate geometric coverage theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

noncomputable section

variable {d : ℕ}

/-- The legacy and common remainder boundaries are definitionally equivalent
under the lossless flat/common-legacy context decomposition. -/
theorem proposition61L1RemainderBoundAt_legacy_iff_common
    (ctx : MainEstimateContext d) (ell : ℕ) :
    Proposition61L1RemainderBoundAt ctx ell ↔
      CommonProposition61L1RemainderBoundAt
        (mainEstimateContextEquivCommonLegacy d ctx).1 ell :=
  Iff.rfl

end

end Boltzmann.Estimates
