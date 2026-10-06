module

public import Boltzmann.Estimates.PageSixtyTwoCommonTerminalRate
public import Boltzmann.Estimates.PageSixtyTwoTerminalRate
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary

/-!
# Legacy-to-common terminal-rate bridge

## Source map

Equation (1.18) on printed page 6 is the correlation error controlled by the
five final contributions assembled on printed page 62.  Proposition 5.16 on
printed page 49 fixes `E_empty = 1` by convention when the empty subset is
separated; the terminal quantities bridged here preserve the tensor mass
factor used by that branch without reproving the normalization.

Proposition 6.1 on printed page 61 supplies the final-layer one-particle gap
used in Step 3 on printed page 62.  The gap keeps the closed unit-position-ball
volume, Gaussian mass at the terminal weight, and terminal epsilon power.  The
mass bound remains exactly one plus that gap.  Step 3 remains
`s * massBound^(s - 1) * gap`, Step 4 reuses the same mass bound, and Step 5
retains its complete excluded-overlap factor: `s^2`, `ENNReal.ofReal A`,
`(pi / (2 * beta))^(d / 2)`, `epsilon^d`, and the Euclidean ball-volume
constant.

## Direction and nonclaims

Each theorem starts with an already supplied `MainEstimateContext` and
compares one legacy scalar quantity with the same quantity on its lossless
common projection.  Every equality is definitional.  The dimension, epsilon,
layer count, terminal weight and exponent, beta, amplitude, powers, and
normalizations are unchanged.  The statements hold in every dimension and
introduce no lattice-cover or sign premise; in particular, the Step-5
amplitude remains under `ENNReal.ofReal A`.

This module constructs no common-to-legacy context, enumeration, integral
realization, Formulae package, rate threshold, terminal scalar bound,
allocation, high-dimensional remainder estimate, or aggregate-to-termwise
implication.  It proves no Proposition 5.18 result, uniform-time statement,
or Theorem 1 conclusion.  Its three lexical imports are the direct owners of
the common quantities, the legacy quantities, and the supplied legacy-context
projection used below.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

noncomputable section

variable {d : ℕ}

/-- The terminal one-particle gap is definitionally unchanged on the common
projection of a supplied legacy context. -/
theorem commonFinalOneParticleGap_legacy_eq
    (ctx : MainEstimateContext d) :
    commonFinalOneParticleGap
        (mainEstimateContextEquivCommonLegacy d ctx).1 =
      finalOneParticleGap ctx := by
  rfl

/-- The terminal mass bound is definitionally unchanged on the common
projection of a supplied legacy context. -/
theorem commonFinalMassBound_legacy_eq
    (ctx : MainEstimateContext d) :
    commonFinalMassBound
        (mainEstimateContextEquivCommonLegacy d ctx).1 =
      finalMassBound ctx := by
  rfl

/-- The Step-3 tensor-difference budget is definitionally unchanged. -/
theorem commonFinalStepThreeBudget_legacy_eq
    (ctx : MainEstimateContext d) (s : ℕ) :
    commonFinalStepThreeBudget
        (mainEstimateContextEquivCommonLegacy d ctx).1 s =
      finalStepThreeBudget ctx s := by
  rfl

/-- The Step-5 excluded-overlap budget is definitionally unchanged. -/
theorem commonFinalStepFiveBudget_legacy_eq
    (ctx : MainEstimateContext d) (s : ℕ) (A : ℝ) :
    commonFinalStepFiveBudget
        (mainEstimateContextEquivCommonLegacy d ctx).1 s A =
      finalStepFiveBudget ctx s A := by
  rfl

end


end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.commonFinalOneParticleGap_legacy_eq
#print axioms Boltzmann.Estimates.commonFinalMassBound_legacy_eq
#print axioms Boltzmann.Estimates.commonFinalStepThreeBudget_legacy_eq
#print axioms Boltzmann.Estimates.commonFinalStepFiveBudget_legacy_eq
