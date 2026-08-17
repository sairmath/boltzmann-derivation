import Boltzmann.Main.Proposition518Equation579AggregateInitialSeries

/-!
# Raw aggregate cumulant representation for equation (5.79)

## Source map

Equation (3.15) on printed page 34 is the complete finite subset expansion
of the correlation in cumulants.  Equation (3.16) identifies the zero-time
one-particle factor with the normalized initial density, and the zero-layer
clause of equation (3.18) identifies the truncated correlation with the
complete layer-zero cumulant aggregate.  Equation (5.70) on printed page 54
uses that aggregate as the zero-time target.

On printed pages 54--55, equations (5.74)--(5.79) expand the same target into
the initial factorial series, apply retained-subset inclusion-exclusion and
the Penrose fiber expansion, and regroup the result by the retained carrier
`H0`.  The imported source theorem constructs the complete aggregate initial-
series identity from equation (3.16) and the supplied initial-law match.  The
previous aggregate boundary proves that, under equations (3.15), (3.16), and
(3.18), the layer-zero truncation match, and the original-flow match, this
source identity is equivalent to the raw all-`H0` Penrose aggregate
representing the complete layer-zero cumulant expansion almost everywhere.

The theorem below performs exactly that composition.  Thus the raw aggregate
representation is no longer a separate premise once the displayed structural
equations and both law/flow matches are supplied.

## Scope and nonclaims

The conclusion is aggregate-only.  It contains the finite sum over every
`H0`, including the empty carrier, but it neither extracts nor proves an
equality for any individual `H0` summand.  In particular, no aggregate
equality is reversed termwise.  The theorem constructs no `RepresentationAt`,
factor-through property, locality statement, cross-sector coherence,
permutation equivariance, raw Penrose lift, or separate empty-cumulant
normalization.

This module does not by itself prove the termwise form of full equation
(5.79), equations (5.81) or (5.82), Proposition 5.18, a zero-time bound or
rate, the missing `B0` estimate, a positive-time estimate, or Theorem 1.
-/

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Molecule Boltzmann.Statistical
  MeasureTheory

noncomputable section

set_option autoImplicit false
set_option warningAsError true

/-- The constructed aggregate initial-series identity and its exact boundary
equivalence give the complete raw Penrose aggregate representation.  No
individual retained-carrier identity is inferred. -/
theorem proposition518Equation579RawAggregateCumulantRepresentation_of_initialLaw
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (h315 : Proposition325Equation315 data)
    (h316 : Proposition325Equation316 data classes integrals)
    (h318 : Proposition325Equation318 data classes integrals)
    (hzero : Proposition325LayerZeroTruncationMatch data)
    (hflow : data.MatchesOriginalFlow initial originalFlow)
    (hinitial : data.MatchesInitialLaw initial) :
    Proposition518Equation579RawAggregateCumulantRepresentation data := by
  exact
    (proposition518Equation579AggregateInitialSeriesIdentity_iff_rawAggregateCumulantRepresentation
      h315 h316 h318 hzero hflow).mp
        (proposition518Equation579AggregateInitialSeriesIdentity h316 hinitial)

end

end Boltzmann.Main
