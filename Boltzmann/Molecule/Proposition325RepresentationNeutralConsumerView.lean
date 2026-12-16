module

public import Boltzmann.Molecule.Proposition325ExactRootFiberFormula

/-!
# Representation-neutral Proposition 3.25 consumer view

## Source map

Proposition 3.25 and equation (3.14) start on printed page 33.  Equations
(3.15)--(3.20) are on printed page 34.  The final assembly on printed page 62
uses only a representation-independent part of those formulae: equations
(3.14), (3.15), and (3.19), the empty-cumulant convention, and the zero-layer
and positive-layer decomposition clauses of equation (3.18).  The zero-time
chain additionally consumes the initial-value clause of equation (3.16).
The convention `E_empty = 1` is stated in the hypothesis of Proposition 5.16
on printed page 49 rather than repeated in equation (3.15); the page-62
argument uses it when separating the empty subset from that expansion.

This module names exactly those clauses.  The layer-zero error statement keeps
`1 <= s <= A_0`.  The positive-layer split keeps a literal positive layer
`ell` and `1 <= s <= A_ell`.  No particle-cap monotonicity is used.  The
module remains in the molecule layer so both molecule-level initial-density
bridges and higher estimate-level consumers can use it without an import
cycle.

## Representation boundary and nonclaims

The view is a consumer projection, not a replacement for either complete
`Proposition325Formulae` package.  In particular, the complete legacy and
exact-root-fiber packages retain equation (3.16)'s positive-layer molecule
sums, equation (3.17), equation (3.18)'s `FError` bound, all individual `L1`
premises, and equation (3.20) with its terminal `A_L` cap.  The exact package
also retains every literal root carrier and dependent fixed-root index.

There is one projection from each complete package to the common view.  The
two packages are not asserted equivalent, and there is no reverse map.  No
class-level statement is inferred from an aggregate identity.  This module
does not migrate `MainEstimateContext`, construct any formula or existence
inhabitant, prove a fixed-root fiber finite, or establish Proposition 5.18,
an analytic estimate, a rate, or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- The initial-value clause of equation (3.16). -/
def Proposition325InitialApproximation
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ z : Boltzmann.PhasePoint d,
    data.fA 0 z = data.initialOneParticleDensityReal z

/-- The layer-zero clause of equation (3.18), on `1 <= s <= A_0`. -/
def Proposition325InitialTotalErrorZero
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
    ∀ z : PaperConfiguration d s, data.totalError s 0 z = 0

/-- The positive-layer error split in equation (3.18), on
`1 <= s <= A_ell`. -/
def Proposition325PositiveLayerTotalErrorSplit
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
    1 ≤ s → s ≤ parameters.A ell.1 →
      ∀ z : PaperConfiguration d s,
        data.totalError s (parameters.layerTime ell.1) z =
          data.errorOne s (parameters.layerTime ell.1) z +
            data.errorTwo s (parameters.layerTime ell.1) z

/-- The representation-independent part of Proposition 3.25 actually read by
the page-62 and zero-time consumers.

Possessing this view alone does not mean that either complete Proposition-3.25
formula package has been constructed. -/
structure Proposition325RepresentationNeutralConsumerView
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop where
  equation314 : Proposition325Equation314 data
  equation315 : Proposition325Equation315 data
  emptyCumulant : Proposition325EmptyCumulant data
  initialApproximation : Proposition325InitialApproximation data
  initialTotalErrorZero : Proposition325InitialTotalErrorZero data
  positiveLayerTotalErrorSplit :
    Proposition325PositiveLayerTotalErrorSplit data
  equation319 : Proposition325Equation319 data

/-- Project a complete legacy formula package to the common consumer view. -/
theorem Proposition325Formulae.toRepresentationNeutralConsumerView
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (formulae : Proposition325Formulae data classes integrals) :
    Proposition325RepresentationNeutralConsumerView data where
  equation314 := formulae.equation314
  equation315 := formulae.equation315
  emptyCumulant := formulae.emptyCumulant
  initialApproximation := formulae.equation316.1
  initialTotalErrorZero := formulae.equation318.1
  positiveLayerTotalErrorSplit := formulae.equation318.2.1
  equation319 := formulae.equation319

/-- Project a complete exact-root-fiber formula package to the same consumer
view. -/
theorem
    Proposition325ExactRootFiberFormulae.toRepresentationNeutralConsumerView
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ExactRootFiberClassEnumerations parameters}
    {integrals : Proposition325ExactRootFiberIntegralRealizations d parameters
      data.fA classes}
    (formulae : Proposition325ExactRootFiberFormulae data classes integrals) :
    Proposition325RepresentationNeutralConsumerView data where
  equation314 := formulae.equation314
  equation315 := formulae.equation315
  emptyCumulant := formulae.emptyCumulant
  initialApproximation := formulae.equation316.1
  initialTotalErrorZero := formulae.equation318.1
  positiveLayerTotalErrorSplit := formulae.equation318.2.1
  equation319 := formulae.equation319

end


end Boltzmann.Molecule
