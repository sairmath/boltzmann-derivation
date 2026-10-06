module

public import Boltzmann.Estimates.Main
public import Boltzmann.Molecule.Proposition325ExactRootFiberFormula

/-!
# Exact-root-fiber main-estimate context boundary

## Source map and representation boundary

Proposition 3.25 and equation (3.14) start on printed page 33; equations
(3.15)--(3.20) are on printed page 34.  The page-62 assembly combines that
formula package with Propositions 6.1--6.3, so all four inputs must refer to
one parameter block and one collection of Section 4--5 data.  The existing
`MainEstimateContext` enforces that dependency, but also stores the legacy
global class enumerations and their dependent integral realizations in the
same flat structure.

This module splits the flat structure into a representation-independent
common context and a dependent implementation payload.  The split of the
existing legacy structure is a genuine equivalence.  In contrast, the map
from a legacy payload to an exact-root-fiber payload is deliberately only
one-way: it restricts the global enumerations to the paper-query fibers and
does not extend fixed-root data back to a global enumeration.

The dependencies and literal carriers are unchanged.  The common context
keeps the same parameter block, dimension compatibility, weight, constant
sequence, solution, and complete `Proposition325Dependencies`.  Each integral
package still depends on that same `data.fA` and its own class package.  The
exact regular-`F` field ranges over every `H subset [A_ell]`; `FError` ranges
over `1 <= s <= A_ell` at root `[s]`; and `FTruncationError` ranges over
`1 <= s <= A_L` at root `[s]` for every positive layer.  The terminal cap is
not replaced by `A_ell`.

The separate `Proposition325RepresentationNeutralConsumerView` owner module
provides the common downstream projection and is not repeated here.  That
view is not a complete `Proposition325Formulae` package.  This module does not
migrate `MainEstimates`, the positive-time context family, or any page-62
consumer.  It constructs no enumeration, integral realization, or formula
package from a common context or molecule data alone: every exact object
returned below requires the corresponding legacy payload or formula proof.
It constructs no existence inhabitant and proves no Proposition 5.18 result,
analytic rate, or Theorem 1 statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.Molecule

noncomputable section

/-! ## Common data and dependent implementation payloads -/

/-- Exactly the representation-independent fields of `MainEstimateContext`.

The complete dependency package is retained, so its initial-law fields,
paper-configuration carriers, and approximate density are not reconstructed
through an unrelated parameter package. -/
structure MainEstimateCommonContext (d : ℕ) where
  parameters : Proposition325Parameters
  dimension_compatible : parameters.DimensionCompatible d
  beta : ℝ
  beta_positive : 0 < beta
  Cstar : ℕ → ℝ
  Cstar_positive : ∀ j, 1 ≤ j → j ≤ 15 → 0 < Cstar j
  solution : TimeDependentDensity d
  data : Proposition325Dependencies d parameters

/-- The legacy global-enumeration fields dependent on one fixed common
context. -/
structure Proposition325LegacyEnumerationPayload
    {d : ℕ} (ctx : MainEstimateCommonContext d) where
  classes : Proposition325ClassEnumerations ctx.parameters
  integrals : Proposition325IntegralRealizations d ctx.parameters
    ctx.data.fA classes

/-- The exact-root-fiber fields dependent on the same common context. -/
structure Proposition325ExactRootFiberEnumerationPayload
    {d : ℕ} (ctx : MainEstimateCommonContext d) where
  classes : Proposition325ExactRootFiberClassEnumerations ctx.parameters
  integrals : Proposition325ExactRootFiberIntegralRealizations d
    ctx.parameters ctx.data.fA classes

/-! ## Lossless flat decomposition and one-way compatibility -/

/-- The current flat legacy context is exactly a common context paired with
its dependent legacy implementation payload. -/
def mainEstimateContextEquivCommonLegacy (d : ℕ) :
    MainEstimateContext d ≃
      Σ ctx : MainEstimateCommonContext d,
        Proposition325LegacyEnumerationPayload ctx where
  toFun ctx :=
    ⟨{ parameters := ctx.parameters
       dimension_compatible := ctx.dimension_compatible
       beta := ctx.beta
       beta_positive := ctx.beta_positive
       Cstar := ctx.Cstar
       Cstar_positive := ctx.Cstar_positive
       solution := ctx.solution
       data := ctx.data },
     { classes := ctx.classes, integrals := ctx.integrals }⟩
  invFun package :=
    { parameters := package.1.parameters
      dimension_compatible := package.1.dimension_compatible
      beta := package.1.beta
      beta_positive := package.1.beta_positive
      Cstar := package.1.Cstar
      Cstar_positive := package.1.Cstar_positive
      solution := package.1.solution
      data := package.1.data
      classes := package.2.classes
      integrals := package.2.integrals }
  left_inv ctx := by cases ctx; rfl
  right_inv package := by
    rcases package with ⟨ctx, payload⟩
    cases ctx
    cases payload
    rfl

/-- Restrict a legacy payload to the exact paper-query root fibers.

This is not an equivalence and no reverse map is asserted. -/
noncomputable def Proposition325LegacyEnumerationPayload.toExactRootFiber
    {d : ℕ} {ctx : MainEstimateCommonContext d}
    (payload : Proposition325LegacyEnumerationPayload ctx) :
    Proposition325ExactRootFiberEnumerationPayload ctx where
  classes := payload.classes.toExactRootFiber
  integrals := payload.integrals.toExactRootFiber

/-! ## Exact context and Proposition-3.25 predicate -/

/-- A common theorem-facing context paired with only the exact fixed-root
enumeration and realization premises used by Proposition 3.25. -/
abbrev ExactRootFiberMainEstimateContext (d : ℕ) :=
  Σ ctx : MainEstimateCommonContext d,
    Proposition325ExactRootFiberEnumerationPayload ctx

/-- Complete Proposition 3.25 over an exact-root-fiber main context. -/
abbrev ExactRootFiberProposition325Data
    {d : ℕ} (ctx : ExactRootFiberMainEstimateContext d) : Prop :=
  Proposition325ExactRootFiberFormulae ctx.1.data ctx.2.classes
    ctx.2.integrals

/-- Restrict the implementation payload of a legacy context while retaining
all of its common fields definitionally. -/
noncomputable def MainEstimateContext.toExactRootFiber
    {d : ℕ} (ctx : MainEstimateContext d) :
    ExactRootFiberMainEstimateContext d :=
  let package := mainEstimateContextEquivCommonLegacy d ctx
  ⟨package.1, package.2.toExactRootFiber⟩

/-- A legacy Proposition-3.25 proof restricts along the one-way context map
to the complete exact-root-fiber formula package. -/
theorem Proposition325Data.toExactRootFiber
    {d : ℕ} {ctx : MainEstimateContext d}
    (h : Proposition325Data ctx) :
    ExactRootFiberProposition325Data ctx.toExactRootFiber :=
  Boltzmann.Molecule.Proposition325Formulae.toExactRootFiber h

end

end Boltzmann.Estimates
