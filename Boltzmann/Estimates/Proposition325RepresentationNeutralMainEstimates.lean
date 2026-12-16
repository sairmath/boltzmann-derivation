module

public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# Representation-neutral Section 6 main estimates

## Source map

Printed page 61 states the three main estimates used after Proposition 3.25.
Proposition 6.1 is equations (6.1)--(6.2): at every layer `ell`, `f^A` is the
Boltzmann solution at `ell * tau` plus its signed remainder, whose
`Bol_{beta_ell}` norm is bounded by `epsilon ^ theta_ell`.  Proposition 6.2 is
conditional: for a positive layer `ell`, equations (6.1)--(6.2) must hold at
every earlier layer `ell' <= ell - 1` before equations (6.3)--(6.4) follow.
Equation (6.3) ranges over every nonempty finite label set `H` and has exponent
`3 ^ (-d-2) + (Cstar 14) ^ (-1) * |H|`.  Equation (6.4) retains the
Proposition-3.25 range `1 <= s <= A_ell`.  Proposition 6.3, equation (6.5),
retains the final-time range `1 <= s <= A_L`.

Printed page 62 combines those estimates with equations (3.14), (3.15), and
(3.19) from Proposition 3.25.  The bundled input below therefore carries the
existing `Proposition325RepresentationNeutralConsumerView` over the very same
parameter and Section 4--5 data as the three estimates.  It does not replace
that view with either enumeration implementation.

## Representation boundary and nonclaims

The analytic statements depend only on `MainEstimateCommonContext`.  Their
time, weight, exponent, quantifiers, signed and unsigned norm carriers,
normalizations, and conclusions are definitionally the same as the legacy
flat statements in `Main`.  Explicit `rfl` and `Iff.rfl` lemmas record that
lossless compatibility.  A supplied legacy package or a supplied
exact-root-fiber package projects one-way to the neutral package.  No common
or exact package is extended to a legacy global enumeration, and no consumer
view is promoted to complete Proposition-3.25 formulae.

This module proves none of these estimate predicates and constructs no
standalone inhabitant of them from a common context alone.  The projections
below require an already supplied legacy or exact-root-fiber package.  This
module constructs no enumeration or formula package and proves no layer-error
iteration, finite-tensor-product bound, overlap estimate, quantitative rate,
Proposition 5.18 result, or Theorem 1.  In particular, no class-level fact is
inferred from an aggregate identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.Molecule
open scoped ENNReal NNReal

noncomputable section

/-! ## Representation-independent time, weight, and exponent -/

namespace MainEstimateCommonContext

variable {d : ℕ} (ctx : MainEstimateCommonContext d)

/-- The layer count `L`, independent of an enumeration implementation. -/
abbrev layerCount : ℕ := ctx.parameters.L

/-- The real time `ell * tau`. -/
def time (ell : ℕ) : ℝ :=
  ((ctx.parameters.layerTime ell : ℝ≥0) : ℝ)

/-- The weight `beta_ell` of equation (1.34). -/
def weight (ell : ℕ) : ℝ :=
  Boltzmann.layerBeta ctx.parameters.L ctx.beta ell

/-- The exponent `theta_ell` of equation (1.34). -/
def exponent (ell : ℕ) : ℝ :=
  Boltzmann.layerTheta ctx.parameters.L d ell

/-- The equation-(6.1) remainder on the common context. This is the same
canonical difference as the legacy context's `proposition61Remainder`, and is
distinct from the equation-(3.16) `ctx.data.fAError`. -/
def proposition61Remainder (ell : ℕ) : Boltzmann.PhasePoint d → ℝ :=
  fun z => ctx.data.fA (ctx.parameters.layerTime ell) z -
    (ctx.solution (ctx.time ell) z).toReal

theorem layerCount_positive : 0 < ctx.layerCount :=
  ctx.parameters.L_positive

theorem weight_pos {ell : ℕ} (h : ell ≤ ctx.layerCount) :
    0 < ctx.weight ell :=
  Boltzmann.layerBeta_pos h ctx.beta_positive

theorem exponent_pos {ell : ℕ} (h : ell ≤ ctx.layerCount) :
    0 < ctx.exponent ell :=
  Boltzmann.layerTheta_pos h d

theorem weight_anti {i j : ℕ} (h : i ≤ j) :
    ctx.weight j ≤ ctx.weight i :=
  Boltzmann.layerBeta_anti h ctx.beta_positive.le

theorem exponent_anti {i j : ℕ} (h : i ≤ j) :
    ctx.exponent j ≤ ctx.exponent i :=
  Boltzmann.layerTheta_anti h d

end MainEstimateCommonContext

/-! ## Propositions 6.1--6.3 on the common context -/

/-- Equations (6.1)--(6.2) at one layer, with their literal carriers. The
remainder is the canonical approximation/solution difference; `fAError` in
Proposition 3.25 retains only its equation-(3.16) meaning. -/
def CommonProposition61At {d : ℕ} (ctx : MainEstimateCommonContext d)
    (ell : ℕ) : Prop :=
  (∀ z : Boltzmann.PhasePoint d,
      ctx.data.fA (ctx.parameters.layerTime ell) z =
        (ctx.solution (ctx.time ell) z).toReal +
          ctx.proposition61Remainder ell z) ∧
    bolNormReal (ctx.weight ell)
        (ctx.proposition61Remainder ell) ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell)

/-- Proposition 6.1 at every layer, retaining `ell <= L`. -/
def CommonProposition61Bounds {d : ℕ}
    (ctx : MainEstimateCommonContext d) : Prop :=
  ∀ ell : ℕ, ell ≤ ctx.layerCount → CommonProposition61At ctx ell

/-- Equation (6.3), retaining every nonempty finite label set `H`. -/
def CommonProposition62CumulantBound {d : ℕ}
    (ctx : MainEstimateCommonContext d) (ell : ℕ) : Prop :=
  ∀ H : Finset ℕ, H.Nonempty →
    labelConfigurationL1Norm
        (ctx.data.cumulant H (ctx.parameters.layerTime ell)) ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^
        (mainEstimateBaseExponent d + (ctx.Cstar 14)⁻¹ * (H.card : ℝ)))

/-- Equation (6.4), retaining the exact range `1 <= s <= A_ell`. -/
def CommonProposition62ErrorBound {d : ℕ}
    (ctx : MainEstimateCommonContext d) (ell : ℕ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ ctx.parameters.A ell →
    paperConfigurationL1Norm
        (ctx.data.errorOne s (ctx.parameters.layerTime ell)) ≤
      ENNReal.ofReal (((ctx.parameters.tau.1 : ℝ≥0) : ℝ) ^
        ((ctx.parameters.Lambda ell : ℝ) / 10))

/-- The unchanged conjunction of equations (6.3) and (6.4). -/
def CommonProposition62At {d : ℕ} (ctx : MainEstimateCommonContext d)
    (ell : ℕ) : Prop :=
  CommonProposition62CumulantBound ctx ell ∧
    CommonProposition62ErrorBound ctx ell

/-- Conditional Proposition 6.2, with every earlier Proposition-6.1 premise. -/
def CommonProposition62Bounds {d : ℕ}
    (ctx : MainEstimateCommonContext d) : Prop :=
  ∀ ell : ℕ, 1 ≤ ell → ell ≤ ctx.layerCount →
    (∀ ell' : ℕ, ell' < ell → CommonProposition61At ctx ell') →
      CommonProposition62At ctx ell

/-- Proposition 6.1 at all layers supplies, rather than drops, every earlier
layer hypothesis of conditional Proposition 6.2. -/
theorem CommonProposition62Bounds.of_proposition61 {d : ℕ}
    {ctx : MainEstimateCommonContext d}
    (h61 : CommonProposition61Bounds ctx)
    (h62 : CommonProposition62Bounds ctx) {ell : ℕ}
    (hone : 1 ≤ ell) (hL : ell ≤ ctx.layerCount) :
    CommonProposition62At ctx ell :=
  h62 ell hone hL fun _ hlt ↦ h61 _ (le_trans hlt.le hL)

/-- Proposition 6.3, retaining the final range `1 <= s <= A_L`. -/
def CommonProposition63Bounds {d : ℕ}
    (ctx : MainEstimateCommonContext d) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ ctx.parameters.A ctx.layerCount →
    paperConfigurationL1Norm (ctx.data.truncationError s) ≤
      ENNReal.ofReal (ctx.parameters.epsilon ^ mainEstimateBaseExponent d)

/-! ## Lossless compatibility with the legacy flat context -/

theorem commonTime_legacy_eq {d : ℕ} (ctx : MainEstimateContext d)
    (ell : ℕ) :
    (mainEstimateContextEquivCommonLegacy d ctx).1.time ell = ctx.time ell :=
  rfl

theorem commonWeight_legacy_eq {d : ℕ} (ctx : MainEstimateContext d)
    (ell : ℕ) :
    (mainEstimateContextEquivCommonLegacy d ctx).1.weight ell =
      ctx.weight ell :=
  rfl

theorem commonExponent_legacy_eq {d : ℕ} (ctx : MainEstimateContext d)
    (ell : ℕ) :
    (mainEstimateContextEquivCommonLegacy d ctx).1.exponent ell =
      ctx.exponent ell :=
  rfl

theorem commonProposition61At_legacy_iff {d : ℕ}
    (ctx : MainEstimateContext d) (ell : ℕ) :
    CommonProposition61At
        (mainEstimateContextEquivCommonLegacy d ctx).1 ell ↔
      Proposition61At ctx ell :=
  Iff.rfl

theorem commonProposition61Bounds_legacy_iff {d : ℕ}
    (ctx : MainEstimateContext d) :
    CommonProposition61Bounds
        (mainEstimateContextEquivCommonLegacy d ctx).1 ↔
      Proposition61Bounds ctx :=
  Iff.rfl

theorem commonProposition62CumulantBound_legacy_iff {d : ℕ}
    (ctx : MainEstimateContext d) (ell : ℕ) :
    CommonProposition62CumulantBound
        (mainEstimateContextEquivCommonLegacy d ctx).1 ell ↔
      Proposition62CumulantBound ctx ell :=
  Iff.rfl

theorem commonProposition62ErrorBound_legacy_iff {d : ℕ}
    (ctx : MainEstimateContext d) (ell : ℕ) :
    CommonProposition62ErrorBound
        (mainEstimateContextEquivCommonLegacy d ctx).1 ell ↔
      Proposition62ErrorBound ctx ell :=
  Iff.rfl

theorem commonProposition62At_legacy_iff {d : ℕ}
    (ctx : MainEstimateContext d) (ell : ℕ) :
    CommonProposition62At
        (mainEstimateContextEquivCommonLegacy d ctx).1 ell ↔
      Proposition62At ctx ell :=
  Iff.rfl

theorem commonProposition62Bounds_legacy_iff {d : ℕ}
    (ctx : MainEstimateContext d) :
    CommonProposition62Bounds
        (mainEstimateContextEquivCommonLegacy d ctx).1 ↔
      Proposition62Bounds ctx :=
  Iff.rfl

theorem commonProposition63Bounds_legacy_iff {d : ℕ}
    (ctx : MainEstimateContext d) :
    CommonProposition63Bounds
        (mainEstimateContextEquivCommonLegacy d ctx).1 ↔
      Proposition63Bounds ctx :=
  Iff.rfl

/-! ## Representation-neutral page-62 input -/

/-- The four page-62 inputs over one common context, with no enumeration
implementation field. -/
structure RepresentationNeutralMainEstimates {d : ℕ}
    (ctx : MainEstimateCommonContext d) : Prop where
  proposition325 : Proposition325RepresentationNeutralConsumerView ctx.data
  proposition61 : CommonProposition61Bounds ctx
  proposition62 : CommonProposition62Bounds ctx
  proposition63 : CommonProposition63Bounds ctx

namespace RepresentationNeutralMainEstimates

variable {d : ℕ} {ctx : MainEstimateCommonContext d}

/-- Proposition 6.2 at a positive in-range layer, with all earlier premises
discharged from the supplied Proposition 6.1. -/
theorem proposition62At
    (estimates : RepresentationNeutralMainEstimates ctx) {ell : ℕ}
    (hone : 1 ≤ ell) (hL : ell ≤ ctx.layerCount) :
    CommonProposition62At ctx ell :=
  CommonProposition62Bounds.of_proposition61 estimates.proposition61
    estimates.proposition62 hone hL

/-- Equation (6.3) at any positive in-range layer. -/
theorem cumulantBound
    (estimates : RepresentationNeutralMainEstimates ctx) {ell : ℕ}
    (hone : 1 ≤ ell) (hL : ell ≤ ctx.layerCount) :
    CommonProposition62CumulantBound ctx ell :=
  (estimates.proposition62At hone hL).1

/-- Equation (6.4) at any positive in-range layer. -/
theorem errorBound
    (estimates : RepresentationNeutralMainEstimates ctx) {ell : ℕ}
    (hone : 1 ≤ ell) (hL : ell ≤ ctx.layerCount) :
    CommonProposition62ErrorBound ctx ell :=
  (estimates.proposition62At hone hL).2

end RepresentationNeutralMainEstimates

/-! ## Exact-root-fiber input and one-way projections -/

/-- The same analytic estimates paired with a supplied complete
exact-root-fiber Proposition-3.25 package. -/
structure ExactRootFiberMainEstimates {d : ℕ}
    (ctx : ExactRootFiberMainEstimateContext d) : Prop where
  proposition325 : ExactRootFiberProposition325Data ctx
  proposition61 : CommonProposition61Bounds ctx.1
  proposition62 : CommonProposition62Bounds ctx.1
  proposition63 : CommonProposition63Bounds ctx.1

/-- A supplied exact-root-fiber package projects to the neutral input. -/
theorem ExactRootFiberMainEstimates.toRepresentationNeutral {d : ℕ}
    {ctx : ExactRootFiberMainEstimateContext d}
    (estimates : ExactRootFiberMainEstimates ctx) :
    RepresentationNeutralMainEstimates ctx.1 where
  proposition325 :=
    estimates.proposition325.toRepresentationNeutralConsumerView
  proposition61 := estimates.proposition61
  proposition62 := estimates.proposition62
  proposition63 := estimates.proposition63

/-- A supplied legacy package projects to the neutral input over its common
context. -/
theorem MainEstimates.toRepresentationNeutral {d : ℕ}
    {ctx : MainEstimateContext d} (estimates : MainEstimates ctx) :
    RepresentationNeutralMainEstimates
      (mainEstimateContextEquivCommonLegacy d ctx).1 where
  proposition325 :=
    estimates.proposition325.toRepresentationNeutralConsumerView
  proposition61 := estimates.proposition61
  proposition62 := estimates.proposition62
  proposition63 := estimates.proposition63

/-- The legacy-to-exact restriction transports the same analytic proofs.
This map is one-way and supplies no exact-to-legacy extension. -/
theorem MainEstimates.toExactRootFiber {d : ℕ}
    {ctx : MainEstimateContext d} (estimates : MainEstimates ctx) :
    ExactRootFiberMainEstimates ctx.toExactRootFiber where
  proposition325 := estimates.proposition325.toExactRootFiber
  proposition61 := estimates.proposition61
  proposition62 := estimates.proposition62
  proposition63 := estimates.proposition63

end

end Boltzmann.Estimates
