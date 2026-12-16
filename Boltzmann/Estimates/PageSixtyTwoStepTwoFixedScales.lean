module

public import Boltzmann.Estimates.Main
public import Boltzmann.Estimates.PageSixtyTwoCommonStepTwoFixedScales
public import Boltzmann.Estimates.PageSixtyTwoStepTwoRate
public import Boltzmann.Estimates.PageSixtyTwoStepTwoRateLegacyCommonBridge
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Molecule.AssociatedTransport
public import Boltzmann.Molecule.CumulantFormula

/-!
# Legacy fixed-scale Step-2 threshold delegated to the common endpoint

## Source map and preserved interface

Definition 1.6 and equation (1.32) give the positive layer width and the
natural-valued recurrences for `A_ell` and `Lambda_ell`.  The two public
recurrence theorems below retain their existing statements exactly.  The
supplied parameter record retains the full `A_terminal_spec`.  This
fixed-scale proof specifically uses only its strict upper consequence
`|log epsilon| < A_L + 1`; it does not identify the natural terminal cap
with that real logarithm or claim to use the lower floor direction.

Equations (3.18)--(3.19) on printed page 34 and equation (6.4) in Proposition
6.2 on printed page 61 supply the positive-layer iteration used in Step 2 on
printed page 62.  The common theorem preserves the outer carrier
`Finset.Icc 1 L`, every future carrier `Finset.Icc (k + 1) L`, the source
power `tau^(Lambda_k / 10)`, and the factor `2` in the equation-(3.19)
exponent.  The shortened page-62 display begins at layer zero and omits that
factor; this module does not identify it with the proved recursion.

The two legacy endpoint signatures are unchanged.  For fixed `d`, `L`, an
upper positive width below one, and an algebraically arbitrary real `rho`,
the bounded-width endpoint chooses its positive epsilon threshold before the
legacy context varies.  Each supplied context must have layer count `L`,
actual positive width at most the upper width, and epsilon at most the
threshold.  The exact-width endpoint retains equality with the fixed width.
Both statements keep `2 <= d` and `1 <= L`; neither assumes `0 < rho`.

## Representation direction and nonclaims

The endpoint proofs call the committed common fixed-scale theorems, project
each already supplied `MainEstimateContext` through
`mainEstimateContextEquivCommonLegacy`, and use only the exact closure
predicate compatibility `stepTwoClosureAtRate_legacy_iff_common`.  They do
not construct a legacy context from arbitrary common data.  The former four
private endpoint-proof helpers are now owned only by the common module and
are not duplicated here.

This module assigns no numerical meaning to the qualitative hierarchy
(1.33).  It does not choose `L`, an upper or actual width, a context, or a
Definition-1.6 scale package; prove `tau = t_fin / L`; derive the upper-width
condition; vary one fixed width with epsilon; construct an across-epsilon
context family; close Steps 3--5; combine thresholds; or construct a rate
allocation.  It supplies no reverse representation, new enumeration,
Formulae package, high-dimensional remainder estimate, Proposition 5.18
result, uniform-time theorem, or Theorem 1 conclusion, and it never infers a
pointwise fact from an aggregate closure.

The seven lexical imports are the direct owners of `MainEstimateContext`,
the common fixed-scale endpoints, the legacy closure predicate and its exact
compatibility bridge, the common projection, `PositiveLayerWidth`, and the
Proposition-3.25 parameter record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## Exact equation-(1.32) recurrence bridges -/

/-- Iterating the two exact equation-(1.32) recurrences expresses every
particle cap as a power of the terminal cap.  This established public
statement is retained byte-for-byte. -/
theorem proposition325_A_eq_terminal_pow
    (parameters : Proposition325Parameters) {k : ℕ}
    (hk : k ≤ parameters.L) :
    parameters.A k =
      parameters.A parameters.L ^
        (((10 * parameters.scaleDimension) ^ 2) ^
          (parameters.L - k)) := by
  induction hk using Nat.decreasingInduction with
  | self => simp
  | of_succ k hk ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hkL : k + 1 ≤ parameters.L := hk
      have hprevious : parameters.A k =
          parameters.Lambda (k + 1) ^
            (10 * parameters.scaleDimension) := by
        simpa using parameters.A_previous_eq (k + 1) hk1 hkL
      rw [hprevious]
      rw [parameters.Lambda_eq (k + 1) hkL, ih]
      have hsub : parameters.L - k =
          (parameters.L - (k + 1)) + 1 := by omega
      simp only [← pow_mul]
      rw [hsub]
      congr 1

/-- Substituting the exact `Lambda_k = A_k^(10d)` recurrence into the
terminal particle-cap formula gives the corresponding cluster-cap formula.
This established public statement is retained byte-for-byte. -/
theorem proposition325_Lambda_eq_terminal_pow
    (parameters : Proposition325Parameters) {k : ℕ}
    (hk : k ≤ parameters.L) :
    parameters.Lambda k =
      parameters.A parameters.L ^
        (((10 * parameters.scaleDimension) ^ 2) ^
            (parameters.L - k) *
          (10 * parameters.scaleDimension)) := by
  rw [parameters.Lambda_eq k hk,
    proposition325_A_eq_terminal_pow parameters hk, ← pow_mul]

/-! ## Supplied-legacy-context compatibility endpoints -/

/-- The existing bounded-width signature delegates through the lossless
common projection of each supplied legacy context. -/
theorem exists_pos_stepTwoClosureAtRate_boundedWidth
    (d L : ℕ) (tauMax : PositiveLayerWidth) (rho : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htauMax_one : (((tauMax.1 : NNReal) : ℝ)) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateContext d,
        ctx.layerCount = L →
        (((ctx.parameters.tau.1 : NNReal) : ℝ)) ≤
          (((tauMax.1 : NNReal) : ℝ)) →
        ctx.parameters.epsilon ≤ ε₀ →
        StepTwoClosureAtRate ctx L rho := by
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_commonStepTwoClosureAtRate_boundedWidth
      d L tauMax rho hd hL htauMax_one
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTauMax hctxEpsilon
  apply (stepTwoClosureAtRate_legacy_iff_common ctx L rho).2
  exact hall (mainEstimateContextEquivCommonLegacy d ctx).1
    hctxL hctxTauMax hctxEpsilon

/-- The existing exact-width signature delegates in the same one-way manner
and retains equality with the fixed positive width. -/
theorem exists_pos_stepTwoClosureAtRate_fixedScales
    (d L : ℕ) (tau : PositiveLayerWidth) (rho : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htau_one : (((tau.1 : NNReal) : ℝ)) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateContext d,
        ctx.layerCount = L → ctx.parameters.tau = tau →
        ctx.parameters.epsilon ≤ ε₀ →
        StepTwoClosureAtRate ctx L rho := by
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_commonStepTwoClosureAtRate_fixedScales
      d L tau rho hd hL htau_one
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx hctxL hctxTau hctxEpsilon
  apply (stepTwoClosureAtRate_legacy_iff_common ctx L rho).2
  exact hall (mainEstimateContextEquivCommonLegacy d ctx).1
    hctxL hctxTau hctxEpsilon

end

end Boltzmann.Estimates
