module

public import Boltzmann.Estimates.LayerErrorIteration
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Molecule.Proposition325RepresentationNeutralConsumerView

/-!
# Representation-neutral Proposition 3.25 layer-error iteration

## Source map

Printed page 34 states the error decomposition (3.18), including the zero-time
identity and the split into the first and second errors, and bounds the second
error by the previous layer in (3.19).  Printed page 61 bounds the first error
in equation (6.4).  Step 2 on printed page 62 iterates (3.19) and then inserts
(6.4).  This module formalizes the representation-neutral recursion and its
closed symbolic sum.  It deliberately stops before substituting (6.4), so the
page-62 analytic estimate remains a separate consumer step.

There is a source discrepancy in that iteration.  Equation (3.19) prints the
exponent `-2(d-1) Lambda_ell^2 A_ell`, whereas the page-62 shorthand omits the
factor `2`.  The definitions below preserve the factor `2` from the estimate
actually being iterated; they do not assert the shortened page-62 display.

## Representation boundary and nonclaims

The common quantities are definitionally equal to their legacy-context
counterparts, as recorded by three one-way `rfl` bridges.  The recursion core
uses exactly the positive-layer total-error split and equation (3.19); the
closed iteration additionally uses the layer-zero total-error identity.  Its
bundle-facing theorem consumes only `RepresentationNeutralMainEstimates`.

No theorem here accepts a complete legacy or exact-root-fiber formula package,
reconstructs either representation from the neutral view, or proves those
packages equivalent.  No termwise or class-level fact is inferred from an
aggregate identity.  This module proves no first-error estimate, Proposition
5.18 result, quantitative rate, final-time bound, or Theorem 1.

The imports name the direct owners of the abstract iteration and legacy
quantities, the common-context equivalence, the neutral Section-6 bundle,
equation (3.19) and its configuration/norm carriers, and the two neutral
Proposition-3.25 decomposition predicates consumed below.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-! ## Common-context quantities -/

/-- The `L^1` norm of the total Proposition-3.25 error at layer `ell`. -/
def commonLayerErrorNorm (ctx : MainEstimateCommonContext d)
    (s ell : ℕ) : ℝ≥0∞ :=
  paperConfigurationL1Norm
    (ctx.data.totalError s (ctx.parameters.layerTime ell))

/-- The `L^1` norm of the first Proposition-3.25 error at layer `ell`. -/
def commonLayerErrorOneNorm (ctx : MainEstimateCommonContext d)
    (s ell : ℕ) : ℝ≥0∞ :=
  paperConfigurationL1Norm
    (ctx.data.errorOne s (ctx.parameters.layerTime ell))

/-- The equation-(3.19) amplification factor, retaining its printed factor `2`. -/
def commonLayerFactor (ctx : MainEstimateCommonContext d) (ell : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (ctx.parameters.epsilon ^
    (-((2 * (d - 1) * (ctx.parameters.Lambda ell) ^ 2 *
      ctx.parameters.A ell : ℕ) : ℤ)))

/-- The common and legacy total-error norms agree definitionally. -/
theorem commonLayerErrorNorm_legacy_eq
    (ctx : MainEstimateContext d) (s ell : ℕ) :
    commonLayerErrorNorm
        (mainEstimateContextEquivCommonLegacy d ctx).1 s ell =
      layerErrorNorm ctx s ell := rfl

/-- The common and legacy first-error norms agree definitionally. -/
theorem commonLayerErrorOneNorm_legacy_eq
    (ctx : MainEstimateContext d) (s ell : ℕ) :
    commonLayerErrorOneNorm
        (mainEstimateContextEquivCommonLegacy d ctx).1 s ell =
      layerErrorOneNorm ctx s ell := rfl

/-- The common and legacy equation-(3.19) factors agree definitionally. -/
theorem commonLayerFactor_legacy_eq
    (ctx : MainEstimateContext d) (ell : ℕ) :
    commonLayerFactor (mainEstimateContextEquivCommonLegacy d ctx).1 ell =
      layerFactor ctx ell := rfl

/-! ## Minimal neutral core -/

private theorem commonLayerErrorNorm_le_add
    {ctx : MainEstimateCommonContext d} {s ell : ℕ}
    (hmeas : AEMeasurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (hsplit : ∀ z : PaperConfiguration d s,
      ctx.data.totalError s (ctx.parameters.layerTime ell) z =
        ctx.data.errorOne s (ctx.parameters.layerTime ell) z +
          ctx.data.errorTwo s (ctx.parameters.layerTime ell) z) :
    commonLayerErrorNorm ctx s ell ≤
      commonLayerErrorOneNorm ctx s ell +
        paperConfigurationL1Norm
          (ctx.data.errorTwo s (ctx.parameters.layerTime ell)) := by
  unfold commonLayerErrorNorm commonLayerErrorOneNorm paperConfigurationL1Norm
  rw [← lintegral_add_left' hmeas]
  refine lintegral_mono fun z ↦ ?_
  rw [hsplit z, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

/-- The representation-neutral one-step recursion from (3.18)--(3.19). -/
theorem commonLayerErrorNorm_recursion
    {ctx : MainEstimateCommonContext d} {s : ℕ}
    (hmeas : ∀ ell : ℕ, AEMeasurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (hsplit : Proposition325PositiveLayerTotalErrorSplit ctx.data)
    (h319 : Proposition325Equation319 ctx.data)
    (hs1 : 1 ≤ s) {ell : ℕ} (h1 : 1 ≤ ell)
    (hL : ell ≤ ctx.parameters.L)
    (hsA : s ≤ ctx.parameters.A ell) :
    commonLayerErrorNorm ctx s ell ≤
      commonLayerErrorOneNorm ctx s ell +
        commonLayerFactor ctx ell * commonLayerErrorNorm ctx s (ell - 1) := by
  have hmem : ell ∈ Finset.Icc 1 ctx.parameters.L :=
    Finset.mem_Icc.mpr ⟨h1, hL⟩
  have hstep := h319 ⟨ell, hmem⟩ s hs1 hsA
  refine (commonLayerErrorNorm_le_add (hmeas ell)
    (hsplit ⟨ell, hmem⟩ s hs1 hsA)).trans ?_
  gcongr
  exact hstep

/-- The closed symbolic iteration used before equation (6.4) is substituted. -/
theorem commonLayerErrorNorm_le_sum
    {ctx : MainEstimateCommonContext d} {s : ℕ}
    (hmeas : ∀ ell : ℕ, AEMeasurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (hzero : Proposition325InitialTotalErrorZero ctx.data)
    (hsplit : Proposition325PositiveLayerTotalErrorSplit ctx.data)
    (h319 : Proposition325Equation319 ctx.data)
    (hs1 : 1 ≤ s)
    (hsA : ∀ ell : ℕ, ell ≤ ctx.parameters.L →
      s ≤ ctx.parameters.A ell)
    (hs0 : s ≤ ctx.parameters.A 0)
    {ell : ℕ} (hL : ell ≤ ctx.parameters.L) :
    commonLayerErrorNorm ctx s ell ≤
      ∑ k ∈ Finset.Icc 1 ell,
        commonLayerErrorOneNorm ctx s k *
          ∏ j ∈ Finset.Icc (k + 1) ell, commonLayerFactor ctx j := by
  have h0 : commonLayerErrorNorm ctx s 0 = 0 := by
    have hzero : ∀ z : PaperConfiguration d s,
        ENNReal.ofReal |ctx.data.totalError s
          (ctx.parameters.layerTime 0) z| = 0 := by
      intro z
      have htime : ctx.parameters.layerTime 0 = 0 := by
        simp [Proposition325Parameters.layerTime]
      rw [htime, hzero s hs1 hs0 z]
      simp
    unfold commonLayerErrorNorm paperConfigurationL1Norm
    simp [hzero]
  refine le_sum_prod_of_layer_recursion (L := ctx.parameters.L) h0 ?_ ell hL
  intro k hk1 hkL
  exact commonLayerErrorNorm_recursion hmeas hsplit h319 hs1 hk1 hkL
    (hsA k hkL)

/-! ## The bundle-facing consumer -/

/-- The neutral Section-6 bundle supplies exactly the three required clauses. -/
theorem RepresentationNeutralMainEstimates.layerErrorNorm_le_sum
    {ctx : MainEstimateCommonContext d}
    (estimates : RepresentationNeutralMainEstimates ctx) {s : ℕ}
    (hmeas : ∀ ell : ℕ, AEMeasurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (hs1 : 1 ≤ s)
    (hsA : ∀ ell : ℕ, ell ≤ ctx.layerCount →
      s ≤ ctx.parameters.A ell)
    (hs0 : s ≤ ctx.parameters.A 0)
    {ell : ℕ} (hL : ell ≤ ctx.layerCount) :
    commonLayerErrorNorm ctx s ell ≤
      ∑ k ∈ Finset.Icc 1 ell,
        commonLayerErrorOneNorm ctx s k *
          ∏ j ∈ Finset.Icc (k + 1) ell, commonLayerFactor ctx j :=
  commonLayerErrorNorm_le_sum hmeas
    estimates.proposition325.initialTotalErrorZero
    estimates.proposition325.positiveLayerTotalErrorSplit
    estimates.proposition325.equation319 hs1 hsA hs0 hL

end

end Boltzmann.Estimates
