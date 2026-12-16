module

public import Boltzmann.Estimates.PageSixtyTwoCommonStepTwoRate
public import Boltzmann.Estimates.Proposition325CommonLayerErrorIteration
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Molecule.CumulantFormula

/-!
# Representation-neutral logarithmic boundary for page-62 Step 2

## Source map

Equation (3.18) on printed page 34 supplies the zero-layer identity and error
split, and equation (3.19) on the same page supplies the positive-layer
amplification.  Equation (6.4) in Proposition 6.2 on printed page 61 bounds
the first error.  Step 2 on printed page 62 iterates these inputs and declares
the resulting finite layer budget negligible through the qualitative
parameter hierarchy (1.33), without printing the quantitative
`tau`--`epsilon` comparison needed for a specified epsilon power.

The logarithmic premise below is an exact sufficient boundary for one already
fixed `Proposition325Parameters`. The previous common-context theorems
are compatibility corollaries with unchanged statements.  It keeps the outer positive-layer carrier
`Finset.Icc 1 ell`, because Proposition 3.25(3) gives zero error at layer
zero, and the future-layer carrier `Finset.Icc (k + 1) ell`.  Its source term
is exactly `tau^(Lambda_k / 10)`.  Every future-layer contribution retains
the factor `2` from equation (3.19) in
`-2(d-1) Lambda_j^2 A_j`; the shortened product displayed on printed page 62
omits that factor, and no bridge to that stronger shorthand is asserted.

The first public theorem exponentiates the supplied per-layer logarithmic
comparison and proves the exact parameter pointwise threshold at the same
`ell`, `rho`, and epsilon.  The second only feeds that pointwise fact
to the committed positive-layer sum theorem.  The quantifier dependencies
`1 <= ell` and `forall k in Finset.Icc 1 ell` remain explicit.  Both results
are all-dimensional and introduce no lattice-cover premise.

## Nonclaims and ownership

This module does not derive the logarithmic comparison from the paper's
qualitative hierarchy, construct Definition 1.6's epsilon threshold, vary a
fixed `tau` with epsilon, or provide an across-epsilon parameter family.  It
does not infer a pointwise fact from an aggregate budget, construct a legacy
context or legacy rate wrapper, use a reverse representation map, rebuild a
Formulae package, absorb the final five powers, prove a high-dimensional
remainder estimate, or establish Proposition 5.18, a uniform-time statement,
or Theorem 1.

The four lexical imports are the direct owners of the common Step-2 rate API,
the exact common equation-(3.19) layer factor unfolded by the proof, the
common context used in the public signatures, and the paper parameter fields
projected throughout the logarithmic comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped BigOperators ENNReal NNReal

noncomputable section

variable {d : ℕ}

private theorem exp_log_commonLayerFactor
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (d : ℕ) (Lambda A : ℕ → ℕ) (j : ℕ) :
    Real.exp
        (Real.log epsilon *
          (-((2 * (d - 1) * (Lambda j) ^ 2 * A j : ℕ) : ℝ))) =
      epsilon ^
        (-((2 * (d - 1) * (Lambda j) ^ 2 * A j : ℕ) : ℤ)) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hepsilon]
  congr 2
  norm_num

/-- Exponentiate the same per-layer logarithmic comparison using only
its original parameter block. -/
theorem parameterStepTwoPointwiseThresholdAtRate_of_log
    {parameters : Proposition325Parameters} {ell : ℕ} {rho : ℝ}
    (hell : 1 ≤ ell)
    (hlog : ∀ k ∈ Finset.Icc 1 ell,
      Real.log (ell : ℝ) +
          Real.log (((parameters.tau.1 : NNReal) : ℝ)) *
            ((parameters.Lambda k : ℝ) / 10) +
          ∑ j ∈ Finset.Icc (k + 1) ell,
            Real.log parameters.epsilon *
              (-((2 * (d - 1) * (parameters.Lambda j) ^ 2 *
                parameters.A j : ℕ) : ℝ)) ≤
        Real.log parameters.epsilon * rho) :
    ParameterStepTwoPointwiseThresholdAtRate d parameters ell rho := by
  intro k hk
  unfold parameterStepTwoLayerSummand
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (by exact_mod_cast (Nat.ne_of_gt hell)))
    (Or.inl (ENNReal.natCast_ne_top ell))).2
  rw [← ENNReal.ofReal_prod_of_nonneg]
  · rw [← ENNReal.ofReal_mul
      (Real.rpow_nonneg
        (show 0 ≤ (((parameters.tau.1 : NNReal) : ℝ)) by positivity) _)]
    rw [← ENNReal.ofReal_natCast]
    rw [← ENNReal.ofReal_mul
      (mul_nonneg
        (Real.rpow_nonneg
          (show 0 ≤ (((parameters.tau.1 : NNReal) : ℝ)) by positivity) _)
        (Finset.prod_nonneg fun _ _ ↦ zpow_nonneg
          parameters.epsilon_positive.le _))]
    apply ENNReal.ofReal_le_ofReal
    have hellReal : 0 < (ell : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hell)
    have htau : 0 < (((parameters.tau.1 : NNReal) : ℝ)) :=
      parameters.tau.2
    have hexp := Real.exp_le_exp.mpr (hlog k hk)
    rw [Real.exp_add, Real.exp_add, Real.exp_log hellReal,
      ← Real.rpow_def_of_pos htau, Real.exp_sum] at hexp
    simp_rw [exp_log_commonLayerFactor parameters.epsilon_positive d
      parameters.Lambda parameters.A] at hexp
    rw [← Real.rpow_def_of_pos parameters.epsilon_positive] at hexp
    nlinarith [hexp]
  · intro j hj
    exact (zpow_pos parameters.epsilon_positive _).le

/-- The parameter-only logarithmic comparison closes the original budget. -/
theorem parameterStepTwoClosureAtRate_of_log
    {parameters : Proposition325Parameters} {ell : ℕ} {rho : ℝ}
    (hell : 1 ≤ ell)
    (hlog : ∀ k ∈ Finset.Icc 1 ell,
      Real.log (ell : ℝ) +
          Real.log (((parameters.tau.1 : NNReal) : ℝ)) *
            ((parameters.Lambda k : ℝ) / 10) +
          ∑ j ∈ Finset.Icc (k + 1) ell,
            Real.log parameters.epsilon *
              (-((2 * (d - 1) * (parameters.Lambda j) ^ 2 *
                parameters.A j : ℕ) : ℝ)) ≤
        Real.log parameters.epsilon * rho) :
    ParameterStepTwoClosureAtRate d parameters ell rho :=
  parameterStepTwoClosureAtRate_of_pointwiseThreshold hell
    (parameterStepTwoPointwiseThresholdAtRate_of_log hell hlog)

/-- A per-layer logarithmic comparison implies the exact common Step-2
pointwise threshold. -/
theorem commonStepTwoPointwiseThresholdAtRate_of_log
    {ctx : MainEstimateCommonContext d} {ell : ℕ} {rho : ℝ}
    (hell : 1 ≤ ell)
    (hlog : ∀ k ∈ Finset.Icc 1 ell,
      Real.log (ell : ℝ) +
          Real.log (((ctx.parameters.tau.1 : NNReal) : ℝ)) *
            ((ctx.parameters.Lambda k : ℝ) / 10) +
          ∑ j ∈ Finset.Icc (k + 1) ell,
            Real.log ctx.parameters.epsilon *
              (-((2 * (d - 1) * (ctx.parameters.Lambda j) ^ 2 *
                ctx.parameters.A j : ℕ) : ℝ)) ≤
        Real.log ctx.parameters.epsilon * rho) :
    CommonStepTwoPointwiseThresholdAtRate ctx ell rho := by
  exact parameterStepTwoPointwiseThresholdAtRate_of_log
    (d := d) (parameters := ctx.parameters) hell hlog

/-- The same logarithmic comparison closes the complete common positive-layer
Step-2 budget. -/
theorem commonStepTwoClosureAtRate_of_log
    {ctx : MainEstimateCommonContext d} {ell : ℕ} {rho : ℝ}
    (hell : 1 ≤ ell)
    (hlog : ∀ k ∈ Finset.Icc 1 ell,
      Real.log (ell : ℝ) +
          Real.log (((ctx.parameters.tau.1 : NNReal) : ℝ)) *
            ((ctx.parameters.Lambda k : ℝ) / 10) +
          ∑ j ∈ Finset.Icc (k + 1) ell,
            Real.log ctx.parameters.epsilon *
              (-((2 * (d - 1) * (ctx.parameters.Lambda j) ^ 2 *
                ctx.parameters.A j : ℕ) : ℝ)) ≤
        Real.log ctx.parameters.epsilon * rho) :
    CommonStepTwoClosureAtRate ctx ell rho :=
  parameterStepTwoClosureAtRate_of_log
    (d := d) (parameters := ctx.parameters) hell hlog

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.commonStepTwoPointwiseThresholdAtRate_of_log
#print axioms Boltzmann.Estimates.commonStepTwoClosureAtRate_of_log
