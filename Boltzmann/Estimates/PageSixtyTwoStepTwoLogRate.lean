module

public import Boltzmann.Estimates.PageSixtyTwoStepTwoRate

/-!
# A conditional logarithmic boundary for the page-62 Step-2 budget

Printed page 62 iterates equation (3.19) and declares the resulting layer
budget negligible by the qualitative hierarchy (1.33).  This module records
an exact sufficient logarithmic comparison for one already fixed parameter
context.  Exponentiating that comparison gives the existing pointwise
Step-2 threshold and hence the complete finite budget.

The future-layer sum retains the factor `2` from equation (3.19) and the
literal carrier `Finset.Icc (k + 1) ell`; the outer carrier remains
`Finset.Icc 1 ell` because Proposition 3.25(3) gives `Err(0) = 0`.  Thus this
is a derived boundary for the proved recursion, not the page-62 shorthand.

This module does not construct Definition 1.6's epsilon threshold, interpret
the qualitative symbols `\gg` or `\ll` numerically, vary a fixed `tau` with
epsilon, or provide an across-epsilon parameter family.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

variable {d : ℕ}

private theorem exp_log_layerFactor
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

/-- A per-layer logarithmic comparison implies the exact Step-2 pointwise
threshold.  Its leading `log ell` allocates one `ell`th of the target power
to each of the exactly `ell` indices in `Finset.Icc 1 ell`. -/
theorem stepTwoPointwiseThresholdAtRate_of_log
    {ctx : MainEstimateContext d} {ell : ℕ} {rho : ℝ}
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
    StepTwoPointwiseThresholdAtRate ctx ell rho := by
  intro k hk
  unfold stepTwoLayerSummand layerFactor
  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (by exact_mod_cast (Nat.ne_of_gt hell)))
    (Or.inl (ENNReal.natCast_ne_top ell))).2
  rw [← ENNReal.ofReal_prod_of_nonneg]
  · rw [← ENNReal.ofReal_mul
      (Real.rpow_nonneg
        (show 0 ≤ (((ctx.parameters.tau.1 : NNReal) : ℝ)) by positivity) _)]
    rw [← ENNReal.ofReal_natCast]
    rw [← ENNReal.ofReal_mul
      (mul_nonneg
        (Real.rpow_nonneg
          (show 0 ≤ (((ctx.parameters.tau.1 : NNReal) : ℝ)) by positivity) _)
        (Finset.prod_nonneg fun _ _ ↦ zpow_nonneg
          ctx.parameters.epsilon_positive.le _))]
    apply ENNReal.ofReal_le_ofReal
    have hellReal : 0 < (ell : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hell)
    have htau : 0 < (((ctx.parameters.tau.1 : NNReal) : ℝ)) :=
      ctx.parameters.tau.2
    have hexp := Real.exp_le_exp.mpr (hlog k hk)
    rw [Real.exp_add, Real.exp_add, Real.exp_log hellReal,
      ← Real.rpow_def_of_pos htau, Real.exp_sum] at hexp
    simp_rw [exp_log_layerFactor ctx.parameters.epsilon_positive d
      ctx.parameters.Lambda ctx.parameters.A] at hexp
    rw [← Real.rpow_def_of_pos ctx.parameters.epsilon_positive] at hexp
    nlinarith [hexp]
  · intro j hj
    exact (zpow_pos ctx.parameters.epsilon_positive _).le

/-- The same per-layer logarithmic comparison closes the complete positive-
layer Step-2 budget. -/
theorem stepTwoClosureAtRate_of_log
    {ctx : MainEstimateContext d} {ell : ℕ} {rho : ℝ}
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
    StepTwoClosureAtRate ctx ell rho :=
  stepTwoClosureAtRate_of_pointwiseThreshold hell
    (stepTwoPointwiseThresholdAtRate_of_log hell hlog)

end

end Boltzmann.Estimates
