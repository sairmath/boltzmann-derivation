module

public import Boltzmann.Estimates.ActualMultilayerBoundaryGaussian

/-!
# Fixed-parameter threshold for the original crossing coefficient

Locked arXiv:2408.07818v3, printed94, (9.105)--(9.108), and the
small-epsilon convention in Definition1.6. The actual layer count is
bounded by a fixed natural cap BEFORE the source molecule and epsilon
vary. The crossing coefficient is consequently bounded by a constant
depending only on this cap and the already fixed energy coefficient.
One explicit epsilon threshold absorbs it and the inverse clock width
into the SAME real logarithmic base. No layer count, real exponent or
gamma is rounded, and no desired clock or velocity estimate is assumed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCrossingLogThreshold

/-- The explicit crossing Gaussian is bounded uniformly over the original
finite layer count, including the zero-count algebraic boundary. -/
theorem crossing_coefficient_le_fixed_layer_cap
    (A : ℝ) (nonnegative : 0 ≤ A) (layers cap : ℕ) (bounded : layers ≤ cap) :
    Real.exp ((2 * A) ^ 3 / (1 / (2 * (layers : ℝ))) ^ 2) ≤
      Real.exp ((2 * A) ^ 3 * (2 * (cap : ℝ)) ^ 2) := by
  apply Real.exp_le_exp.mpr
  simp only [one_div, inv_pow, div_inv_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
  apply pow_le_pow_left₀ (by positivity)
  have cast : (layers : ℝ) ≤ (cap : ℝ) := by exact_mod_cast bounded
  linarith

/-- One fixed small-epsilon threshold supplies all three scalar inputs
to the logarithmic prefactor consumer. Its parameters do not depend on
the concrete molecule, velocities, omitted clocks or gamma. -/
theorem original_crossing_and_width_le_log_of_small
    (A tau epsilon : ℝ) (nonnegative : 0 ≤ A)
    (layers cap : ℕ) (bounded : layers ≤ cap) (epsilonPositive : 0 < epsilon)
    (small : epsilon ≤ Real.exp
      (-max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (cap : ℝ)) ^ 2)) tau⁻¹))) :
    3 ≤ |Real.log epsilon| ∧
      Real.exp ((2 * A) ^ 3 / (1 / (2 * (layers : ℝ))) ^ 2) ≤ |Real.log epsilon| ∧
      tau⁻¹ ≤ |Real.log epsilon| := by
  let threshold := max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (cap : ℝ)) ^ 2)) tau⁻¹)
  have logarithm : Real.log epsilon ≤ -threshold :=
    (Real.log_le_iff_le_exp epsilonPositive).mpr small
  have thresholdBound : threshold ≤ |Real.log epsilon| :=
    (by linarith : threshold ≤ -Real.log epsilon).trans (neg_le_abs _)
  have large : (3 : ℝ) ≤ threshold := le_max_left _ _
  have coefficient : Real.exp ((2 * A) ^ 3 * (2 * (cap : ℝ)) ^ 2) ≤ threshold :=
    (le_max_left _ _).trans (le_max_right _ _)
  have width : tau⁻¹ ≤ threshold := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨large.trans thresholdBound,
    (crossing_coefficient_le_fixed_layer_cap A nonnegative layers cap bounded).trans
      (coefficient.trans thresholdBound), width.trans thresholdBound⟩

end Boltzmann.Molecule.ActualCrossingLogThreshold
