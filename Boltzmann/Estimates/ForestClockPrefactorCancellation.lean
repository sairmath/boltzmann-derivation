module

public import Boltzmann.Estimates.ProjectedClockLogLoss
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# Simultaneous forest clock-prefactor cancellation

Locked arXiv:2408.07818v3, printed93, (9.96)--(9.97).
On the SAME finite blocks, multiply the Gaussian prefactors CT^(5/6)
by their projected-volume factors CT^(-1). Since CT>=1, each remaining
CT^(-1/6) is at most one. The exact factorial loss is bounded with the
original positive width and full real exponent K, then products collect
the exact total atom and omitted counts. No clock-volume identity,
partition, independence or molecule-count estimate is assumed here:
this is the scalar inequality consumed by the actual forest proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ForestClockPrefactorCancellation

open scoped BigOperators ENNReal

/-- The finite product cancellation used after the actual forest partition.
Its coefficient and count bounds are scalar facts, not assumed analytic
estimates. Empty products and empty omitted sets are included. -/
theorem scaled_factorial_product_le_real_power_loss
    {J : Type*} (indices : Finset J) (N k : J → ℕ) (coefficient : J → ℝ)
    (bounded : ∀ j ∈ indices, k j ≤ N j)
    (coefficientOne : ∀ j ∈ indices, 1 ≤ coefficient j)
    (scale tau L K : ℝ) (scaleNonnegative : 0 ≤ scale) (tauPositive : 0 < tau)
    (oneLeL : 1 ≤ L) (exponentNonnegative : 0 ≤ K)
    (countBound : ∀ j ∈ indices, (N j : ℝ) ≤ L ^ K) (inverseWidthBound : tau⁻¹ ≤ L) :
    ENNReal.ofReal (∏ j ∈ indices, coefficient j ^ (5 / 6 : ℝ) * scale ^ N j) *
        (∏ j ∈ indices, ENNReal.ofReal
          (tau ^ (N j - k j) / coefficient j * ((N j).factorial : ℝ) /
            ((N j - k j).factorial : ℝ))) ≤
      ENNReal.ofReal
        ((scale * tau) ^ (∑ j ∈ indices, N j) *
          L ^ ((K + 1) * ((∑ j ∈ indices, k j) : ℝ))) := by
  have coefficientPositive (j : J) (member : j ∈ indices) : 0 < coefficient j :=
    zero_lt_one.trans_le (coefficientOne j member)
  have prefactorNonnegative (j : J) (member : j ∈ indices) :
      0 ≤ coefficient j ^ (5 / 6 : ℝ) * scale ^ N j :=
    mul_nonneg (Real.rpow_nonneg (coefficientPositive j member).le _) (pow_nonneg scaleNonnegative _)
  have clockNonnegative (j : J) (member : j ∈ indices) :
      0 ≤ tau ^ (N j - k j) / coefficient j * ((N j).factorial : ℝ) /
        ((N j - k j).factorial : ℝ) := by
    have positive := coefficientPositive j member
    positivity
  have factor (j : J) (member : j ∈ indices) :
      (coefficient j ^ (5 / 6 : ℝ) * scale ^ N j) *
          (tau ^ (N j - k j) / coefficient j * ((N j).factorial : ℝ) /
            ((N j - k j).factorial : ℝ)) ≤
        (scale * tau) ^ N j * L ^ ((K + 1) * (k j : ℝ)) := by
    have ratio : coefficient j ^ (5 / 6 : ℝ) / coefficient j ≤ 1 := by
      apply (div_le_one (coefficientPositive j member)).mpr
      exact Real.rpow_le_self_of_one_le (coefficientOne j member) (by norm_num)
    have remainderNonnegative : 0 ≤ scale ^ N j *
        (tau ^ (N j - k j) * ((N j).factorial : ℝ) /
          ((N j - k j).factorial : ℝ)) := by positivity
    have loss := ProjectedClockLogLoss.width_factorial_ratio_le_real_power_loss
      (N j) (k j) (bounded j member) tau L K tauPositive oneLeL exponentNonnegative
      (countBound j member) inverseWidthBound
    calc
      _ = (coefficient j ^ (5 / 6 : ℝ) / coefficient j) *
          (scale ^ N j * (tau ^ (N j - k j) * ((N j).factorial : ℝ) /
            ((N j - k j).factorial : ℝ))) := by ring
      _ ≤ 1 * (scale ^ N j * (tau ^ (N j - k j) * ((N j).factorial : ℝ) /
            ((N j - k j).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_right ratio remainderNonnegative
      _ ≤ scale ^ N j * (tau ^ N j * L ^ ((K + 1) * (k j : ℝ))) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left loss (pow_nonneg scaleNonnegative _)
      _ = _ := by rw [mul_pow]; ring
  rw [← ENNReal.ofReal_prod_of_nonneg clockNonnegative,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg prefactorNonnegative)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ∏ j ∈ indices,
        (coefficient j ^ (5 / 6 : ℝ) * scale ^ N j) *
          (tau ^ (N j - k j) / coefficient j * ((N j).factorial : ℝ) /
            ((N j - k j).factorial : ℝ)) := (Finset.prod_mul_distrib).symm
    _ ≤ ∏ j ∈ indices, (scale * tau) ^ N j * L ^ ((K + 1) * (k j : ℝ)) :=
      Finset.prod_le_prod₀
        (fun j member => mul_nonneg (prefactorNonnegative j member) (clockNonnegative j member))
        factor
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← Real.rpow_sum_of_pos (zero_lt_one.trans_le oneLeL)]
      simp only [← Finset.mul_sum, ← Nat.cast_sum]

end Boltzmann.Molecule.ForestClockPrefactorCancellation
