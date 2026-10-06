module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Elementary sums for the per-class (14.28) bound (node B5)

Locked arXiv:2408.07818v3, Section 14.3 Point 2: the dyadic velocity
decomposition `|v| ~ 2^k` of the localized input pieces, each piece weighted by
the Gaussian tail `exp(-(gamma/8) 4^k)` and costing a polynomial `2^{k m}` in
the speed cap. This module bounds the dyadic sum:

`dyadic_gaussian_sum_le`:
`∑' k, exp(-(gamma/8) (2^k)^2) * (2^k)^m ≤ 2 (m+1)! (8/gamma)^(m+1)`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open scoped ENNReal

noncomputable section

/-- The Gaussian tail beats every power: `exp(-(gamma/8) x^2) x^m ≤ (m+1)! (8/gamma)^(m+1) / x`
for `x ≥ 1`. -/
theorem gaussian_mul_pow_le {gamma : ℝ} (gammaPositive : 0 < gamma) (m : ℕ) {x : ℝ} (one : 1 ≤ x) :
    Real.exp (-(gamma / 8) * x ^ 2) * x ^ m ≤
      ((m + 1).factorial : ℝ) * (8 / gamma) ^ (m + 1) * x⁻¹ := by
  have xPositive : 0 < x := lt_of_lt_of_le zero_lt_one one
  set y := gamma / 8 * x ^ 2 with hy
  have yNonneg : 0 ≤ y := by positivity
  have factorialPositive : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have taylor := Real.pow_div_factorial_le_exp y yNonneg (m + 1)
  have expPositive := Real.exp_pos y
  -- exp(-y) ≤ (m+1)! / y^(m+1)
  have inverse : Real.exp (-y) ≤ ((m + 1).factorial : ℝ) / y ^ (m + 1) := by
    have yPositive : 0 < y := by positivity
    rw [Real.exp_neg, inv_le_comm₀ expPositive (by positivity), inv_div]
    exact taylor
  have rewriteY : y ^ (m + 1) = (gamma / 8) ^ (m + 1) * x ^ (2 * (m + 1)) := by
    rw [hy, mul_pow, ← pow_mul]
  calc
    Real.exp (-(gamma / 8) * x ^ 2) * x ^ m = Real.exp (-y) * x ^ m := by
      rw [hy]; ring_nf
    _ ≤ ((m + 1).factorial : ℝ) / y ^ (m + 1) * x ^ m :=
      mul_le_mul_of_nonneg_right inverse (by positivity)
    _ = ((m + 1).factorial : ℝ) * (8 / gamma) ^ (m + 1) * (x ^ m / x ^ (2 * (m + 1))) := by
      rw [rewriteY, show (8 / gamma) ^ (m + 1) = ((gamma / 8) ^ (m + 1))⁻¹ by rw [← inv_pow, inv_div]]
      field_simp
    _ ≤ ((m + 1).factorial : ℝ) * (8 / gamma) ^ (m + 1) * x⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ xPositive]
      calc
        x ^ m * x = x ^ (m + 1) := (pow_succ x m).symm
        _ ≤ x ^ (2 * (m + 1)) := pow_le_pow_right₀ one (by omega)

/-- **The dyadic Gaussian sum.** -/
theorem dyadic_gaussian_sum_le {gamma : ℝ} (gammaPositive : 0 < gamma) (m : ℕ) :
    (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ k) ^ 2)) *
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ m)) ≤
      ENNReal.ofReal (2 * ((m + 1).factorial : ℝ) * (8 / gamma) ^ (m + 1)) := by
  set c : ℝ := ((m + 1).factorial : ℝ) * (8 / gamma) ^ (m + 1) with hc
  have cNonneg : 0 ≤ c := by positivity
  have termwise (k : ℕ) : ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ k) ^ 2)) *
      ENNReal.ofReal (((2 : ℝ) ^ k) ^ m) ≤ ENNReal.ofReal (c * ((1 : ℝ) / 2) ^ k) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have bound := gaussian_mul_pow_le gammaPositive m (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ 2 ^ k)
    calc
      _ ≤ c * ((2 : ℝ) ^ k)⁻¹ := bound
      _ = c * ((1 : ℝ) / 2) ^ k := by rw [one_div, inv_pow]
  calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (c * ((1 : ℝ) / 2) ^ k) := ENNReal.tsum_le_tsum termwise
    _ = ENNReal.ofReal (∑' k : ℕ, c * ((1 : ℝ) / 2) ^ k) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c)]
    _ = ENNReal.ofReal (2 * c) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      congr 1
      norm_num [mul_comm]
    _ = _ := by rw [hc]; ring_nf

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
