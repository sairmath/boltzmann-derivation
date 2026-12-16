module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Gaussian summability over the literal dyadic index

Source context: complete locked arXiv:2408.07818v3 Appendix A, printed
pages 188--189, specifically the summation in the displacement scale after
(A.10). The exact index is `2^n`, not an asserted equality between a dyadic
sum and an all-natural sum. Injectivity selects a summable subsequence of
an ordinary polynomial-times-exponential series, which bounds the actual
dyadic Gaussian terms.

Nonnegative affine polynomial factors include both `(2^n+1)^d` and the
nearby-lattice count `(2*(2^n+2)+1)^d`. This scalar result constructs no
spatial covering, dyadic decomposition, norm inequality, or density
propagation estimate. In particular it does not alter the literal
Euclidean unit-ball Bol norm.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open scoped ENNReal

noncomputable section

/-- The actual dyadic Gaussian dominates every fixed nonnegative affine
polynomial growth factor, with no summability input. -/
theorem summable_dyadicGaussian_mul_affine_pow
    {theta a b : ℝ} (htheta : 0 < theta) (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    Summable (fun n : ℕ ↦
      Real.exp (-theta * ((2 : ℝ) ^ n) ^ 2) * (a * (2 : ℝ) ^ n + b) ^ d) := by
  have hbase := Real.summable_pow_mul_exp_neg_nat_mul d htheta
  have hsub := hbase.comp_injective (Nat.pow_right_injective (a := 2) (by norm_num))
  have hdyadic : Summable (fun n : ℕ ↦
      ((2 : ℝ) ^ n) ^ d * Real.exp (-theta * (2 : ℝ) ^ n)) := by
    simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_ofNat] using hsub
  have hmajorant := Summable.mul_left ((a + b) ^ d) hdyadic
  apply hmajorant.of_nonneg_of_le (fun _ ↦ by positivity)
  intro n
  have hx : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hxsquare : (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n) ^ 2 := by
    nlinarith [sq_nonneg ((2 : ℝ) ^ n - 1)]
  have hgaussian : Real.exp (-theta * ((2 : ℝ) ^ n) ^ 2) ≤
      Real.exp (-theta * (2 : ℝ) ^ n) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hxsquare htheta.le]
  have haffine : a * (2 : ℝ) ^ n + b ≤ (a + b) * (2 : ℝ) ^ n := by
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hx)]
  have hpolynomial : (a * (2 : ℝ) ^ n + b) ^ d ≤
      (a + b) ^ d * ((2 : ℝ) ^ n) ^ d := by
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) haffine d
  calc
    _ ≤ Real.exp (-theta * (2 : ℝ) ^ n) * ((a + b) ^ d * ((2 : ℝ) ^ n) ^ d) :=
      mul_le_mul hgaussian hpolynomial (by positivity) (Real.exp_nonneg _)
    _ = _ := by ring

/-- The extended dyadic Gaussian-polynomial sum is genuinely finite. -/
theorem tsum_dyadicGaussian_mul_affine_pow_ne_top
    {theta a b : ℝ} (htheta : 0 < theta) (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-theta * ((2 : ℝ) ^ n) ^ 2)) *
      ENNReal.ofReal ((a * (2 : ℝ) ^ n + b) ^ d)) ≠ ⊤ := by
  have h := (summable_dyadicGaussian_mul_affine_pow htheta ha hb d).tsum_ofReal_ne_top
  simpa only [ENNReal.ofReal_mul (Real.exp_nonneg _)] using h

/-- The exact natural-count polynomial for radius `2^n+2` has finite
Gaussian-weighted sum. This does not itself prove a lattice count or cover. -/
theorem tsum_dyadicGaussian_mul_nearbyCount_ne_top
    {theta : ℝ} (htheta : 0 < theta) (d : ℕ) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-theta * ((2 : ℝ) ^ n) ^ 2)) *
      (((2 * (2 ^ n + 2) + 1 : ℕ) : ℝ≥0∞) ^ d)) ≠ ⊤ := by
  have h := tsum_dyadicGaussian_mul_affine_pow_ne_top
    (a := (2 : ℝ)) (b := (5 : ℝ)) htheta (by norm_num) (by norm_num) d
  have hcount (n : ℕ) : ENNReal.ofReal ((2 * (2 : ℝ) ^ n + 5) ^ d) =
      (((2 * (2 ^ n + 2) + 1 : ℕ) : ℝ≥0∞) ^ d) := by
    have hreal : 2 * (2 : ℝ) ^ n + 5 = ((2 * (2 ^ n + 2) + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hreal, ← Nat.cast_pow, ENNReal.ofReal_natCast, Nat.cast_pow]
  simpa only [hcount] using h

end

end Boltzmann.Kinetic
