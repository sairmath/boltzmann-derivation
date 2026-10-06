module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# The explicit Gaussian absorption in Proposition 9.8

Locked arXiv:2408.07818v3, printed94, (9.104) and (9.106).
The paper absorbs each fourth-third velocity power into a positive multiple
of the squared speed. The explicit remainder below is independent of the
speed and may depend on the fixed Gaussian coefficient. The finite-set
version records the exact number of charged edges. Its consumer must use
the actual incident end set; isolated empty ends cannot be silently charged
to the atom count. No tree decomposition or physical measure is assumed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.FourThirdGaussianAbsorption

open scoped BigOperators

private theorem coefficient_mul_fourThird_le_square_add_cube
    {coefficient speed : ℝ} (hc : 0 ≤ coefficient) (hs : 0 ≤ speed) :
    coefficient * speed ^ (4 / 3 : ℝ) ≤ speed ^ 2 + coefficient ^ 3 := by
  let y := speed ^ (2 / 3 : ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg hs _
  have square : y ^ 2 = speed ^ (4 / 3 : ℝ) := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
    norm_num
  have cube : y ^ 3 = speed ^ 2 := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
    norm_num
  rw [← square, ← cube]
  nlinarith [mul_nonneg (sq_nonneg (y - coefficient)) (add_nonneg hy hc),
    mul_nonneg (sq_nonneg coefficient) hy]

/-- The scalar absorption used at the original real Gaussian coefficient;
no velocity cutoff, integer rounding or asymptotic constant is needed. -/
theorem coefficient_mul_fourThird_le_gaussian
    {coefficient delta speed : ℝ} (hc : 0 ≤ coefficient)
    (hd : 0 < delta) (hs : 0 ≤ speed) :
    coefficient * speed ^ (4 / 3 : ℝ) ≤
      delta * speed ^ 2 + coefficient ^ 3 / delta ^ 2 := by
  have bound := mul_le_mul_of_nonneg_left
    (coefficient_mul_fourThird_le_square_add_cube
      (div_nonneg hc hd.le) hs) hd.le
  calc
    coefficient * speed ^ (4 / 3 : ℝ) =
        delta * ((coefficient / delta) * speed ^ (4 / 3 : ℝ)) := by
      field_simp
    _ ≤ delta * (speed ^ 2 + (coefficient / delta) ^ 3) := bound
    _ = delta * speed ^ 2 + coefficient ^ 3 / delta ^ 2 := by
      field_simp

/-- Finite Gaussian absorption with the literal carrier cardinality.
The exponential prefactor charges only elements of the supplied set. -/
theorem exp_fourThird_sum_le_gaussian
    {ι : Type*} (s : Finset ι) (speed : ι → ℝ)
    {coefficient delta : ℝ} (hc : 0 ≤ coefficient) (hd : 0 < delta)
    (hs : ∀ i ∈ s, 0 ≤ speed i) :
    Real.exp (coefficient * ∑ i ∈ s, speed i ^ (4 / 3 : ℝ)) ≤
      Real.exp ((coefficient ^ 3 / delta ^ 2) * s.card) *
        Real.exp (delta * ∑ i ∈ s, speed i ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    coefficient * ∑ i ∈ s, speed i ^ (4 / 3 : ℝ) =
        ∑ i ∈ s, coefficient * speed i ^ (4 / 3 : ℝ) := Finset.mul_sum ..
    _ ≤ ∑ i ∈ s, (delta * speed i ^ 2 + coefficient ^ 3 / delta ^ 2) :=
      Finset.sum_le_sum fun i hi => coefficient_mul_fourThird_le_gaussian hc hd (hs i hi)
    _ = (coefficient ^ 3 / delta ^ 2) * s.card +
        delta * ∑ i ∈ s, speed i ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
      simp only [nsmul_eq_mul]
      ring

end Boltzmann.Estimates.FourThirdGaussianAbsorption
