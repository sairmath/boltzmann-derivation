module

public import Boltzmann.Estimates.Section14SpatialDyadicSum
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Proposition 14.3: polynomial dependence of the spatial tail coefficient

The original dyadic lattice coefficient is bounded explicitly by a
polynomial in the displacement slope and the inverse Gaussian loss.
This supplies the numerical step needed to absorb those quantities into
the paper's logarithmic parameters; no summability premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open scoped ENNReal

noncomputable section

private theorem gaussian_power_decay {theta x : ℝ} (positive : 0 < theta)
    (large : 1 ≤ x) (d : ℕ) :
    Real.exp (-theta * x ^ 2) * x ^ d ≤
      ((Nat.factorial (d + 1) : ℝ) / theta ^ (d + 1)) / x := by
  have positiveX : 0 < x := lt_of_lt_of_le zero_lt_one large
  have factorialPositive : (0 : ℝ) < Nat.factorial (d + 1) := by positivity
  have growth := (div_le_iff₀ factorialPositive).mp
    (Real.pow_div_factorial_le_exp (theta * x ^ 2) (show 0 ≤ theta * x ^ 2 by positivity) (d + 1))
  have cancellation : Real.exp (theta * x ^ 2) * Real.exp (-theta * x ^ 2) = 1 := by
    rw [← Real.exp_add]
    rw [show theta * x ^ 2 + -theta * x ^ 2 = 0 by ring, Real.exp_zero]
  have scaled : theta ^ (d + 1) * (x ^ 2) ^ (d + 1) * Real.exp (-theta * x ^ 2) ≤ Nat.factorial (d + 1) := by
    have multiplied := mul_le_mul_of_nonneg_right growth (Real.exp_pos (-theta * x ^ 2)).le
    calc
      _ = (theta * x ^ 2) ^ (d + 1) * Real.exp (-theta * x ^ 2) := by rw [mul_pow]
      _ ≤ (Real.exp (theta * x ^ 2) * (Nat.factorial (d + 1) : ℝ)) * Real.exp (-theta * x ^ 2) := multiplied
      _ = _ := by rw [mul_right_comm, cancellation, one_mul]
  have powers : x ^ (d + 1) ≤ (x ^ 2) ^ (d + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ large (by omega)
  apply (le_div_iff₀ positiveX).mpr
  apply (le_div_iff₀ (pow_pos positive _)).mpr
  calc
    _ = theta ^ (d + 1) * (Real.exp (-theta * x ^ 2) * x ^ (d + 1)) := by rw [pow_succ]; ring
    _ ≤ theta ^ (d + 1) * (Real.exp (-theta * x ^ 2) * (x ^ 2) ^ (d + 1)) := by gcongr
    _ = theta ^ (d + 1) * (x ^ 2) ^ (d + 1) * Real.exp (-theta * x ^ 2) := by ring
    _ ≤ _ := scaled

/-- The exact spatial Gaussian coefficient grows only polynomially in
the original displacement slope and inverse Maxwellian loss. -/
theorem section14SpatialDyadicCoefficient_le_polynomial {theta slope : ℝ}
    (positive : 0 < theta) (nonnegative : 0 ≤ slope) (d : ℕ) :
    section14SpatialDyadicCoefficient theta slope d ≤
      ENNReal.ofReal (2 * (2 * slope + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1) ^ d *
        (Nat.factorial (d + 1) : ℝ) / theta ^ (d + 1)) := by
  let A := 2 * slope + 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1
  let K := A ^ d * (Nat.factorial (d + 1) : ℝ) / theta ^ (d + 1)
  have nonnegativeK : 0 ≤ K := by dsimp only [K, A]; positivity
  have term (index : ℕ) :
      ENNReal.ofReal (Real.exp (-theta * ((2 : ℝ) ^ index) ^ 2)) *
        (((2 * (Int.ceil (slope * (2 : ℝ) ^ index + Real.sqrt (d : ℝ) + ((d : ℝ) + 1))).toNat + 1) ^ d : ℕ) : ℝ≥0∞) ≤
      ENNReal.ofReal K * (2 : ℝ≥0∞)⁻¹ ^ index := by
    let x := (2 : ℝ) ^ index
    have large : 1 ≤ x := one_le_pow₀ (by norm_num)
    let r := slope * x + Real.sqrt (d : ℝ) + ((d : ℝ) + 1)
    have naturalCeil : (((Int.ceil r).toNat : ℕ) : ℝ) = (Int.ceil r : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg (show 0 ≤ r by dsimp only [r]; positivity))
    have count : (((2 * (Int.ceil r).toNat + 1) ^ d : ℕ) : ℝ) ≤ A ^ d * x ^ d := by
      push_cast
      rw [naturalCeil, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have ceiling := (Int.ceil_lt_add_one r).le
      dsimp only [r, A] at *
      nlinarith [mul_nonneg (show 0 ≤ 2 * (Real.sqrt (d : ℝ) + (d : ℝ) + 2) + 1 by positivity)
        (sub_nonneg.mpr large)]
    have realBound : Real.exp (-theta * x ^ 2) * (((2 * (Int.ceil r).toNat + 1) ^ d : ℕ) : ℝ) ≤ K / x := by
      calc
        _ ≤ Real.exp (-theta * x ^ 2) * (A ^ d * x ^ d) := mul_le_mul_of_nonneg_left count (Real.exp_pos _).le
        _ = A ^ d * (Real.exp (-theta * x ^ 2) * x ^ d) := by ring
        _ ≤ A ^ d * (((Nat.factorial (d + 1) : ℝ) / theta ^ (d + 1)) / x) :=
          mul_le_mul_of_nonneg_left (gaussian_power_decay positive large d) (by dsimp only [A]; positivity)
        _ = K / x := by dsimp only [K]; ring
    have castBound := ENNReal.ofReal_le_ofReal realBound
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_natCast,
      div_eq_mul_inv, ENNReal.ofReal_mul nonnegativeK] at castBound
    simpa only [x, ENNReal.ofReal_inv_of_pos (by positivity : 0 < (2 : ℝ) ^ index),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, ENNReal.inv_pow] using castBound
  calc
    _ ≤ ∑' index : ℕ, ENNReal.ofReal K * (2 : ℝ≥0∞)⁻¹ ^ index := ENNReal.tsum_le_tsum term
    _ = ENNReal.ofReal K * 2 := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; norm_num
    _ = _ := by rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul nonnegativeK]; congr 1; dsimp only [K, A]; ring

end

end Boltzmann.Estimates
