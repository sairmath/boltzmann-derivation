module

public import Boltzmann.Estimates.DyadicGaussianSummability
public import Boltzmann.Estimates.BolLocalizationMultiplicity

/-!
# Actual Gaussian-weighted nearby-local-supremum summation

Source context: complete locked arXiv:2408.07818v3 Appendix A, printed
pages 188--189, and the summation in lattice centers and dyadic displacement
scales after (A.10). The nearby index remains the exact Euclidean lattice
neighborhood of radius `2^n+2(d+1)`; the summand remains the literal pointwise
`bolLocalSup` of the original Euclidean radius-sqrt(d) Bol norm.

The proved neighborhood multiplicity/count and genuine dyadic Gaussian
summability give an explicit finite coefficient for positive theta. The
extended inequality requires no finite-norm, summability, covering, or
regularity premise, and is valid even when the Bol norm is infinite.
This composition does not prove the density's pointwise majorant, construct
dyadic shells, or assert (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The exact Gaussian-weighted natural-count coefficient for the nearby
radius `2^n+2(d+1)`, with its literal dyadic index. -/
def dyadicBolLocalizationCoefficient (theta : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (Real.exp (-theta * ((2 : ℝ) ^ n) ^ 2)) *
    (((2 * (2 ^ n + 2 * (d + 1)) + 1 : ℕ) : ℝ≥0∞) ^ d)

/-- Positive Gaussian decay makes the explicit coefficient genuinely finite. -/
theorem dyadicBolLocalizationCoefficient_ne_top {theta : ℝ}
    (htheta : 0 < theta) (d : ℕ) :
    dyadicBolLocalizationCoefficient theta d ≠ ⊤ := by
  have h := tsum_dyadicGaussian_mul_affine_pow_ne_top
    (a := (2 : ℝ)) (b := 4 * ((d : ℝ) + 1) + 1) htheta (by norm_num) (by positivity) d
  have count (n : ℕ) :
      ENNReal.ofReal ((2 * (2 : ℝ) ^ n + (4 * ((d : ℝ) + 1) + 1)) ^ d) =
        (((2 * (2 ^ n + 2 * (d + 1)) + 1 : ℕ) : ℝ≥0∞) ^ d) := by
    have cast : 2 * (2 : ℝ) ^ n + (4 * ((d : ℝ) + 1) + 1) =
        ((2 * (2 ^ n + 2 * (d + 1)) + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [cast, ← Nat.cast_pow, ENNReal.ofReal_natCast, Nat.cast_pow]
  simpa only [dyadicBolLocalizationCoefficient, count] using h

private theorem ceil_dyadic_radius_toNat (d n : ℕ) :
    (Int.ceil ((2 : ℝ) ^ n + 2 * ((d : ℝ) + 1))).toNat = 2 ^ n + 2 * (d + 1) := by
  have hreal : (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1) = ((2 ^ n + 2 * (d + 1) : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hreal, Int.ceil_natCast, Int.toNat_natCast]

/-- The actual Gaussian-weighted triple sum is bounded by the explicit
coefficient times the literal Bol norm. No finiteness or cover is assumed;
positive theta is needed only by the preceding coefficient-finiteness result. -/
theorem tsum_dyadic_neighborhood_bolLocalSup_le (theta beta : ℝ)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) :
    (∑' n : ℕ, ∑' k : Fin d → ℤ,
      ∑' j : {j : Fin d → ℤ //
        ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
        ENNReal.ofReal (Real.exp (-theta * ((2 : ℝ) ^ n) ^ 2)) *
          bolLocalSup beta f j.1) ≤
      dyadicBolLocalizationCoefficient theta d * bolNorm beta f := by
  let W : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-theta * ((2 : ℝ) ^ n) ^ 2))
  have hnearby (n : ℕ) :
      (∑' k : Fin d → ℤ,
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup beta f j.1) ≤
        (((2 * (2 ^ n + 2 * (d + 1)) + 1 : ℕ) : ℝ≥0∞) ^ d) * bolNorm beta f := by
    have h := tsum_neighborhood_bolLocalSup_le_polynomial_mul_bolNorm
      beta (show 0 ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1) by positivity) f
    simpa only [ceil_dyadic_radius_toNat, Nat.cast_pow] using h
  calc
    _ = ∑' n : ℕ, W n *
        (∑' k : Fin d → ℤ,
          ∑' j : {j : Fin d → ℤ //
            ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
            bolLocalSup beta f j.1) := by
      apply tsum_congr
      intro n
      simp_rw [ENNReal.tsum_mul_left]
      rfl
    _ ≤ ∑' n : ℕ, W n *
        ((((2 * (2 ^ n + 2 * (d + 1)) + 1 : ℕ) : ℝ≥0∞) ^ d) * bolNorm beta f) := by
      apply ENNReal.tsum_le_tsum
      intro n
      exact mul_le_mul' le_rfl (hnearby n)
    _ = dyadicBolLocalizationCoefficient theta d * bolNorm beta f := by
      simp_rw [← mul_assoc]
      exact ENNReal.tsum_mul_right

end

end Boltzmann.Estimates
