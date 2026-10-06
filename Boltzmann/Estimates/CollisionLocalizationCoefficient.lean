module

public import Boltzmann.Estimates.CollisionLocalizationIntegral
public import Boltzmann.Estimates.BolLocalizationDyadicSum

/-!
# The exact summed collision-localization coefficient and time kernel

Source: locked arXiv:2408.07818v3, complete Appendix A, printed pages
188--189, the lattice summation after (A.10). The actual dyadic neighboring
local-suprema sum is bounded by the literal Bol norm with its proved
multiplicity coefficient. The positive-gap square-root factor is identified
exactly with the inverse-half-power kernel used by the scalar comparison.

These are inequalities for the actual localization majorant, valid for
infinite Bol norms. No density evolution inequality, regularity, or
AE-to-pointwise inference is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The coefficient left after actual partner, sphere and lattice summation.
It depends only on the displayed numerical inputs and the dimension. -/
def appendixACollisionLocalizationCoefficient (beta A c T : ℝ) (d : ℕ) : ℝ≥0∞ :=
  2 * collisionLocalizationMass beta d * ENNReal.ofReal A *
    ENNReal.ofReal ((2 / Real.sqrt c) * Real.exp (c / (8 * T))) *
      dyadicBolLocalizationCoefficient (c / (8 * T)) d

/-- Positive Gaussian and time parameters make the exact summed coefficient
finite. No finite norm of the evolving density is used. -/
theorem appendixACollisionLocalizationCoefficient_ne_top
    {beta c T A : ℝ} (hbeta : 0 < beta) (hc : 0 < c) (hT : 0 < T) :
    appendixACollisionLocalizationCoefficient beta A c T d ≠ ⊤ := by
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by norm_num) (collisionLocalizationMass_ne_top hbeta))
        ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top)
    (dyadicBolLocalizationCoefficient_ne_top (div_pos hc (by positivity)) d)

/-- Exact normalization of the collision time-gap coefficient into the
inverse-half-power kernel, without altering the low-shell factor. -/
theorem collisionLocalization_timeFactor_eq_rpow
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (T : ℝ) :
    (2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T)) =
      ((2 / Real.sqrt c) * Real.exp (c / (8 * T))) *
        r ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_mul hc, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Sum the ACTUAL local collision majorants in lattice-center order.
The dyadic index, radius and ordinary local suprema remain unchanged. -/
theorem tsum_collisionLocalizationMajorant_le
    {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r)
    (betaBase betaEarlier A T : ℝ) (f : NonnegativePhaseDensity d) :
    (∑' k : Fin d → ℤ,
      2 * collisionLocalizationMass betaBase d * ENNReal.ofReal A *
        ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
            ∑' j : {j : Fin d → ℤ //
              ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
              bolLocalSup betaEarlier f j.1) ≤
      appendixACollisionLocalizationCoefficient betaBase A c T d *
        ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) * bolNorm betaEarlier f := by
  let W : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2))
  have hsum :
      (∑' k : Fin d → ℤ, ∑' n : ℕ, W n *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup betaEarlier f j.1) ≤
        dyadicBolLocalizationCoefficient (c / (8 * T)) d * bolNorm betaEarlier f := by
    rw [ENNReal.tsum_comm]
    simp_rw [← ENNReal.tsum_mul_left]
    exact tsum_dyadic_neighborhood_bolLocalSup_le (c / (8 * T)) betaEarlier f
  let C : ℝ≥0∞ := 2 * collisionLocalizationMass betaBase d * ENNReal.ofReal A *
    ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T)))
  calc
    _ = C * (∑' k : Fin d → ℤ, ∑' n : ℕ, W n *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup betaEarlier f j.1) := ENNReal.tsum_mul_left
    _ ≤ C * (dyadicBolLocalizationCoefficient (c / (8 * T)) d *
        bolNorm betaEarlier f) := mul_le_mul' le_rfl hsum
    _ = _ := by
      dsimp [C, appendixACollisionLocalizationCoefficient]
      rw [collisionLocalization_timeFactor_eq_rpow hc hr T,
        ENNReal.ofReal_mul (by positivity)]
      ring

end

end Boltzmann.Estimates
