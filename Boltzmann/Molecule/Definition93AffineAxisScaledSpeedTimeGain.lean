module

public import Boltzmann.Molecule.Definition93AffineAxisTimeIntegral

/-!
# Native time gain with the original relative-speed comparison constant

Locked arXiv:2408.07818v3,
Proposition 9.3(1), complete printed pages 78--79, the high-relative-speed
branch following (9.28). The paper compares relative speed up to constants;
the original layer-time coefficient must not silently be replaced by one.

Retain a positive real kappa in epsilon^(1-upsilon) <= kappa*norm(v).
The exact real-power product gives epsilon/norm(v) <= kappa*epsilon^upsilon.
Only the native near and shell contributions receive this coefficient;
the original far-time tail stays unchanged. No measure, time interval,
real exponent, zero-axis treatment or arbitrary ENNReal V/C is changed.
This is a native time estimate, not a physical source or cutting identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AffineAxisScaledSpeedTimeGain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Preserve the positive comparison constant in the original speed
condition and in the native time gain, without rescaling the time measure. -/
theorem lintegral_min_scaled_inv_affine_norm_le_power_log
    {d : ℕ} (x : Position d) (v : Velocity d)
    (a b epsilon upsilon kappa : ℝ) (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1) (hkappa : 0 < kappa)
    (speed_lower : epsilon ^ (1 - upsilon) ≤ kappa * ‖v‖) (V C : ℝ≥0∞) :
    (∫⁻ t in Set.Icc a b,
      min V ((C * ENNReal.ofReal epsilon) * (ENNReal.ofReal ‖x + t • v‖)⁻¹)) ≤
      ENNReal.ofReal (epsilon ^ upsilon) *
        (2 * ENNReal.ofReal kappa * V +
          4 * ENNReal.ofReal (1 + |Real.log epsilon| / Real.log 2) *
            ENNReal.ofReal kappa * C + C * volume (Set.Icc a b)) := by
  have velocity_nonzero : v ≠ 0 := by
    intro zero
    have norm_zero : ‖v‖ = 0 := norm_eq_zero.mpr zero
    rw [norm_zero, mul_zero] at speed_lower
    exact (not_le_of_gt (Real.rpow_pos_of_pos he (1 - upsilon))) speed_lower
  have speed_positive : 0 < ‖v‖ := norm_pos_iff.mpr velocity_nonzero
  have width_positive : 0 < epsilon ^ upsilon := Real.rpow_pos_of_pos he upsilon
  have product : epsilon ^ upsilon * epsilon ^ (1 - upsilon) = epsilon := by
    rw [← Real.rpow_add he, show upsilon + (1 - upsilon) = 1 by ring, Real.rpow_one]
  have ratio_bound : epsilon / ‖v‖ ≤ kappa * epsilon ^ upsilon := by
    apply (div_le_iff₀ speed_positive).mpr
    calc
      epsilon = epsilon ^ upsilon * epsilon ^ (1 - upsilon) := product.symm
      _ ≤ epsilon ^ upsilon * (kappa * ‖v‖) :=
        mul_le_mul_of_nonneg_left speed_lower width_positive.le
      _ = _ := by ring
  have epsilon_le_width : epsilon ≤ epsilon ^ upsilon := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge he heOne hupsilon.2.le
  have near_bound : ENNReal.ofReal (2 * epsilon / ‖v‖) ≤
      2 * (ENNReal.ofReal kappa * ENNReal.ofReal (epsilon ^ upsilon)) := by
    calc
      _ ≤ ENNReal.ofReal (2 * (kappa * epsilon ^ upsilon)) :=
        ENNReal.ofReal_le_ofReal (by
          simpa only [mul_div_assoc] using
            mul_le_mul_of_nonneg_left ratio_bound (by norm_num : (0 : ℝ) ≤ 2))
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul hkappa.le]
        norm_num
  have shell_bound : ENNReal.ofReal epsilon * ENNReal.ofReal (4 / ‖v‖) ≤
      4 * (ENNReal.ofReal kappa * ENNReal.ofReal (epsilon ^ upsilon)) := by
    rw [← ENNReal.ofReal_mul he.le]
    calc
      _ ≤ ENNReal.ofReal (4 * (kappa * epsilon ^ upsilon)) :=
        ENNReal.ofReal_le_ofReal (by
          calc
            epsilon * (4 / ‖v‖) = 4 * (epsilon / ‖v‖) := by ring
            _ ≤ 4 * (kappa * epsilon ^ upsilon) :=
              mul_le_mul_of_nonneg_left ratio_bound (by norm_num))
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_mul hkappa.le]
        norm_num
  have tail_bound : ENNReal.ofReal epsilon ≤ ENNReal.ofReal (epsilon ^ upsilon) :=
    ENNReal.ofReal_le_ofReal epsilon_le_width
  have time_bound := AffineAxisTimeIntegral.lintegral_min_inv_affine_norm_le_log
    x v velocity_nonzero a b epsilon he heOne V (C * ENNReal.ofReal epsilon)
  apply time_bound.trans
  calc
    _ ≤ V * (2 * (ENNReal.ofReal kappa * ENNReal.ofReal (epsilon ^ upsilon))) +
        ENNReal.ofReal (1 + |Real.log epsilon| / Real.log 2) *
          (C * (4 * (ENNReal.ofReal kappa * ENNReal.ofReal (epsilon ^ upsilon)))) +
        (C * ENNReal.ofReal (epsilon ^ upsilon)) * volume (Set.Icc a b) := by
      apply add_le_add
      · apply add_le_add (mul_le_mul_right near_bound V)
        rw [mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right shell_bound C) _
      · exact mul_le_mul_left (mul_le_mul_right tail_bound C) _
    _ = _ := by ring

end

end Boltzmann.Molecule.AffineAxisScaledSpeedTimeGain
