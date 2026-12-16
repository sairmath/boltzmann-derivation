module

public import Boltzmann.Molecule.Definition93AffineAxisTimeIntegral

/-!
# Exact epsilon gain from native affine-axis time integration

Locked Proposition 9.3(1),
printed pages 78--79, the high relative-speed branch after (9.28).
The original lower speed epsilon^(1-upsilon) and the real dyadic cutoff
epsilon give epsilon/norm(v) <= epsilon^upsilon. This is applied to the
already proved native affine-axis integral, retaining its bounded near
part, finite logarithmic shell cost and original signed interval tail.
No finite coefficient assumptions, change of variables, supplied residence
law or deletion of zero-axis times is used. This is not a source cut law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AffineAxisTimePowerGain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Native integration produces the exact real epsilon power when the
original relative speed is at least epsilon^(1-upsilon). -/
theorem lintegral_min_scaled_inv_affine_norm_le_power_log
    {d : ℕ} (x : Position d) (v : Velocity d)
    (a b epsilon upsilon : ℝ) (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1)
    (speed_lower : epsilon ^ (1 - upsilon) ≤ ‖v‖) (V C : ℝ≥0∞) :
    (∫⁻ t in Set.Icc a b,
      min V ((C * ENNReal.ofReal epsilon) * (ENNReal.ofReal ‖x + t • v‖)⁻¹)) ≤
      ENNReal.ofReal (epsilon ^ upsilon) *
        (2 * V + 4 * ENNReal.ofReal (1 + |Real.log epsilon| / Real.log 2) * C +
          C * volume (Set.Icc a b)) := by
  have speed_positive : 0 < ‖v‖ :=
    (Real.rpow_pos_of_pos he (1 - upsilon)).trans_le speed_lower
  have width_positive : 0 < epsilon ^ upsilon := Real.rpow_pos_of_pos he upsilon
  have product : epsilon ^ upsilon * epsilon ^ (1 - upsilon) = epsilon := by
    rw [← Real.rpow_add he, show upsilon + (1 - upsilon) = 1 by ring, Real.rpow_one]
  have ratio_bound : epsilon / ‖v‖ ≤ epsilon ^ upsilon := by
    apply (div_le_iff₀ speed_positive).mpr
    calc
      epsilon = epsilon ^ upsilon * epsilon ^ (1 - upsilon) := product.symm
      _ ≤ epsilon ^ upsilon * ‖v‖ :=
        mul_le_mul_of_nonneg_left speed_lower width_positive.le
  have epsilon_le_width : epsilon ≤ epsilon ^ upsilon := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge he heOne hupsilon.2.le
  have near_bound : ENNReal.ofReal (2 * epsilon / ‖v‖) ≤
      2 * ENNReal.ofReal (epsilon ^ upsilon) := by
    calc
      _ ≤ ENNReal.ofReal (2 * epsilon ^ upsilon) :=
        ENNReal.ofReal_le_ofReal (by
          simpa only [mul_div_assoc] using
            mul_le_mul_of_nonneg_left ratio_bound (by norm_num : (0 : ℝ) ≤ 2))
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have shell_bound : ENNReal.ofReal epsilon * ENNReal.ofReal (4 / ‖v‖) ≤
      4 * ENNReal.ofReal (epsilon ^ upsilon) := by
    rw [← ENNReal.ofReal_mul he.le]
    calc
      _ ≤ ENNReal.ofReal (4 * epsilon ^ upsilon) :=
        ENNReal.ofReal_le_ofReal (by
          calc
            epsilon * (4 / ‖v‖) = 4 * (epsilon / ‖v‖) := by ring
            _ ≤ 4 * epsilon ^ upsilon :=
              mul_le_mul_of_nonneg_left ratio_bound (by norm_num))
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have tail_bound : ENNReal.ofReal epsilon ≤ ENNReal.ofReal (epsilon ^ upsilon) :=
    ENNReal.ofReal_le_ofReal epsilon_le_width
  have time_bound := AffineAxisTimeIntegral.lintegral_min_inv_affine_norm_le_log
    x v (norm_pos_iff.mp speed_positive) a b epsilon he heOne V
      (C * ENNReal.ofReal epsilon)
  apply time_bound.trans
  calc
    _ ≤ V * (2 * ENNReal.ofReal (epsilon ^ upsilon)) +
        ENNReal.ofReal (1 + |Real.log epsilon| / Real.log 2) *
          (C * (4 * ENNReal.ofReal (epsilon ^ upsilon))) +
        (C * ENNReal.ofReal (epsilon ^ upsilon)) * volume (Set.Icc a b) := by
      apply add_le_add
      · apply add_le_add (mul_le_mul_right near_bound V)
        rw [mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right shell_bound C) _
      · exact mul_le_mul_left (mul_le_mul_right tail_bound C) _
    _ = _ := by ring

end

end Boltzmann.Molecule.AffineAxisTimePowerGain
