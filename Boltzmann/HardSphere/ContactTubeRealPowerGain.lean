module

public import Boltzmann.HardSphere.AffineTubeLogCoefficient

/-!
# The exact real-power gain in the large-axis contact-tube branch

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the large affine-axis branch of (9.28),
complete printed pages 78--79.

The literal lower bound a >= epsilon^(1-upsilon) makes a strictly
positive and gives the tube radius bound by the exact real-power product
epsilon^upsilon * epsilon^(1-upsilon) = epsilon. The chosen polar width
rho=epsilon^upsilon remains in (0,1], and its inverse logarithm is exactly
upsilon*abs(log epsilon). No real exponent is rounded.

Using the actual native velocity-ball box bound, the polar coefficient
then gains one factor epsilon^upsilon with an explicit coefficient eight.
The tube radius itself need not be positive or at most one. The outer
ENNReal factor is arbitrary, including zero and infinity. No source-law,
integrability or global Proposition 9.3 claim is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ContactTubeRealPowerGain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- A literal large-axis lower bound gives a positive axis, a valid polar
width, its exact logarithm, and the unchanged real-power tube-radius gain. -/
theorem large_axis_radius_and_log_bounds
    {d : ℕ} (epsilon upsilon a R : ℝ) (v₇ : Velocity d)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1) (hR : 0 ≤ R)
    (axis_lower : epsilon ^ (1 - upsilon) ≤ a) :
    0 < a ∧ 0 < epsilon ^ upsilon ∧ epsilon ^ upsilon ≤ 1 ∧
      Real.log ((epsilon ^ upsilon)⁻¹) = upsilon * |Real.log epsilon| ∧
      2 * epsilon * (R + ‖v₇‖) / a ≤
        2 * epsilon ^ upsilon * (R + ‖v₇‖) := by
  have axis_positive : 0 < a :=
    (Real.rpow_pos_of_pos he (1 - upsilon)).trans_le axis_lower
  have width_positive : 0 < epsilon ^ upsilon := Real.rpow_pos_of_pos he upsilon
  have width_le_one : epsilon ^ upsilon ≤ 1 :=
    Real.rpow_le_one he.le heOne hupsilon.1.le
  have product : epsilon ^ upsilon * epsilon ^ (1 - upsilon) = epsilon := by
    rw [← Real.rpow_add he, show upsilon + (1 - upsilon) = 1 by ring, Real.rpow_one]
  refine ⟨axis_positive, width_positive, width_le_one, ?_, ?_⟩
  · rw [Real.log_inv, Real.log_rpow he,
      abs_of_nonpos (Real.log_nonpos he.le heOne)]
    ring
  · apply (div_le_iff₀ axis_positive).mpr
    calc
      2 * epsilon * (R + ‖v₇‖) =
          2 * (epsilon ^ upsilon * epsilon ^ (1 - upsilon)) * (R + ‖v₇‖) :=
        congrArg (fun value : ℝ => 2 * value * (R + ‖v₇‖)) product.symm
      _ = (2 * epsilon ^ upsilon * (R + ‖v₇‖)) *
          epsilon ^ (1 - upsilon) := by ring
      _ ≤ (2 * epsilon ^ upsilon * (R + ‖v₇‖)) * a :=
        mul_le_mul_of_nonneg_left axis_lower (by positivity)

/-- The actual velocity-ball polar coefficient has the exact large-axis
epsilon-power gain, without assuming the tube radius is at most one. -/
theorem contact_tube_log_coefficient_le
    {d : ℕ} (D : ℝ≥0∞) (epsilon upsilon a R : ℝ) (v₇ : Velocity d)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1) (hR : 0 ≤ R)
    (axis_lower : epsilon ^ (1 - upsilon) ≤ a) :
    let rho : ℝ := epsilon ^ upsilon
    let delta : ℝ := 2 * epsilon * (R + ‖v₇‖) / a
    D * (volume (Metric.closedBall (0 : Velocity d) R) * ENNReal.ofReal rho +
      (2 : ℝ≥0∞) * ENNReal.ofReal (1 + Real.log (rho⁻¹) / Real.log 2) *
        (ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1))) ≤
      D * ENNReal.ofReal (epsilon ^ upsilon *
        ((2 * R) ^ d + 8 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
          (R + ‖v₇‖) * (2 * R) ^ (d - 1))) := by
  let rho : ℝ := epsilon ^ upsilon
  let delta : ℝ := 2 * epsilon * (R + ‖v₇‖) / a
  let S : ℝ := R + ‖v₇‖
  let L : ℝ := 1 + upsilon * |Real.log epsilon| / Real.log 2
  obtain ⟨_, width_positive, _, logarithm, radius_bound⟩ :=
    large_axis_radius_and_log_bounds epsilon upsilon a R v₇
      he heOne hupsilon hR axis_lower
  have S_nonnegative : 0 ≤ S := add_nonneg hR (norm_nonneg v₇)
  have L_nonnegative : 0 ≤ L :=
    add_nonneg zero_le_one (div_nonneg
      (mul_nonneg hupsilon.1.le (abs_nonneg _))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
  have radius_nonnegative : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR
  have twice_radius_bound : ENNReal.ofReal (2 * delta) ≤
      ENNReal.ofReal (4 * rho * S) := by
    apply ENNReal.ofReal_le_ofReal
    change 2 * (2 * epsilon * (R + ‖v₇‖) / a) ≤
      4 * epsilon ^ upsilon * (R + ‖v₇‖)
    linarith [radius_bound]
  have four_scale : ENNReal.ofReal (4 * rho * S) =
      (4 : ℝ≥0∞) * ENNReal.ofReal rho * ENNReal.ofReal S := by
    rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        width_positive.le),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num [rho]
  have scalar_identity :
      ENNReal.ofReal (2 * R) ^ d * ENNReal.ofReal rho +
        (2 : ℝ≥0∞) * ENNReal.ofReal L *
          (ENNReal.ofReal (4 * rho * S) * ENNReal.ofReal (2 * R) ^ (d - 1)) =
        ENNReal.ofReal (rho *
          ((2 * R) ^ d + 8 * L * S * (2 * R) ^ (d - 1))) := by
    rw [four_scale, ENNReal.ofReal_mul width_positive.le,
      ENNReal.ofReal_add (pow_nonneg radius_nonnegative d)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
          L_nonnegative) S_nonnegative) (pow_nonneg radius_nonnegative (d - 1))),
      ENNReal.ofReal_mul (mul_nonneg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) L_nonnegative) S_nonnegative),
      ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) L_nonnegative),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
      ENNReal.ofReal_pow radius_nonnegative d,
      ENNReal.ofReal_pow radius_nonnegative (d - 1)]
    norm_num only [ENNReal.ofReal_ofNat]
    ring
  change D * (volume (Metric.closedBall (0 : Velocity d) R) * ENNReal.ofReal rho +
      (2 : ℝ≥0∞) * ENNReal.ofReal (1 + Real.log ((epsilon ^ upsilon)⁻¹) / Real.log 2) *
        (ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1))) ≤ _
  rw [logarithm]
  calc
    _ ≤ D * (ENNReal.ofReal (2 * R) ^ d * ENNReal.ofReal rho +
        (2 : ℝ≥0∞) * ENNReal.ofReal L *
          (ENNReal.ofReal (4 * rho * S) * ENNReal.ofReal (2 * R) ^ (d - 1))) :=
      mul_le_mul_right
        (add_le_add
          (mul_le_mul_left (AffineTubeLogCoefficient.volume_velocity_closedBall_le_box
            d R hR) (ENNReal.ofReal rho))
          (mul_le_mul_right
            (mul_le_mul_left twice_radius_bound (ENNReal.ofReal (2 * R) ^ (d - 1)))
            ((2 : ℝ≥0∞) * ENNReal.ofReal L))) D
    _ = _ := congrArg (fun value : ℝ≥0∞ => D * value) scalar_identity

end

end Boltzmann.HardSphere.ContactTubeRealPowerGain
