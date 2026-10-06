module

public import Boltzmann.HardSphere.ContactTubeRealPowerGain

/-!
# The literal half-threshold large-axis contact-tube coefficient

Locked arXiv:2408.07818v3,
Proposition 9.3(1), complete printed pages 78--79, the large-axis branch
of (9.28) complementary to the quantitative small-axis argument.

The threshold is the ORIGINAL real power epsilon^(1-upsilon)/2. Reusing
the existing scalar theorem at the doubled positive axis and proving the
exact reciprocal identity retains the factor two in the tube radius:
delta <= 4*epsilon^upsilon*(R+norm(v7)). No time or spatial measure is
rescaled. The polar width remains epsilon^upsilon, with its unchanged
exact inverse logarithm.

The actual native velocity-ball polar coefficient consequently has the
explicit coefficient SIXTEEN in its tube term. Its ball term is unchanged.
All real powers, the radius R=0 cases and arbitrary ENNReal outer factors
are retained; neither positivity nor smallness of the tube radius is
assumed. This is a proved numeric coefficient estimate, not an assumed
source bound, actual contact-volume theorem or mixed-fixed cut identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ContactTubeHalfThresholdGain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The exact half-threshold entails positive axis, unchanged polar-width
and logarithm bounds, and the necessary doubled reciprocal tube radius. -/
theorem half_axis_radius_and_log_bounds
    {d : ℕ} (epsilon upsilon a R : ℝ) (v₇ : Velocity d)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1) (hR : 0 ≤ R)
    (axis_lower : epsilon ^ (1 - upsilon) / 2 ≤ a) :
    0 < a ∧ 0 < epsilon ^ upsilon ∧ epsilon ^ upsilon ≤ 1 ∧
      Real.log ((epsilon ^ upsilon)⁻¹) = upsilon * |Real.log epsilon| ∧
      2 * epsilon * (R + ‖v₇‖) / a ≤
        4 * epsilon ^ upsilon * (R + ‖v₇‖) := by
  have doubled_lower : epsilon ^ (1 - upsilon) ≤ 2 * a := by linarith
  obtain ⟨doubled_positive, width_positive, width_le_one, logarithm, radius_bound⟩ :=
    ContactTubeRealPowerGain.large_axis_radius_and_log_bounds
      epsilon upsilon (2 * a) R v₇ he heOne hupsilon hR doubled_lower
  have axis_positive : 0 < a := by linarith
  refine ⟨axis_positive, width_positive, width_le_one, logarithm, ?_⟩
  calc
    _ = (2 * (2 * epsilon * (R + ‖v₇‖))) / (2 * a) :=
      (mul_div_mul_left (2 * epsilon * (R + ‖v₇‖)) a
        (by norm_num : (2 : ℝ) ≠ 0)).symm
    _ = 2 * (2 * epsilon * (R + ‖v₇‖) / (2 * a)) := mul_div_assoc _ _ _
    _ ≤ 2 * (2 * epsilon ^ upsilon * (R + ‖v₇‖)) :=
      mul_le_mul_of_nonneg_left radius_bound (by norm_num)
    _ = _ := by ring

/-- The native ball and inverse-angle coefficient retains the exact
half-threshold factor, without a measure comparison or desired-gain premise. -/
theorem contact_tube_half_axis_log_coefficient_le
    {d : ℕ} (D : ℝ≥0∞) (epsilon upsilon a R : ℝ) (v₇ : Velocity d)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1) (hR : 0 ≤ R)
    (axis_lower : epsilon ^ (1 - upsilon) / 2 ≤ a) :
    let rho : ℝ := epsilon ^ upsilon
    let delta : ℝ := 2 * epsilon * (R + ‖v₇‖) / a
    D * (volume (Metric.closedBall (0 : Velocity d) R) * ENNReal.ofReal rho +
      (2 : ℝ≥0∞) * ENNReal.ofReal (1 + Real.log (rho⁻¹) / Real.log 2) *
        (ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1))) ≤
      D * ENNReal.ofReal (epsilon ^ upsilon *
        ((2 * R) ^ d + 16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
          (R + ‖v₇‖) * (2 * R) ^ (d - 1))) := by
  let rho : ℝ := epsilon ^ upsilon
  let delta : ℝ := 2 * epsilon * (R + ‖v₇‖) / a
  let S : ℝ := R + ‖v₇‖
  let L : ℝ := 1 + upsilon * |Real.log epsilon| / Real.log 2
  obtain ⟨_, width_positive, _, logarithm, radius_bound⟩ :=
    half_axis_radius_and_log_bounds epsilon upsilon a R v₇
      he heOne hupsilon hR axis_lower
  have S_nonnegative : 0 ≤ S := add_nonneg hR (norm_nonneg v₇)
  have L_nonnegative : 0 ≤ L :=
    add_nonneg zero_le_one (div_nonneg
      (mul_nonneg hupsilon.1.le (abs_nonneg _))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
  have radius_nonnegative : 0 ≤ 2 * R := mul_nonneg (by norm_num) hR
  have twice_radius_bound : ENNReal.ofReal (2 * delta) ≤
      ENNReal.ofReal (8 * rho * S) := by
    apply ENNReal.ofReal_le_ofReal
    change 2 * (2 * epsilon * (R + ‖v₇‖) / a) ≤
      8 * epsilon ^ upsilon * (R + ‖v₇‖)
    linarith [radius_bound]
  have eight_scale : ENNReal.ofReal (8 * rho * S) =
      (8 : ℝ≥0∞) * ENNReal.ofReal rho * ENNReal.ofReal S := by
    rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8)
        width_positive.le),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num [rho]
  have scalar_identity :
      ENNReal.ofReal (2 * R) ^ d * ENNReal.ofReal rho +
        (2 : ℝ≥0∞) * ENNReal.ofReal L *
          (ENNReal.ofReal (8 * rho * S) * ENNReal.ofReal (2 * R) ^ (d - 1)) =
        ENNReal.ofReal (rho *
          ((2 * R) ^ d + 16 * L * S * (2 * R) ^ (d - 1))) := by
    rw [eight_scale, ENNReal.ofReal_mul width_positive.le,
      ENNReal.ofReal_add (pow_nonneg radius_nonnegative d)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16)
          L_nonnegative) S_nonnegative) (pow_nonneg radius_nonnegative (d - 1))),
      ENNReal.ofReal_mul (mul_nonneg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) L_nonnegative) S_nonnegative),
      ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) L_nonnegative),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16),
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
          (ENNReal.ofReal (8 * rho * S) * ENNReal.ofReal (2 * R) ^ (d - 1))) :=
      mul_le_mul_right
        (add_le_add
          (mul_le_mul_left (AffineTubeLogCoefficient.volume_velocity_closedBall_le_box
            d R hR) (ENNReal.ofReal rho))
          (mul_le_mul_right
            (mul_le_mul_left twice_radius_bound (ENNReal.ofReal (2 * R) ^ (d - 1)))
            ((2 : ℝ≥0∞) * ENNReal.ofReal L))) D
    _ = _ := congrArg (fun value : ℝ≥0∞ => D * value) scalar_identity

end

end Boltzmann.HardSphere.ContactTubeHalfThresholdGain
