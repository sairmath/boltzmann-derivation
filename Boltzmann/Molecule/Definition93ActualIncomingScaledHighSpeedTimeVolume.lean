module

public import Boltzmann.Molecule.Definition93ActualIncomingLinearContactTube
public import Boltzmann.Molecule.Definition93AffineAxisScaledSpeedTimeGain

/-!
# Actual incoming-contact time volume with the relative-speed constant

Locked arXiv:2408.07818v3,
Proposition 9.3(1), complete printed pages 78--79, the high-relative-speed
branch following (9.28).

Retain the literal original incoming phase, normal, velocity ball and
existence of a second contact at an arbitrary signed real time. The speed
condition is epsilon^(1-upsilon) <= kappa*norm(v1-v7), with kappa positive.
Only the native near-axis and shell contributions acquire kappa; the
far-time contribution and original integration interval stay unchanged.

The actual linear contact-tube bound gives the inverse-axis estimate.
The original affine residence theorem makes the zero-axis set null in
native real time, so the proved scaled-speed time integral applies to
the SAME event without assuming measurability of its existential time
projection. All fixed phases and the original angular normal are retained.
The incoming j=2 branch is legal for both C and O. No source integral,
angular integration, mixed-fixed cutting identity or full P9.3 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualIncomingScaledHighSpeedTimeVolume

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The literal incoming contact event has the native scaled-speed time
gain, uniformly in its fixed normal, without rescaling time or the event. -/
theorem lintegral_volume_angular_incoming_contact_exists_le_power_log
    {d : ℕ} (hd : 2 ≤ d) (epsilon upsilon kappa : ℝ)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1) (hkappa : 0 < kappa)
    (z₁ z₇ : PhasePoint d) (omega : HardSphere.CollisionNormal d)
    (a b R : ℝ) (hR : 0 ≤ R)
    (speed_lower : epsilon ^ (1 - upsilon) ≤ kappa * ‖z₁.2 - z₇.2‖) :
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1)
    let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
    (∫⁻ t₁ in Set.Icc a b, volume
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧ ∃ t₂ : ℝ,
        let z₂ : PhasePoint d :=
          (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
        ‖z₂.1 - z₇.1 + t₂ • (z₂.2 - z₇.2)‖ ≤ epsilon}) ≤
      ENNReal.ofReal (epsilon ^ upsilon) *
        (2 * ENNReal.ofReal kappa * V +
          4 * ENNReal.ofReal L * ENNReal.ofReal kappa * C +
          C * volume (Set.Icc a b)) := by
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
    ENNReal.ofReal (2 * R) ^ (d - 1)
  let A : ℝ → Velocity d := fun t => z₁.1 - z₇.1 + t • (z₁.2 - z₇.2)
  let event : ℝ → Set (Velocity d) := fun t₁ =>
    {v₂ | ‖v₂‖ ≤ R ∧ ∃ t₂ : ℝ,
      let z₂ : PhasePoint d :=
        (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      ‖z₂.1 - z₇.1 + t₂ • (z₂.2 - z₇.2)‖ ≤ epsilon}
  have relative_nonzero : z₁.2 - z₇.2 ≠ 0 := by
    intro zero
    have norm_zero : ‖z₁.2 - z₇.2‖ = 0 := norm_eq_zero.mpr zero
    rw [norm_zero, mul_zero] at speed_lower
    exact (not_le_of_gt (Real.rpow_pos_of_pos he (1 - upsilon))) speed_lower
  have zero_axis : volume {t : ℝ | ‖A t‖ ≤ 0} = 0 := by
    have bounded := (AffineTimeResidence.residence_measurable_volume
      (z₁.1 - z₇.1) (z₁.2 - z₇.2) relative_nonzero 0).2
    have nonpos : volume {t : ℝ | ‖A t‖ ≤ 0} ≤ 0 := by
      simpa only [mul_zero, zero_div, ENNReal.ofReal_zero] using bounded
    exact le_antisymm nonpos bot_le
  have positive_axis : ∀ᵐ t ∂(volume : Measure ℝ), 0 < ‖A t‖ := by
    rw [ae_iff]
    simpa only [not_lt] using zero_axis
  have ball_bound (t : ℝ) : volume (event t) ≤ V := by
    apply measure_mono
    intro v₂ member
    simpa only [Metric.mem_closedBall, dist_zero_right] using member.1
  have contact_bound (t : ℝ) (positive : 0 < ‖A t‖) :
      volume (event t) ≤
        (C * ENNReal.ofReal epsilon) * (ENNReal.ofReal ‖A t‖)⁻¹ := by
    let delta : ℝ := 2 * epsilon * (R + ‖z₇.2‖) / ‖A t‖
    have literal := ActualIncomingLinearContactTube.volume_angular_incoming_contact_exists_le_linear
      hd epsilon he.le z₁ z₇ t omega R hR (norm_pos_iff.mp positive)
    have radius_formula : ENNReal.ofReal (2 * delta) =
        (4 : ℝ≥0∞) * ENNReal.ofReal epsilon * ENNReal.ofReal (R + ‖z₇.2‖) *
          (ENNReal.ofReal ‖A t‖)⁻¹ := by
      have real_formula : 2 * delta = (4 * epsilon * (R + ‖z₇.2‖)) / ‖A t‖ := by
        dsimp only [delta]
        ring
      rw [real_formula, ENNReal.ofReal_div_of_pos positive, div_eq_mul_inv,
        ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) he.le),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    calc
      _ ≤ ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1) := literal
      _ = _ := by
        rw [radius_formula]
        dsimp only [C]
        ac_rfl
  have comparison : ∀ᵐ t ∂(volume : Measure ℝ), volume (event t) ≤
      min V ((C * ENNReal.ofReal epsilon) * (ENNReal.ofReal ‖A t‖)⁻¹) := by
    filter_upwards [positive_axis] with t positive
    exact le_min (ball_bound t) (contact_bound t positive)
  calc
    (∫⁻ t in Set.Icc a b, volume (event t)) ≤
        ∫⁻ t in Set.Icc a b,
          min V ((C * ENNReal.ofReal epsilon) * (ENNReal.ofReal ‖A t‖)⁻¹) :=
      lintegral_mono_ae (ae_restrict_of_ae comparison)
    _ ≤ _ := AffineAxisScaledSpeedTimeGain.lintegral_min_scaled_inv_affine_norm_le_power_log
      (z₁.1 - z₇.1) (z₁.2 - z₇.2) a b epsilon upsilon kappa
        he heOne hupsilon hkappa speed_lower V C

end

end Boltzmann.Molecule.ActualIncomingScaledHighSpeedTimeVolume
