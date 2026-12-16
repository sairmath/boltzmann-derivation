module

public import Boltzmann.HardSphere.ContactTubeHalfThresholdGain
public import Boltzmann.Molecule.Definition93ActualIncomingContactTubeVolume

/-!
# Actual contact volume at the exact half-axis threshold

Locked arXiv:2408.07818v3,
Proposition 9.3(1), complete printed pages 78--79, (9.28).

The original incoming j=2 contact set for either C/O keeps the fixed normal,
actual incoming phase, native velocity measure and unrestricted signed
second-contact time. Under the half-axis threshold, the radius bound doubles
and the explicit transverse coefficient becomes eight. The actual dimension
restriction and real power remain unchanged. No event measurability, source
law, time rescaling or full P9.3 is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualIncomingHalfAxisGain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The incoming j=2 branch gains the literal real power at every normal;
the dimension restriction supplies at least one transverse coordinate. -/
theorem volume_angular_incoming_half_axis_le
    {d : ℕ} (hd : 2 ≤ d) (epsilon upsilon : ℝ)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1)
    (z₁ z₇ : PhasePoint d) (t₁ : ℝ)
    (omega : HardSphere.CollisionNormal d) (R : ℝ) (hR : 0 ≤ R)
    (axis_lower : epsilon ^ (1 - upsilon) / 2 ≤
      ‖z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)‖) :
    volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧ ∃ t₂ : ℝ,
      let z₂ : PhasePoint d :=
        (z₁.1 + t₁ • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      ‖z₂.1 - z₇.1 + t₂ • (z₂.2 - z₇.2)‖ ≤ epsilon} ≤
      ENNReal.ofReal (epsilon ^ upsilon *
        ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1))) := by
  let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
  let rho : ℝ := epsilon ^ upsilon
  let S : ℝ := R + ‖z₇.2‖
  obtain ⟨axis_positive, width_positive, width_le_one, _, radius_bound⟩ :=
    HardSphere.ContactTubeHalfThresholdGain.half_axis_radius_and_log_bounds
      epsilon upsilon ‖A‖ R z₇.2 he heOne hupsilon hR axis_lower
  have hS : 0 ≤ S := add_nonneg hR (norm_nonneg _)
  have base_bound : ENNReal.ofReal (2 * (2 * epsilon * S / ‖A‖)) ≤
      ENNReal.ofReal (rho * (8 * S)) := by
    apply ENNReal.ofReal_le_ofReal
    change 2 * (2 * epsilon * (R + ‖z₇.2‖) / ‖A‖) ≤
      epsilon ^ upsilon * (8 * (R + ‖z₇.2‖))
    linarith [radius_bound]
  have width_power : rho ^ (d - 1) ≤ rho := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one width_positive.le width_le_one
        (show 1 ≤ d - 1 by omega))
  have scalar_bound :
      ENNReal.ofReal (2 * R) * ENNReal.ofReal (rho * (8 * S)) ^ (d - 1) ≤
        ENNReal.ofReal (rho * ((2 * R) * (8 * S) ^ (d - 1))) := by
    rw [← ENNReal.ofReal_pow (mul_nonneg width_positive.le (by positivity)),
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hR)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow]
    calc
      _ ≤ (2 * R) * (rho * (8 * S) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right width_power (by positivity)) (by positivity)
      _ = _ := by ring
  exact (ActualIncomingContactTubeVolume.volume_angular_incoming_contact_exists_le
    (by omega) epsilon he.le z₁ z₇ t₁ omega R hR
      (norm_pos_iff.mp axis_positive)).trans
        ((mul_le_mul_right (pow_le_pow_left' base_bound (d - 1))
          (ENNReal.ofReal (2 * R))).trans scalar_bound)

end

end Boltzmann.Molecule.ActualIncomingHalfAxisGain
