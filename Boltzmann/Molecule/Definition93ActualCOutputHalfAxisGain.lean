module

public import Boltzmann.HardSphere.ContactTubeHalfThresholdGain
public import Boltzmann.Molecule.Definition93ActualCOutputContactLogVolume

/-!
# Actual contact volume at the exact half-axis threshold

Locked arXiv:2408.07818v3,
Proposition 9.3(1), complete printed pages 78--79, (9.28).

Both literal C output contact sets retain their original sphere-times-velocity
measure, speed cutoffs and signed second-contact time. The half-axis threshold
complementary to the original small-axis branch supplies positive axis and
unchanged polar width. The proved C918 coefficient retains sixteen in the tube
term and the unchanged ball term. No event measurability, source law, time
rescaling or full P9.3 is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCOutputHalfAxisGain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The first literal C output contact set has the epsilon^upsilon gain
under the actual half-axis condition, with an explicit original-data bound. -/
theorem volume_C_first_output_half_axis_le
    {d : ℕ} (hd : 2 ≤ d) (epsilon upsilon : ℝ)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1)
    (z₁ z₇ : PhasePoint d) (t₁ R : ℝ) (hR : 0 ≤ R)
    (axis_lower : epsilon ^ (1 - upsilon) / 2 ≤
      ‖z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)‖) :
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    (HardSphere.collisionSphereMeasure d).prod volume
      {w : HardSphere.CollisionNormal d × Velocity d | ‖w.2‖ ≤ R ∧
        let q := definition73SerialOutput .C epsilon (t₁, (z₁,
          (z₁.1 + t₁ • (z₁.2 - w.2) - epsilon • (w.1 : Velocity d), w.2)))
        ‖q.1.2‖ ≤ R ∧ ∃ t₂ : ℝ,
          ‖q.1.1 - z₇.1 + t₂ • (q.1.2 - z₇.2)‖ ≤ epsilon} ≤
      D * ENNReal.ofReal (epsilon ^ upsilon *
        ((2 * R) ^ d + 16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
          (R + ‖z₇.2‖) * (2 * R) ^ (d - 1))) := by
  let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
  obtain ⟨axis_positive, width_positive, width_le_one, _, _⟩ :=
    HardSphere.ContactTubeHalfThresholdGain.half_axis_radius_and_log_bounds
      epsilon upsilon ‖A‖ R z₇.2 he heOne hupsilon hR axis_lower
  have nonzero : A ≠ 0 := norm_pos_iff.mp axis_positive
  exact (ActualCOutputContactLogVolume.volume_C_first_output_contact_exists_le_log
    hd he z₁ z₇ t₁ R hR nonzero width_positive width_le_one).trans
      (HardSphere.ContactTubeHalfThresholdGain.contact_tube_half_axis_log_coefficient_le
        D epsilon upsilon ‖A‖ R z₇.2 he heOne hupsilon hR axis_lower)

/-- The second literal C output has the same half-axis gain; its
epsilon-shifted position and full original contact predicate are retained. -/
theorem volume_C_second_output_half_axis_le
    {d : ℕ} (hd : 2 ≤ d) (epsilon upsilon : ℝ)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1)
    (z₁ z₇ : PhasePoint d) (t₁ R : ℝ) (hR : 0 ≤ R)
    (axis_lower : epsilon ^ (1 - upsilon) / 2 ≤
      ‖z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)‖) :
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    (HardSphere.collisionSphereMeasure d).prod volume
      {w : HardSphere.CollisionNormal d × Velocity d | ‖w.2‖ ≤ R ∧
        let q := definition73SerialOutput .C epsilon (t₁, (z₁,
          (z₁.1 + t₁ • (z₁.2 - w.2) - epsilon • (w.1 : Velocity d), w.2)))
        ‖q.2.2‖ ≤ R ∧ ∃ t₂ : ℝ,
          ‖q.2.1 - z₇.1 + t₂ • (q.2.2 - z₇.2)‖ ≤ epsilon} ≤
      D * ENNReal.ofReal (epsilon ^ upsilon *
        ((2 * R) ^ d + 16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
          (R + ‖z₇.2‖) * (2 * R) ^ (d - 1))) := by
  let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
  obtain ⟨axis_positive, width_positive, width_le_one, _, _⟩ :=
    HardSphere.ContactTubeHalfThresholdGain.half_axis_radius_and_log_bounds
      epsilon upsilon ‖A‖ R z₇.2 he heOne hupsilon hR axis_lower
  have nonzero : A ≠ 0 := norm_pos_iff.mp axis_positive
  exact (ActualCOutputContactLogVolume.volume_C_second_output_contact_exists_le_log
    hd he z₁ z₇ t₁ R hR nonzero width_positive width_le_one).trans
      (HardSphere.ContactTubeHalfThresholdGain.contact_tube_half_axis_log_coefficient_le
        D epsilon upsilon ‖A‖ R z₇.2 he heOne hupsilon hR axis_lower)

end

end Boltzmann.Molecule.ActualCOutputHalfAxisGain
