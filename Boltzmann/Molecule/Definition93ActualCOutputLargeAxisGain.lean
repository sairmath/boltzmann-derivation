module

public import Boltzmann.HardSphere.ContactTubeRealPowerGain
public import Boltzmann.Molecule.Definition93ActualCOutputContactLogVolume

/-!
# Actual C contact-set epsilon gain in the large-axis branch

Locked Proposition 9.3(1), printed
pages 78--79. The literal lower bound on the original affine axis implies
that it is nonzero. Choosing the proved polar width epsilon^upsilon in
the native actual-contact logarithmic bound gives the exact real-power
gain, with the complete explicit polynomial/log coefficient retained.

Both actual serial C output slots, original speed cutoffs, fixed seventh
phase and arbitrary real second-contact time are unchanged. No time
ordering, fixed velocity bound, physical source factorization, flux bound,
essential-supremum or unrestricted Delta conclusion is assumed or claimed.
This is the large-axis volume branch, not all of Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCOutputLargeAxisGain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The first literal C output contact set has the epsilon^upsilon gain
under the actual large-axis condition, with an explicit original-data bound. -/
theorem volume_C_first_output_large_axis_le
    {d : ℕ} (hd : 2 ≤ d) (epsilon upsilon : ℝ)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1)
    (z₁ z₇ : PhasePoint d) (t₁ R : ℝ) (hR : 0 ≤ R)
    (axis_lower : epsilon ^ (1 - upsilon) ≤
      ‖z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)‖) :
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    (HardSphere.collisionSphereMeasure d).prod volume
      {w : HardSphere.CollisionNormal d × Velocity d | ‖w.2‖ ≤ R ∧
        let q := definition73SerialOutput .C epsilon (t₁, (z₁,
          (z₁.1 + t₁ • (z₁.2 - w.2) - epsilon • (w.1 : Velocity d), w.2)))
        ‖q.1.2‖ ≤ R ∧ ∃ t₂ : ℝ,
          ‖q.1.1 - z₇.1 + t₂ • (q.1.2 - z₇.2)‖ ≤ epsilon} ≤
      D * ENNReal.ofReal (epsilon ^ upsilon *
        ((2 * R) ^ d + 8 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
          (R + ‖z₇.2‖) * (2 * R) ^ (d - 1))) := by
  let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
  obtain ⟨axis_positive, width_positive, width_le_one, _, _⟩ :=
    HardSphere.ContactTubeRealPowerGain.large_axis_radius_and_log_bounds
      epsilon upsilon ‖A‖ R z₇.2 he heOne hupsilon hR axis_lower
  have nonzero : A ≠ 0 := norm_pos_iff.mp axis_positive
  exact (ActualCOutputContactLogVolume.volume_C_first_output_contact_exists_le_log
    hd he z₁ z₇ t₁ R hR nonzero width_positive width_le_one).trans
      (HardSphere.ContactTubeRealPowerGain.contact_tube_log_coefficient_le
        D epsilon upsilon ‖A‖ R z₇.2 he heOne hupsilon hR axis_lower)

/-- The second literal C output has the same large-axis gain; its
epsilon-shifted position and full original contact predicate are retained. -/
theorem volume_C_second_output_large_axis_le
    {d : ℕ} (hd : 2 ≤ d) (epsilon upsilon : ℝ)
    (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (hupsilon : 0 < upsilon ∧ upsilon < 1)
    (z₁ z₇ : PhasePoint d) (t₁ R : ℝ) (hR : 0 ≤ R)
    (axis_lower : epsilon ^ (1 - upsilon) ≤
      ‖z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)‖) :
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    (HardSphere.collisionSphereMeasure d).prod volume
      {w : HardSphere.CollisionNormal d × Velocity d | ‖w.2‖ ≤ R ∧
        let q := definition73SerialOutput .C epsilon (t₁, (z₁,
          (z₁.1 + t₁ • (z₁.2 - w.2) - epsilon • (w.1 : Velocity d), w.2)))
        ‖q.2.2‖ ≤ R ∧ ∃ t₂ : ℝ,
          ‖q.2.1 - z₇.1 + t₂ • (q.2.2 - z₇.2)‖ ≤ epsilon} ≤
      D * ENNReal.ofReal (epsilon ^ upsilon *
        ((2 * R) ^ d + 8 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
          (R + ‖z₇.2‖) * (2 * R) ^ (d - 1))) := by
  let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
  obtain ⟨axis_positive, width_positive, width_le_one, _, _⟩ :=
    HardSphere.ContactTubeRealPowerGain.large_axis_radius_and_log_bounds
      epsilon upsilon ‖A‖ R z₇.2 he heOne hupsilon hR axis_lower
  have nonzero : A ≠ 0 := norm_pos_iff.mp axis_positive
  exact (ActualCOutputContactLogVolume.volume_C_second_output_contact_exists_le_log
    hd he z₁ z₇ t₁ R hR nonzero width_positive width_le_one).trans
      (HardSphere.ContactTubeRealPowerGain.contact_tube_log_coefficient_le
        D epsilon upsilon ‖A‖ R z₇.2 he heOne hupsilon hR axis_lower)

end

end Boltzmann.Molecule.ActualCOutputLargeAxisGain
