module

public import Boltzmann.HardSphere.AffineTubeJointLogVolume
public import Boltzmann.Molecule.Definition93ActualCOutputContactTube

/-!
# Actual C output contacts in the original angular velocity measure

Locked Proposition 9.3(1), printed
78--79, equations (9.26)--(9.29). The literal C serial output on the original
angular input supplies its own first contact. A second contact at ANY real
time and the original outgoing speed cutoff yield the derived affine tube.
The proved native logarithmic joint-volume bound then applies by measure
monotonicity. No measurable existential projection is assumed.

Both original output slots, their full positions and velocities, and the
unchanged incoming velocity ball are retained. The fixed seventh velocity
stays in the radius; it is not silently bounded. The zero-axis branch is
separate, not discarded as a null set. No independent physical two-atom
source law, flux estimate, Q factorization, or unrestricted Delta is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCOutputContactLogVolume

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

private def normalizedAxis {d : ℕ} (A : Velocity d) (hA : A ≠ 0) :
    HardSphere.CollisionNormal d :=
  ⟨(‖A‖⁻¹ : ℝ) • A, by
    have norm_ne : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
    have normalized : ‖(‖A‖⁻¹ : ℝ) • A‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg A)), inv_mul_cancel₀ norm_ne]
    simpa only [Metric.mem_sphere, dist_zero_right] using normalized⟩

/-- All original angular inputs whose first C output has the original
speed cutoff and a second contact obey the native logarithmic volume bound. -/
theorem volume_C_first_output_contact_exists_le_log
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ z₇ : PhasePoint d) (t₁ : ℝ) (R : ℝ) (hR : 0 ≤ R)
    (direction_nonzero : z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2) ≠ 0)
    {rho : ℝ} (hrho : 0 < rho) (hrhoOne : rho ≤ 1) :
    let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
    let delta : ℝ := 2 * epsilon * (R + ‖z₇.2‖) / ‖A‖
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let C : ℝ≥0∞ := ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1)
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    (HardSphere.collisionSphereMeasure d).prod volume
      {w : HardSphere.CollisionNormal d × Velocity d | ‖w.2‖ ≤ R ∧
        let q := definition73SerialOutput .C epsilon (t₁, (z₁,
          (z₁.1 + t₁ • (z₁.2 - w.2) - epsilon • (w.1 : Velocity d), w.2)))
        ‖q.1.2‖ ≤ R ∧ ∃ t₂ : ℝ,
          ‖q.1.1 - z₇.1 + t₂ • (q.1.2 - z₇.2)‖ ≤ epsilon} ≤
      D * (V * ENNReal.ofReal rho +
        2 * ENNReal.ofReal (1 + Real.log (rho⁻¹) / Real.log 2) * C) := by
  let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
  let delta : ℝ := 2 * epsilon * (R + ‖z₇.2‖) / ‖A‖
  let nu := normalizedAxis A direction_nonzero
  have delta_nonneg : 0 ≤ delta := by dsimp only [delta]; positivity
  apply le_trans (b := (HardSphere.collisionSphereMeasure d).prod volume
    {w : HardSphere.CollisionNormal d × Velocity d | ‖w.2‖ ≤ R ∧
      ‖(⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ • (w.1 : Velocity d) - (z₁.2 - z₇.2)) -
        ⟪⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ • (w.1 : Velocity d) - (z₁.2 - z₇.2),
          (nu : Velocity d)⟫_ℝ • (nu : Velocity d)‖ ≤ delta})
  · apply measure_mono
    intro w member
    obtain ⟨speed, output_speed, t₂, contact₂⟩ := member
    exact ⟨speed, ActualCOutputContactTube.angular_C_first_output_affine_tube_le
      he z₁ z₇ t₁ t₂ w.1 w.2 R output_speed contact₂ direction_nonzero⟩
  · exact HardSphere.AffineTubeJointLogVolume.volume_normal_affine_tube_joint_le_log
      hd nu z₁.2 (z₁.2 - z₇.2) R delta hR delta_nonneg hrho hrhoOne

/-- The literal second C output is handled by the perpendicular joint
tube bound, with no removal of its epsilon-shifted first-contact position. -/
theorem volume_C_second_output_contact_exists_le_log
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ z₇ : PhasePoint d) (t₁ : ℝ) (R : ℝ) (hR : 0 ≤ R)
    (direction_nonzero : z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2) ≠ 0)
    {rho : ℝ} (hrho : 0 < rho) (hrhoOne : rho ≤ 1) :
    let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
    let delta : ℝ := 2 * epsilon * (R + ‖z₇.2‖) / ‖A‖
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let C : ℝ≥0∞ := ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1)
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    (HardSphere.collisionSphereMeasure d).prod volume
      {w : HardSphere.CollisionNormal d × Velocity d | ‖w.2‖ ≤ R ∧
        let q := definition73SerialOutput .C epsilon (t₁, (z₁,
          (z₁.1 + t₁ • (z₁.2 - w.2) - epsilon • (w.1 : Velocity d), w.2)))
        ‖q.2.2‖ ≤ R ∧ ∃ t₂ : ℝ,
          ‖q.2.1 - z₇.1 + t₂ • (q.2.2 - z₇.2)‖ ≤ epsilon} ≤
      D * (V * ENNReal.ofReal rho +
        2 * ENNReal.ofReal (1 + Real.log (rho⁻¹) / Real.log 2) * C) := by
  let A : Velocity d := z₁.1 - z₇.1 + t₁ • (z₁.2 - z₇.2)
  let delta : ℝ := 2 * epsilon * (R + ‖z₇.2‖) / ‖A‖
  let nu := normalizedAxis A direction_nonzero
  have delta_nonneg : 0 ≤ delta := by dsimp only [delta]; positivity
  apply le_trans (b := (HardSphere.collisionSphereMeasure d).prod volume
    {w : HardSphere.CollisionNormal d × Velocity d | ‖w.2‖ ≤ R ∧
      ‖((z₁.2 - w.2) - ⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ •
          (w.1 : Velocity d) - (z₁.2 - z₇.2)) -
        ⟪(z₁.2 - w.2) - ⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ •
          (w.1 : Velocity d) - (z₁.2 - z₇.2), (nu : Velocity d)⟫_ℝ •
            (nu : Velocity d)‖ ≤ delta})
  · apply measure_mono
    intro w member
    obtain ⟨speed, output_speed, t₂, contact₂⟩ := member
    exact ⟨speed, ActualCOutputContactTube.angular_C_second_output_affine_tube_le
      he z₁ z₇ t₁ t₂ w.1 w.2 R output_speed contact₂ direction_nonzero⟩
  · exact HardSphere.AffineTubeJointLogVolume.volume_perpendicular_affine_tube_joint_le_log
      hd nu z₁.2 (z₁.2 - z₇.2) R delta hR delta_nonneg hrho hrhoOne

end

end Boltzmann.Molecule.ActualCOutputContactLogVolume
