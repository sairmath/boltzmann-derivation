module

public import Boltzmann.HardSphere.CollisionPolarLogBound
public import Boltzmann.HardSphere.NormalAffineTubeJointVolume
public import Boltzmann.HardSphere.PerpendicularAffineTubeJointVolume

/-!
# Native joint affine-tube volumes with logarithmic angular cost

Locked Proposition 9.3(1), printed
pages 78--79, the joint volume step after (9.28). The actual finite-depth
normal and perpendicular tube bounds are evaluated at a proved dyadic
depth reaching the REAL cutoff rho. Its logarithmic count is proved, not
assumed. No real layer parameter is rounded and no positive-angle premise
is added. The original sphere measure, velocity ball, fixed velocities
and arbitrary affine center are retained in both literal joint sets.

The auxiliary cutoff may be chosen independently of the tube radius;
0<rho<=1, zero tube radius and zero velocity radius are all retained.
This proves a native product-volume bound, not the two-atom source cut
identity, physical indicator, essential-supremum or P9.3 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.AffineTubeJointLogVolume

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The original normal-component joint tube has a logarithmic bound,
with no externally supplied dyadic depth or angular estimate. -/
theorem volume_normal_affine_tube_joint_le_log
    {d : ℕ} (hd : 2 ≤ d) (nu : CollisionNormal d) (v₁ b : Velocity d)
    (R delta : ℝ) (hR : 0 ≤ R) (hdelta : 0 ≤ delta)
    {rho : ℝ} (hrho : 0 < rho) (hrhoOne : rho ≤ 1) :
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let C : ℝ≥0∞ := ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1)
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    (collisionSphereMeasure d).prod volume
      {w : CollisionNormal d × Velocity d | ‖w.2‖ ≤ R ∧
        ‖(⟪v₁ - w.2, (w.1 : Velocity d)⟫_ℝ • (w.1 : Velocity d) - b) -
          ⟪⟪v₁ - w.2, (w.1 : Velocity d)⟫_ℝ • (w.1 : Velocity d) - b,
            (nu : Velocity d)⟫_ℝ • (nu : Velocity d)‖ ≤ delta} ≤
      D * (V * ENNReal.ofReal rho +
        2 * ENNReal.ofReal (1 + Real.log (rho⁻¹) / Real.log 2) * C) := by
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let C : ℝ≥0∞ := ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1)
  obtain ⟨N, bounded⟩ :=
    CollisionPolarLogBound.exists_finite_dyadic_bound_le_log hd V C hrho hrhoOne
  exact (NormalAffineTubeJointVolume.volume_normal_affine_tube_joint_le_finite_dyadic
    hd nu v₁ b R delta hR hdelta N).trans bounded

/-- The other literal C velocity component obeys the same native joint
logarithmic bound. The constructed transverse direction leaves no premise. -/
theorem volume_perpendicular_affine_tube_joint_le_log
    {d : ℕ} (hd : 2 ≤ d) (nu : CollisionNormal d) (v₁ b : Velocity d)
    (R delta : ℝ) (hR : 0 ≤ R) (hdelta : 0 ≤ delta)
    {rho : ℝ} (hrho : 0 < rho) (hrhoOne : rho ≤ 1) :
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let C : ℝ≥0∞ := ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1)
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    (collisionSphereMeasure d).prod volume
      {w : CollisionNormal d × Velocity d | ‖w.2‖ ≤ R ∧
        ‖((v₁ - w.2) - ⟪v₁ - w.2, (w.1 : Velocity d)⟫_ℝ •
            (w.1 : Velocity d) - b) -
          ⟪(v₁ - w.2) - ⟪v₁ - w.2, (w.1 : Velocity d)⟫_ℝ •
            (w.1 : Velocity d) - b, (nu : Velocity d)⟫_ℝ •
              (nu : Velocity d)‖ ≤ delta} ≤
      D * (V * ENNReal.ofReal rho +
        2 * ENNReal.ofReal (1 + Real.log (rho⁻¹) / Real.log 2) * C) := by
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let C : ℝ≥0∞ := ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1)
  obtain ⟨N, bounded⟩ :=
    CollisionPolarLogBound.exists_finite_dyadic_bound_le_log hd V C hrho hrhoOne
  exact (PerpendicularAffineTubeJointVolume.volume_perpendicular_affine_tube_joint_le_finite_dyadic
    hd nu v₁ b R delta hR hdelta N).trans bounded

end

end Boltzmann.HardSphere.AffineTubeJointLogVolume
