module

public import Boltzmann.HardSphere.PerpendicularVelocityVolume

/-!
# A native collision-sphere double polar-cap bound

Source: the locked arXiv:2408.07818v3,
Proposition 9.3(1), the joint angular-volume step after (9.28), complete
printed pages 78--79.

The literal cap set consists of normals whose perpendicular component
relative to a fixed unit axis has norm at most q. Its actual radial cone
lies in the unit velocity ball and a perpendicular cylinder of width q.
The existing cone formula for the UNNORMALIZED collision-sphere measure
and the existing native cylinder-volume bound give the displayed factor
d*2*(2q)^(d-1), with no angular chart or probability normalization.

The bound includes q=0 and every positive dimension. In dimension one
the zero exponent correctly gives no angular gain. This file proves only
the cap estimate, not a joint velocity/angular tube bound, a source law,
a dyadic estimate, or Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.CollisionPolarCapVolume

open MeasureTheory
open scoped ENNReal InnerProductSpace Pointwise

noncomputable section

/-- The actual double polar cap is measurable for every real width. -/
theorem measurableSet_collisionPolarCap
    {d : ℕ} (axis : CollisionNormal d) (q : ℝ) :
    MeasurableSet {omega : CollisionNormal d |
      ‖(omega : Velocity d) -
        ⟪(omega : Velocity d), (axis : Velocity d)⟫_ℝ •
          (axis : Velocity d)‖ ≤ q} := by
  have continuous_residual : Continuous (fun omega : CollisionNormal d =>
      ‖(omega : Velocity d) - ⟪(omega : Velocity d), (axis : Velocity d)⟫_ℝ •
        (axis : Velocity d)‖) := by fun_prop
  exact measurableSet_le continuous_residual.measurable measurable_const

/-- Surface measure of the literal two-polar-cap set, derived from its
actual radial cone and the native perpendicular-cylinder volume theorem. -/
theorem collisionSphereMeasure_polarCap_le
    {d : ℕ} (hd : 0 < d) (axis : CollisionNormal d)
    (q : ℝ) (hq : 0 ≤ q) :
    collisionSphereMeasure d {omega : CollisionNormal d |
      ‖(omega : Velocity d) -
        ⟪(omega : Velocity d), (axis : Velocity d)⟫_ℝ •
          (axis : Velocity d)‖ ≤ q} ≤
      (d : ℝ≥0∞) * ENNReal.ofReal 2 * ENNReal.ofReal (2 * q) ^ (d - 1) := by
  let cap : Set (CollisionNormal d) := {omega |
    ‖(omega : Velocity d) -
      ⟪(omega : Velocity d), (axis : Velocity d)⟫_ℝ •
        (axis : Velocity d)‖ ≤ q}
  have cone_subset :
      Set.Ioo (0 : ℝ) 1 • (Subtype.val '' cap) ⊆
        {v : Velocity d | ‖v‖ ≤ 1 ∧
          ‖(0 - v) - ⟪0 - v, (axis : Velocity d)⟫_ℝ •
            (axis : Velocity d)‖ ≤ q} := by
    rintro v ⟨r, hr, _, ⟨omega, homega, rfl⟩, rfl⟩
    constructor
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
        CollisionNormal.norm_coe, mul_one]
      exact hr.2.le
    · have residual :
          (0 - r • (omega : Velocity d)) -
              ⟪0 - r • (omega : Velocity d), (axis : Velocity d)⟫_ℝ •
                (axis : Velocity d) =
            -(r • ((omega : Velocity d) -
              ⟪(omega : Velocity d), (axis : Velocity d)⟫_ℝ •
                (axis : Velocity d))) := by
        simp only [zero_sub, inner_neg_left, real_inner_smul_left]
        module
      rw [residual, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
      calc
        _ ≤ r * q := mul_le_mul_of_nonneg_left homega hr.1.le
        _ ≤ 1 * q := mul_le_mul_of_nonneg_right hr.2.le hq
        _ = q := one_mul q
  rw [collisionSphereMeasure_apply (measurableSet_collisionPolarCap axis q)]
  calc
    (d : ℝ≥0∞) * volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' cap)) ≤
        (d : ℝ≥0∞) * volume {v : Velocity d | ‖v‖ ≤ 1 ∧
          ‖(0 - v) - ⟪0 - v, (axis : Velocity d)⟫_ℝ •
            (axis : Velocity d)‖ ≤ q} :=
      mul_le_mul_right (measure_mono cone_subset) _
    _ ≤ (d : ℝ≥0∞) *
        (ENNReal.ofReal (2 * 1) * ENNReal.ofReal (2 * q) ^ (d - 1)) :=
      mul_le_mul_right
        (PerpendicularVelocityVolume.volume_perpendicular_velocity_le
          hd axis 0 1 q (by norm_num) hq) _
    _ = (d : ℝ≥0∞) * ENNReal.ofReal 2 *
        ENNReal.ofReal (2 * q) ^ (d - 1) := by
      simp only [mul_one, mul_assoc]

end

end Boltzmann.HardSphere.CollisionPolarCapVolume
