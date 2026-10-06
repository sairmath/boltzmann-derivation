module

public import Boltzmann.HardSphere.PerpendicularAffineTubeVelocitySlice
public import Boltzmann.HardSphere.CollisionPolarDyadicSlices

/-!
# Actual joint sphere and velocity volume of a perpendicular affine tube

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the joint angular-volume step following (9.28),
complete printed pages 78--79.

A fixed unit eta orthogonal to the given axis nu is constructed in
dimension at least two. The existing perpendicular slice bound keeps
the original velocity ball and the full affine center. Its denominator
is exactly the polar-angle variable with pole eta; the zero-angle set
is null for the ACTUAL unnormalized sphere measure by the zero-width
cap bound. No uniform angle or externally supplied AE premise is used.

Borel measurability gives the literal product-measure slicing identity,
and the proved finite dyadic integral supplies the displayed bound. The
auxiliary eta is absent from both the joint set and the final constants.
Zero radii and N=0 are retained. This is not an epsilon/log asymptotic,
a two-atom source identity, or complete Proposition 9.3 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.PerpendicularAffineTubeJointVolume

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- An explicit finite dyadic bound on the original joint angular/velocity
measure of the literal perpendicular-component affine tube. -/
theorem volume_perpendicular_affine_tube_joint_le_finite_dyadic
    {d : ℕ} (hd : 2 ≤ d) (nu : CollisionNormal d) (v₁ b : Velocity d)
    (R delta : ℝ) (hR : 0 ≤ R) (hdelta : 0 ≤ delta) (N : ℕ) :
    let q : ℕ → ℝ := fun k => ((2 : ℝ) ^ k)⁻¹
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let C : ℝ≥0∞ := ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1)
    (collisionSphereMeasure d).prod volume
      {w : CollisionNormal d × Velocity d | ‖w.2‖ ≤ R ∧
        ‖((v₁ - w.2) - ⟪v₁ - w.2, (w.1 : Velocity d)⟫_ℝ •
            (w.1 : Velocity d) - b) -
          ⟪(v₁ - w.2) - ⟪v₁ - w.2, (w.1 : Velocity d)⟫_ℝ •
            (w.1 : Velocity d) - b, (nu : Velocity d)⟫_ℝ •
              (nu : Velocity d)‖ ≤ delta} ≤
      V * ((d : ℝ≥0∞) * ENNReal.ofReal 2 * ENNReal.ofReal (2 * q N) ^ (d - 1)) +
      ∑ k ∈ Finset.range N,
        (C * (ENNReal.ofReal (q (k + 1)))⁻¹) *
          ((d : ℝ≥0∞) * ENNReal.ofReal 2 * ENNReal.ofReal (2 * q k) ^ (d - 1)) := by
  obtain ⟨eta, orthogonal⟩ :=
    PerpendicularAffineTubeVelocitySlice.exists_collisionNormal_orthogonal hd nu
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let C : ℝ≥0∞ := ENNReal.ofReal (2 * delta) * ENNReal.ofReal (2 * R) ^ (d - 1)
  let s : CollisionNormal d → ℝ := fun omega =>
    ‖(omega : Velocity d) -
      ⟪(omega : Velocity d), (eta : Velocity d)⟫_ℝ • (eta : Velocity d)‖
  let slice : CollisionNormal d → Set (Velocity d) := fun omega =>
    {v₂ | ‖v₂‖ ≤ R ∧
      ‖((v₁ - v₂) - ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ •
          (omega : Velocity d) - b) -
        ⟪(v₁ - v₂) - ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ •
          (omega : Velocity d) - b, (nu : Velocity d)⟫_ℝ •
            (nu : Velocity d)‖ ≤ delta}
  have positive_dimension : 0 < d := by omega
  have transverse_nonzero : d - 1 ≠ 0 := by omega
  have direction_norm (omega : CollisionNormal d) :
      ‖(eta : Velocity d) -
        ⟪(eta : Velocity d), (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ =
        s omega :=
    PerpendicularAffineTubeVelocitySlice.perpendicular_direction_norm_eq_polar eta omega
  have zero_cap : collisionSphereMeasure d {omega | s omega ≤ 0} = 0 := by
    have bound := CollisionPolarCapVolume.collisionSphereMeasure_polarCap_le
      positive_dimension eta 0 (by rfl)
    have nonpos : collisionSphereMeasure d {omega | s omega ≤ 0} ≤ 0 := by
      simpa only [s, mul_zero, ENNReal.ofReal_zero, zero_pow transverse_nonzero]
        using bound
    exact le_antisymm nonpos bot_le
  have positive_ae : ∀ᵐ omega ∂collisionSphereMeasure d, 0 < s omega := by
    rw [ae_iff]
    simpa only [not_lt] using zero_cap
  have slice_bound : ∀ᵐ omega ∂collisionSphereMeasure d,
      volume (slice omega) ≤ min V (C * (ENNReal.ofReal (s omega))⁻¹) := by
    filter_upwards [positive_ae] with omega hpositive
    apply le_min
    · apply measure_mono
      intro v₂ hv₂
      exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hv₂.1)
    · have nondegenerate : (eta : Velocity d) -
          ⟪(eta : Velocity d), (omega : Velocity d)⟫_ℝ • (omega : Velocity d) ≠ 0 := by
        apply norm_pos_iff.mp
        rw [direction_norm]
        exact hpositive
      have bounded : volume (slice omega) ≤
          ENNReal.ofReal (2 * (delta / s omega)) *
            ENNReal.ofReal (2 * R) ^ (d - 1) := by
        simpa only [direction_norm] using
          (PerpendicularAffineTubeVelocitySlice.volume_perpendicular_affine_tube_velocity_le
            positive_dimension nu eta omega orthogonal v₁ b R delta hR hdelta nondegenerate)
      calc
        volume (slice omega) ≤ ENNReal.ofReal (2 * (delta / s omega)) *
            ENNReal.ofReal (2 * R) ^ (d - 1) := bounded
        _ = C * (ENNReal.ofReal (s omega))⁻¹ := by
          rw [show 2 * (delta / s omega) = (2 * delta) / s omega by ring,
            ENNReal.ofReal_div_of_pos hpositive, div_eq_mul_inv]
          dsimp only [C]
          ac_rfl
  have joint_measurable : MeasurableSet
      {w : CollisionNormal d × Velocity d | w.2 ∈ slice w.1} := by
    have speed_continuous : Continuous (fun w : CollisionNormal d × Velocity d => ‖w.2‖) :=
      continuous_snd.norm
    have tube_continuous : Continuous (fun w : CollisionNormal d × Velocity d =>
        ‖((v₁ - w.2) - ⟪v₁ - w.2, (w.1 : Velocity d)⟫_ℝ •
            (w.1 : Velocity d) - b) -
          ⟪(v₁ - w.2) - ⟪v₁ - w.2, (w.1 : Velocity d)⟫_ℝ •
            (w.1 : Velocity d) - b, (nu : Velocity d)⟫_ℝ •
              (nu : Velocity d)‖) := by fun_prop
    exact (measurableSet_le speed_continuous.measurable measurable_const).inter
      (measurableSet_le tube_continuous.measurable measurable_const)
  calc
    _ = ∫⁻ omega, volume (slice omega) ∂collisionSphereMeasure d :=
      Measure.prod_apply joint_measurable
    _ ≤ ∫⁻ omega, min V (C * (ENNReal.ofReal (s omega))⁻¹)
        ∂collisionSphereMeasure d := lintegral_mono_ae slice_bound
    _ ≤ _ := CollisionPolarDyadicSlices.lintegral_min_inv_perpendicular_le_finite_dyadic
      positive_dimension eta V C N

end

end Boltzmann.HardSphere.PerpendicularAffineTubeJointVolume
