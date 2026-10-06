module

public import Boltzmann.HardSphere.PerpendicularVelocityVolume

/-!
# Native volume of an affine velocity tube with a nonunit axis

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the one-dimensional tube following (9.28), printed
pages 78--79.

The original nonzero axis A is normalized literally to norm(A) inverse
times A. An exact inner-product identity identifies the original
orthogonal remainder with the existing unit-axis perpendicular remainder.
The integrated velocity itself and its original norm cutoff are unchanged.
Thus the already proved native Lebesgue cylinder bound applies without a
new coordinate transformation, Jacobian, measurable rotation, or supplied
measure identity. The center is arbitrary and has no norm restriction.

Positive dimension, nonzero axis and nonnegative radii are explicit;
zero radii are retained. Dimension one gives no transverse volume gain.
This is only an affine velocity-volume bound, not a bound on angular
sphere measure, a two-atom source law, or Proposition 9.3 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NonunitAffineVelocityTubeVolume

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The literal nonunit-axis tube has the existing native cylinder-volume
bound. No rescaling or translation of the integrated velocity is made. -/
theorem volume_nonunit_affine_velocity_tube_le
    {d : ℕ} (hd : 0 < d) (A b : Velocity d) (hA : A ≠ 0)
    (R delta : ℝ) (hR : 0 ≤ R) (hdelta : 0 ≤ delta) :
    volume {v : Velocity d | ‖v‖ ≤ R ∧
      ‖(b - v) - (⟪A, b - v⟫_ℝ / ‖A‖ ^ 2) • A‖ ≤ delta} ≤
      ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * delta) ^ (d - 1) := by
  have norm_ne : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  have normalized : ‖(‖A‖⁻¹ : ℝ) • A‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg A)), inv_mul_cancel₀ norm_ne]
  let omega : CollisionNormal d :=
    ⟨(‖A‖⁻¹ : ℝ) • A, by
      simpa only [Metric.mem_sphere, dist_zero_right] using normalized⟩
  have projection (w : Velocity d) :
      (⟪w, (omega : Velocity d)⟫_ℝ) • (omega : Velocity d) =
        (⟪A, w⟫_ℝ / ‖A‖ ^ 2) • A := by
    change (⟪w, (‖A‖⁻¹ : ℝ) • A⟫_ℝ) • ((‖A‖⁻¹ : ℝ) • A) = _
    rw [real_inner_smul_right, smul_smul, real_inner_comm w A]
    congr 1
    simp only [div_eq_mul_inv, pow_two]
    ring
  simpa only [projection] using
    (PerpendicularVelocityVolume.volume_perpendicular_velocity_le
      hd omega b R delta hR hdelta)

end

end Boltzmann.HardSphere.NonunitAffineVelocityTubeVolume
