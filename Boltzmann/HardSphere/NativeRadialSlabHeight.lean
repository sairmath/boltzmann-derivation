module

public import Boltzmann.HardSphere.NativeSphereExactHeightLaw

/-!
# The full radial slab test in native sphere-height coordinates


Locked arXiv:2408.07818v3, P9.3(2) Case2, printed81, (9.39)--(9.40).
This applies the proved whole-sphere height law to the complete homogeneous
slab test, retaining its normal and rescaled position. The literal normal
coordinate is r*a and the rescaled position is a^(-1)*n. Only the open
height interval is used. This does not evaluate an almost-everywhere
conditional law at a prescribed height, and makes no source assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeRadialSlabHeight

open MeasureTheory Set NativeSphereExactHeightLaw
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The actual native height chart has the claimed scalar normal component
at every height in its original open interval. -/
theorem inner_radial_heightChart {d : ℕ} (n : CollisionNormal d)
    (r : ℝ) {a : ℝ} (ha : a ∈ Ioo (-1) 1)
    (theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1) :
    inner ℝ (r • (n : Velocity d)) (heightChart n a theta : Velocity d) = r * a := by
  have orthogonal : inner ℝ (n : Velocity d)
      (((theta : (Submodule.span ℝ {(n : Velocity d)})ᗮ)) : Velocity d) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp theta.1.property
  rw [heightChart_coe n ha theta, real_inner_smul_left, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    CollisionNormal.norm_coe, one_pow, mul_one, orthogonal, mul_zero, add_zero]

/-- The SAME measurable joint test under the positive-offset slab becomes
the native open-height integral. Infinite values and intrinsic S0 remain. -/
theorem lintegral_radial_slab_eq_height {d : ℕ} (hd : 2 ≤ d)
    (n : CollisionNormal d) {r : ℝ} (hr : 0 < r)
    {F : CollisionNormal d × Velocity d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ eta,
      (if inner ℝ (r • (n : Velocity d)) (eta : Velocity d) ∈ Ioo 1 2 then
        F (eta, (inner ℝ (r • (n : Velocity d)) (eta : Velocity d))⁻¹ •
          (r • (n : Velocity d))) else 0) ∂collisionSphereMeasure d) =
      ∫⁻ a : ℝ in Ioo (-1) 1,
        ∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1,
          ENNReal.ofReal ((1 - a ^ 2) ^ (((d : ℝ) - 3) / 2)) *
            (if r * a ∈ Ioo 1 2 then
              F (heightChart n a theta, a⁻¹ • (n : Velocity d)) else 0)
          ∂((volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere) := by
  let H : CollisionNormal d → ℝ≥0∞ := fun eta =>
    if inner ℝ (r • (n : Velocity d)) (eta : Velocity d) ∈ Ioo 1 2 then
      F (eta, (inner ℝ (r • (n : Velocity d)) (eta : Velocity d))⁻¹ •
        (r • (n : Velocity d))) else 0
  have hH : Measurable H := by
    have scalar : Measurable (fun eta : CollisionNormal d =>
        inner ℝ (r • (n : Velocity d)) (eta : Velocity d)) := by fun_prop
    apply Measurable.ite (scalar measurableSet_Ioo)
    · exact hF.comp (measurable_id.prodMk (scalar.inv.smul measurable_const))
    · exact measurable_const
  change (∫⁻ eta, H eta ∂collisionSphereMeasure d) = _
  rw [lintegral_sphere_eq_height hd n hH]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro a ha
  apply lintegral_congr
  intro theta
  dsimp only [H]
  rw [inner_radial_heightChart n r ha theta, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

end

end Boltzmann.HardSphere.NativeRadialSlabHeight
