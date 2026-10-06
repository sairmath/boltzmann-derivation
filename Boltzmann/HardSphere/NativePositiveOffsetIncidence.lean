module

public import Boltzmann.HardSphere.NativeUnitOffsetPolarIncidence
public import Boltzmann.HardSphere.NativeRadialIncidenceAmbient
public import Boltzmann.HardSphere.PositiveRadiusHomogeneousScaling
public import Boltzmann.HardSphere.PerpendicularOutputReadback

/-!
# Exact native positive-offset incidence in ambient coordinates


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.39)--(9.40). The actual unit-offset incidence law is applied to the
SAME paired test at the dilated position. Its native positive-radius
Jacobian is then composed with the existing ambient polar conversion.
The literal inverse norm, open radius threshold, and native height
density are retained. In dimension two the intrinsic sphere is S0 and
the density has its genuine exponent -1/2.

Joint height-profile measurability is derived from Measurable F, not
supplied separately. All tests and integrals may be infinite. The normal
at zero is explicitly totalized, and the proved exact displacement
readback recovers the original ambient position. No conditional law at
a prescribed height, physical source law, clock gap, or finiteness
hypothesis is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePositiveOffsetIncidence

open MeasureTheory Set NativeSphereExactHeightLaw ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- The actual native positive-offset incidence equals the complete
ambient inverse-radius/height-density integral of the SAME paired test. -/
theorem lintegral_positive_offset_eq_ambient
    {d : ℕ} (hd : 2 ≤ d) (n0 : CollisionNormal d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {F : CollisionNormal d × Velocity d → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (epsilon ^ ((d : ℝ) - 1)) *
      (∫⁻ eta, ∫⁻ tau : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
        F (eta, epsilon • ((eta : Velocity d) + (tau : Velocity d)))
        ∂(volume : Measure (Submodule.span ℝ {(eta : Velocity d)})ᗮ)
        ∂collisionSphereMeasure d) =
      ∫⁻ z : Velocity d in {z | epsilon < ‖z‖},
        ENNReal.ofReal (‖z‖⁻¹) *
          ENNReal.ofReal ((1 - (epsilon / ‖z‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
            ∫⁻ theta : Metric.sphere
                (0 : (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ) 1,
              F (heightChart (outputNormal n0 0 z) (epsilon / ‖z‖) theta, z)
              ∂((volume : Measure
                (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ).toSphere) := by
  let scaled : CollisionNormal d × Velocity d → ℝ≥0∞ :=
    fun p => F (p.1, epsilon • p.2)
  have hScaled : Measurable scaled := hF.comp (by fun_prop)
  let J : CollisionNormal d → ℝ → ℝ≥0∞ := fun n r =>
    ∫⁻ theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1,
      F (heightChart n (epsilon / r) theta, r • (n : Velocity d))
      ∂((volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere)
  let profileTest : ℝ × (CollisionNormal d × ℝ × CollisionNormal d) → ℝ≥0∞ :=
    fun p => F (p.2.2.2, p.1 • (p.2.1 : Velocity d))
  have hProfileTest : Measurable profileTest := hF.comp (by fun_prop)
  have heightProfile :=
    NativePerpendicularSphereProfile.measurable_parameterized_heightProfile hProfileTest
  have profileInput : Measurable (fun p : CollisionNormal d × ℝ =>
      (p.2, (p.1, epsilon / p.2))) := by fun_prop
  have hJ := heightProfile.comp profileInput
  change Measurable (fun p : CollisionNormal d × ℝ => J p.1 p.2) at hJ
  let P : CollisionNormal d × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((1 - (epsilon / p.2) ^ 2) ^ (((d : ℝ) - 3) / 2)) * J p.1 p.2
  have densityMeasurable : Measurable (fun p : CollisionNormal d × ℝ =>
      ENNReal.ofReal ((1 - (epsilon / p.2) ^ 2) ^ (((d : ℝ) - 3) / 2))) := by
    fun_prop
  have hP : Measurable P := densityMeasurable.mul hJ
  have scaledHeight (R : ℝ) : epsilon / (epsilon * R) = R⁻¹ := by
    rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_comm epsilon R⁻¹,
      mul_assoc, mul_inv_cancel₀ he.ne', mul_one]
  have unitScaled :
      (∫⁻ eta, ∫⁻ tau : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
        F (eta, epsilon • ((eta : Velocity d) + (tau : Velocity d)))
        ∂(volume : Measure (Submodule.span ℝ {(eta : Velocity d)})ᗮ)
        ∂collisionSphereMeasure d) =
      ∫⁻ n : CollisionNormal d, (∫⁻ R : ℝ in Ioi 1,
        ENNReal.ofReal (R ^ ((d : ℝ) - 2)) * P (n, epsilon * R))
        ∂collisionSphereMeasure d := by
    have unit := NativeUnitOffsetPolarIncidence.lintegral_unit_offset_eq_polar_height hd hScaled
    refine unit.trans ?_
    apply lintegral_congr
    intro n
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro R _hR
    dsimp only [scaled, P, J]
    rw [scaledHeight R]
    simpa only [smul_smul, mul_assoc] using
      (lintegral_const_mul'
        (μ := (volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere)
        (ENNReal.ofReal (R ^ ((d : ℝ) - 2)) *
          ENNReal.ofReal ((1 - (R⁻¹) ^ 2) ^ (((d : ℝ) - 3) / 2)))
        (fun theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1 =>
          F (heightChart n (R⁻¹) theta, (epsilon * R) • (n : Velocity d)))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  calc
    _ = ENNReal.ofReal (epsilon ^ ((d : ℝ) - 1)) *
        (∫⁻ n : CollisionNormal d, (∫⁻ R : ℝ in Ioi 1,
          ENNReal.ofReal (R ^ ((d : ℝ) - 2)) * P (n, epsilon * R))
          ∂collisionSphereMeasure d) :=
      congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ ((d : ℝ) - 1)) * value)
        unitScaled
    _ = ∫⁻ n : CollisionNormal d,
        (ENNReal.ofReal (epsilon ^ ((d : ℝ) - 1)) *
          ∫⁻ R : ℝ in Ioi 1,
            ENNReal.ofReal (R ^ ((d : ℝ) - 2)) * P (n, epsilon * R))
        ∂collisionSphereMeasure d :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ n : CollisionNormal d,
        (∫⁻ r : ℝ in Ioi epsilon, ENNReal.ofReal (r ^ ((d : ℝ) - 2)) * P (n, r))
        ∂collisionSphereMeasure d := by
      apply lintegral_congr
      intro n
      exact PositiveRadiusHomogeneousScaling.lintegral_positive_radius_scale d he
        (fun r => P (n, r))
    _ = ∫⁻ z : Velocity d in {z | epsilon < ‖z‖},
        ENNReal.ofReal (‖z‖⁻¹) * P (outputNormal n0 0 z, ‖z‖) :=
      NativeRadialIncidenceAmbient.lintegral_radial_weight_eq_ambient hd n0 epsilon he.le hP
    _ = _ := by
      apply setLIntegral_congr_fun (measurable_norm measurableSet_Ioi)
      intro z _hz
      have readback : ‖z‖ • (outputNormal n0 0 z : Velocity d) = z := by
        simpa only [sub_zero] using
          PerpendicularOutputReadback.norm_sub_smul_outputNormal n0 (0 : Velocity d) z
      dsimp only [P, J]
      rw [readback, mul_assoc]

end

end Boltzmann.HardSphere.NativePositiveOffsetIncidence
