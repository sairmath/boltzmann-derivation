module

public import Boltzmann.HardSphere.NativeAffineIncidenceScale
public import Boltzmann.HardSphere.NativePositiveOffsetIncidence

/-!
# Actual signed clock-gap incidence in ambient coordinates


Locked arXiv:2408.07818v3, P9.3(2) Case2, printed81, (9.39)--(9.40).
The native incidence map is z = epsilon * eta - (timeF-timeG) * sigma.
The genuine positive-offset measure law and the native affine Jacobian
give the original inverse clock-gap power d-1, the ambient factor 1/norm(z),
and the exact intrinsic sphere height density. The stronger formula keeps
the original sigma in the SAME test using its exact inverse. This is not
an every-prescribed-boundary physical source or an unrestricted Delta law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeClockGapIncidence

open MeasureTheory Set NativeSphereExactHeightLaw ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- The actual signed two-clock residual has the exact native incidence
law. Only the original positive radius, different clocks and measurable
complete test are required; all lower integrals may be infinite. -/
theorem lintegral_clock_gap_eq_ambient {d : ℕ} (hd : 2 ≤ d)
    (n0 : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (he : 0 < epsilon) (different : timeF ≠ timeG)
    {F : CollisionNormal d × Velocity d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ eta : CollisionNormal d,
      (∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
        F (eta, epsilon • (eta : Velocity d) -
          (timeF - timeG) • (sigma : Velocity d))) ∂collisionSphereMeasure d) =
      (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
        ∫⁻ z : Velocity d in {z | epsilon < ‖z‖},
          ENNReal.ofReal (‖z‖⁻¹) *
            ENNReal.ofReal ((1 - (epsilon / ‖z‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
              ∫⁻ theta : Metric.sphere
                  (0 : (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ) 1,
                F (heightChart (outputNormal n0 0 z) (epsilon / ‖z‖) theta, z)
                ∂((volume : Measure
                  (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ).toSphere) := by
  have gapPositive : 0 < |timeF - timeG| := abs_pos.mpr (sub_ne_zero.mpr different)
  have exponent : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
  have coefficient : ENNReal.ofReal ((epsilon / |timeF - timeG|) ^ (d - 1)) =
      (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
        ENNReal.ofReal (epsilon ^ ((d : ℝ) - 1)) := by
    rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos gapPositive _),
      div_eq_mul_inv, mul_comm, ← Real.rpow_natCast epsilon (d - 1), exponent]
  rw [NativeAffineIncidenceScale.lintegral_affine_incidence epsilon timeF timeG he different hF,
    coefficient, mul_assoc,
    NativePositiveOffsetIncidence.lintegral_positive_offset_eq_ambient hd n0 he hF]

/-- The SAME complete normal/original-coordinate/residual test is retained
by the actual inverse sigma = gap^(-1) * (epsilon * eta - z). -/
theorem lintegral_clock_gap_same_joint_test {d : ℕ} (hd : 2 ≤ d)
    (n0 : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (he : 0 < epsilon) (different : timeF ≠ timeG)
    {J : CollisionNormal d × (Velocity d × Velocity d) → ℝ≥0∞}
    (hJ : Measurable J) :
    (∫⁻ eta : CollisionNormal d,
      (∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
        J (eta, ((sigma : Velocity d), epsilon • (eta : Velocity d) -
          (timeF - timeG) • (sigma : Velocity d)))) ∂collisionSphereMeasure d) =
      (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
        ∫⁻ z : Velocity d in {z | epsilon < ‖z‖},
          ENNReal.ofReal (‖z‖⁻¹) *
            ENNReal.ofReal ((1 - (epsilon / ‖z‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
              ∫⁻ theta : Metric.sphere
                  (0 : (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ) 1,
                let eta := heightChart (outputNormal n0 0 z) (epsilon / ‖z‖) theta
                J (eta, ((timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - z), z))
                ∂((volume : Measure
                  (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ).toSphere) := by
  let F : CollisionNormal d × Velocity d → ℝ≥0∞ := fun p =>
    J (p.1, ((timeF - timeG)⁻¹ • (epsilon • (p.1 : Velocity d) - p.2), p.2))
  have hF : Measurable F := hJ.comp (by fun_prop)
  have recovery (eta : CollisionNormal d)
      (sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ) :
      (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) -
        (epsilon • (eta : Velocity d) - (timeF - timeG) • (sigma : Velocity d))) =
        (sigma : Velocity d) := by
    rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr different), one_smul]
  calc
    _ = ∫⁻ eta : CollisionNormal d,
        (∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
          F (eta, epsilon • (eta : Velocity d) -
            (timeF - timeG) • (sigma : Velocity d))) ∂collisionSphereMeasure d := by
      apply lintegral_congr
      intro eta
      apply lintegral_congr
      intro sigma
      dsimp only [F]
      rw [recovery]
    _ = _ := lintegral_clock_gap_eq_ambient hd n0 epsilon timeF timeG he different hF

end

end Boltzmann.HardSphere.NativeClockGapIncidence
