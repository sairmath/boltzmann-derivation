module

public import Boltzmann.HardSphere.PositiveFluxPolarWeight
public import Boltzmann.HardSphere.FixedNormalPositiveFlux
public import Boltzmann.HardSphere.NativePerpendicularProfile
public import Boltzmann.HardSphere.ActualOutputNormal
public import Boltzmann.HardSphere.Collision

/-!
# The actual positive-flux first-output velocity disintegration



Locked arXiv:2408.07818v3, (9.31)--(9.32), printed page 80. For every
fixed incoming velocity, the actual positive collision flux, native
partner volume and unnormalized sphere measure have the exact original
first-output density and intrinsic perpendicular integral. The whole
measurable nonnegative test retains the original normal, partner velocity,
and first outgoing velocity, and may take the value infinity.

Measurability of the varying perpendicular profile is proved, not assumed.
The output direction is totalized at the incoming velocity only; no
pointwise conditional-law claim at that exceptional output is made. This
is a whole-joint-test identity, not an inference from ambient null pullback
or support. It does not yet compose both original opposed C/C atoms or
justify the remaining profile/time limit exchanges in the full Case 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ActualPositiveFluxOutput

open MeasureTheory Set NativePerpendicularProfile ActualOutputNormal
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The actual collision flux and first outgoing velocity give the literal
native output/perpendicular disintegration for the SAME entire test. -/
theorem lintegral_actual_positive_flux_output {d : ℕ} (dimension : 2 ≤ d)
    (v : Velocity d) (omega0 : CollisionNormal d)
    {J : CollisionNormal d × Velocity d × Velocity d → ℝ≥0∞}
    (measurableJ : Measurable J) :
    (∫⁻ omega : CollisionNormal d, ∫⁻ u : Velocity d,
      ENNReal.ofReal (max (-collisionCoefficient v u (omega : Velocity d)) 0) *
        J (omega, u, postVelocity v u (omega : Velocity d))
      ∂(volume : Measure (Velocity d))
      ∂collisionSphereMeasure d) =
    ∫⁻ y : Velocity d, ENNReal.ofReal (‖y - v‖ ^ (-((d : ℝ) - 2))) *
      nativePerpendicularProfile J (outputNormal omega0 v y) y := by
  let profile : Velocity d → ℝ≥0∞ :=
    fun y => nativePerpendicularProfile J (outputNormal omega0 v y) y
  have measurableProfile : Measurable profile := by
    change Measurable ((fun p : CollisionNormal d × Velocity d =>
      nativePerpendicularProfile J p.1 p.2) ∘
        (fun y : Velocity d => (outputNormal omega0 v y, y)))
    apply Measurable.comp
    · exact measurable_nativePerpendicularProfile measurableJ
    · exact (measurable_outputNormal omega0 v).prodMk measurable_id
  have coefficient (u : Velocity d) (omega : CollisionNormal d) :
      -collisionCoefficient v u (omega : Velocity d) =
        inner ℝ (u - v) (omega : Velocity d) := by
    simp only [collisionCoefficient, inner_sub_left]
    ring
  have outgoing (u : Velocity d) (omega : CollisionNormal d) :
      postVelocity v u (omega : Velocity d) =
        v + inner ℝ (u - v) (omega : Velocity d) • (omega : Velocity d) := by
    rw [postVelocity, collisionCoefficient, ← neg_sub u v, inner_neg_left,
      neg_smul, sub_neg_eq_add]
  calc
    _ = ∫⁻ omega : CollisionNormal d, ∫⁻ r : Ioi (0 : ℝ),
        ENNReal.ofReal r.1 *
          nativePerpendicularProfile J omega (v + r.1 • (omega : Velocity d))
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))
        ∂collisionSphereMeasure d := by
      apply lintegral_congr
      intro omega
      have fixed := FixedNormalPositiveFlux.lintegral_fixed_normal_positive_flux
        v omega (measurableJ.comp (show Measurable
          (fun p : Velocity d × Velocity d => (omega, p.1, p.2)) by fun_prop))
      simpa only [Function.comp_def, coefficient, outgoing, nativePerpendicularProfile] using fixed
    _ = ∫⁻ omega : CollisionNormal d, ∫⁻ r : Ioi (0 : ℝ),
        ENNReal.ofReal r.1 * profile (v + r.1 • (omega : Velocity d))
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))
        ∂collisionSphereMeasure d := by
      apply lintegral_congr
      intro omega
      apply lintegral_congr
      intro r
      simp only [profile, outputNormal_add_pos_smul omega0 omega v r.2]
    _ = _ := PositiveFluxPolarWeight.lintegral_positive_radial_flux
      dimension v measurableProfile

end

end Boltzmann.HardSphere.ActualPositiveFluxOutput
