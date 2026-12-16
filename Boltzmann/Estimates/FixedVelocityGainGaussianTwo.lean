module

public import Boltzmann.HardSphere.FixedIncomingPartnerNullPullback
public import Boltzmann.Estimates.FixedVelocityLossLocalization
public import Boltzmann.Estimates.GaussianCollisionMajorant
public import Boltzmann.Estimates.CollisionWeightFactorization

/-!
# Genuine fixed-velocity Gaussian gain control in dimension two

Source context: the actual source Maxwellian essential bound (1.16),
collision rule (1.14), and complete locked Appendix A, pages 188--189.
The incoming velocity is fixed before the position-AE event. The separately
proved first and second outgoing null-set pullbacks transfer the source
bound to BOTH individual weighted densities. Their product is then bounded
by the actual square of the source amplitude, not conversely factored
from an assumed product bound.

Exact collision weight factorization and the actual full-sphere Gaussian
collision moment give the existing Gaussian majorant and its genuine
finiteness for positive Gaussian weight. No spatial cover, density
measurability, spatial or velocity regularity, finite ordinary Bol norm,
positive time gap, or collision-integrability premise is needed. The shift
is any real number. The second-outgoing geometry, and consequently this
consumer, remain explicitly two-dimensional. No higher-dimensional or
pointwise-position upgrade, time propagation, or (A.5) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Both outgoing weighted factors separately satisfy the source bound
at every fixed incoming velocity in dimension two, at the actual shifted
position and in the partner-then-full-normal integration order. -/
theorem forall_velocity_ae_position_ae_ae_postCollision_weightedFactors_two_of_essSup
    {b A : ℝ} {f : NonnegativePhaseDensity 2}
    (bound : essSup (fun z : Boltzmann.PhasePoint 2 =>
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A)
    (r : ℝ) (v : Boltzmann.Velocity 2) :
    ∀ᵐ x : Boltzmann.Position 2 ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity 2 ∂volume,
        ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal 2
            ∂Boltzmann.HardSphere.collisionSphereMeasure 2,
          bolIntegrand b f (x - r • v, Boltzmann.HardSphere.postVelocity v v₁ ω) ≤
              ENNReal.ofReal A ∧
            bolIntegrand b f (x - r • v, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω) ≤
              ENNReal.ofReal A := by
  filter_upwards
    [forall_velocity_ae_position_ae_partner_weightedFactor_characteristic_le_of_essSup bound r v]
      with x hx
  have hfirst := Boltzmann.HardSphere.ae_ae_postVelocity_fixedIncoming_of_ae v hx
  have hsecond := Boltzmann.HardSphere.ae_ae_postPartnerVelocity_fixedIncoming_two_of_ae v hx
  filter_upwards [hfirst, hsecond] with v₁ hfirst hsecond
  filter_upwards [hfirst, hsecond] with ω hfirst hsecond
  exact ⟨hfirst, hsecond⟩

private theorem collisionGainIntegrand_le_gaussian_of_both_weightedFactors
    {d : ℕ} {b A : ℝ} {f : NonnegativePhaseDensity d}
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d)
    (hfirst : bolIntegrand b f (x, Boltzmann.HardSphere.postVelocity v v₁ ω) ≤ ENNReal.ofReal A)
    (hsecond : bolIntegrand b f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω) ≤ ENNReal.ofReal A) :
    collisionGainIntegrand f x v v₁ ω ≤
      (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
        (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))) := by
  have hidentity := maxwellianWeight_mul_collisionGainIntegrand_eq 0 b f x v v₁ ω
  simp only [maxwellianWeight, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
    one_mul, zero_sub] at hidentity
  have hgaussian : ENNReal.ofReal (Real.exp (-b * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) =
      ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)) := by
    rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [hidentity]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-b * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
        (collisionKernelENNReal v v₁ ω * (ENNReal.ofReal A * ENNReal.ofReal A)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hfirst hsecond))
    _ = _ := by rw [hgaussian]; ring

/-- The actual gain integrand is Gaussian dominated with the source
amplitude squared and unchanged positive kernel, for every fixed velocity. -/
theorem forall_velocity_ae_position_ae_ae_collisionGainIntegrand_le_gaussian_two_of_essSup
    {b A : ℝ} {f : NonnegativePhaseDensity 2}
    (bound : essSup (fun z : Boltzmann.PhasePoint 2 =>
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A)
    (r : ℝ) (v : Boltzmann.Velocity 2) :
    ∀ᵐ x : Boltzmann.Position 2 ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity 2 ∂volume,
        ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal 2
            ∂Boltzmann.HardSphere.collisionSphereMeasure 2,
          collisionGainIntegrand f (x - r • v) v v₁ ω ≤
            (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
              (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))) := by
  filter_upwards
    [forall_velocity_ae_position_ae_ae_postCollision_weightedFactors_two_of_essSup bound r v]
      with x hx
  filter_upwards [hx] with v₁ hv₁
  filter_upwards [hv₁] with ω hω
  exact collisionGainIntegrand_le_gaussian_of_both_weightedFactors
    (x - r • v) v v₁ ω hω.1 hω.2

/-- Integration over the actual partner volume and full sphere gives the
existing Gaussian collision majorant without any assumed integrability. -/
theorem forall_velocity_ae_position_collisionGain_le_gaussianMajorant_two_of_essSup
    {b A : ℝ} {f : NonnegativePhaseDensity 2}
    (bound : essSup (fun z : Boltzmann.PhasePoint 2 =>
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A)
    (r : ℝ) (v : Boltzmann.Velocity 2) :
    ∀ᵐ x : Boltzmann.Position 2 ∂volume,
      collisionGain f (x - r • v) v ≤ gaussianCollisionMajorant A b v := by
  filter_upwards
    [forall_velocity_ae_position_ae_ae_collisionGainIntegrand_le_gaussian_two_of_essSup bound r v]
      with x hx
  unfold collisionGain gaussianCollisionMajorant
  calc
    _ ≤ ∫⁻ v₁ : Boltzmann.Velocity 2,
        ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal 2,
          (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
            (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
          ∂Boltzmann.HardSphere.collisionSphereMeasure 2 ∂volume :=
      lintegral_mono_ae (hx.mono fun _ h => lintegral_mono_ae h)
    _ = _ := by
      simp_rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]

/-- Positive Gaussian weight supplies genuine gain finiteness at every
fixed incoming velocity and almost every position in dimension two. -/
theorem forall_velocity_ae_position_collisionGain_ne_top_two_of_essSup
    {b A : ℝ} {f : NonnegativePhaseDensity 2} (hb : 0 < b)
    (bound : essSup (fun z : Boltzmann.PhasePoint 2 =>
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A)
    (r : ℝ) (v : Boltzmann.Velocity 2) :
    ∀ᵐ x : Boltzmann.Position 2 ∂volume, collisionGain f (x - r • v) v ≠ ⊤ :=
  (forall_velocity_ae_position_collisionGain_le_gaussianMajorant_two_of_essSup bound r v).mono
    (fun _ hx => ne_top_of_le_ne_top (gaussianCollisionMajorant_ne_top A hb v) hx)

end

end Boltzmann.Kinetic
