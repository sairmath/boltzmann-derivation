module

public import Boltzmann.Estimates.FixedVelocityLossLocalization
public import Boltzmann.HardSphere.FixedIncomingOutgoingNullPullback
public import Boltzmann.Estimates.CollisionGainFirstFactorLocalization

/-!
# Actual integrated gain localization for every fixed incoming velocity

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the source essential bound and gain estimate (A.7)--(A.10).
The incoming velocity is fixed before the AE-position event. A genuine
spatial translation transports the essential velocity-slice bound, and
the fixed-incoming first-outgoing null-set pullback transfers that bound
to the first outgoing factor. The other outgoing factor stays under the
original ordinary local supremum.

The actual partner and full unnormalized sphere integrals are then bounded
by the proved nested-AE Gaussian integration helper. There is exactly one
factor A and the original dyadic neighborhood sum. The position exceptional
set may depend on the fixed incoming velocity; no uncountable intersection
or restriction of a phase-AE event to a velocity fiber is used.

No density measurability, spatial or velocity regularity, finite norm or
assumed collision-integrability premise is needed. The Euclidean cover,
weight comparison and positive time gap remain explicit. The conclusion
is not an every-position bound or the nonlinear propagation claim (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

/-- Actual integrated gain localization holds for EVERY fixed incoming
velocity and AE position, without any additional representation regularity. -/
theorem forall_velocity_ae_position_maxwellianWeight_mul_collisionGain_characteristic_le_dyadic_of_essSup
    {d : ℕ} (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T A : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    {f : NonnegativePhaseDensity d}
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight betaEarlier z * f z) volume ≤ ENNReal.ofReal A)
    (k : Fin d → ℤ) (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ) →
        maxwellianWeight betaTime (x, v) * collisionGain f (x - r • v) v ≤
          collisionLocalizationMass betaBase d * ENNReal.ofReal A *
            ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
              ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
                ∑' j : {j : Fin d → ℤ //
                  ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
                  bolLocalSup betaEarlier f j.1 := by
  filter_upwards
    [forall_velocity_ae_position_ae_partner_weightedFactor_characteristic_le_of_essSup bound r v]
      with x hxpartner
  intro hx
  have hfirst := Boltzmann.HardSphere.ae_ae_postVelocity_fixedIncoming_of_ae v hxpartner
  let D : ℝ≥0∞ := ENNReal.ofReal A *
    ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup betaEarlier f j.1
  have hmajor : ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
          ∂Boltzmann.HardSphere.collisionSphereMeasure d,
        maxwellianWeight betaTime (x, v) * collisionGainIntegrand f (x - r • v) v v₁ ω ≤
          ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * D := by
    filter_upwards [hfirst] with v₁ hv₁
    filter_upwards [hv₁] with ω hω
    simpa only [D, mul_assoc] using
      maxwellianWeight_mul_collisionGainIntegrand_characteristic_shift_le_dyadic_of_first_outgoing_weight_bound
        hcover hc hr hrT hbetaBase hdecay f k x v v₁ ω hx hω
  have integrated := weighted_lintegral_partnerSphere_le_of_ae_gaussian betaBase
    (fun v₁ ω ↦ collisionGainIntegrand f (x - r • v) v v₁ ω)
    (maxwellianWeight betaTime (x, v)) D ENNReal.ofReal_ne_top hmajor
  simpa only [collisionGain, D, mul_assoc] using integrated

end

end Boltzmann.Estimates
