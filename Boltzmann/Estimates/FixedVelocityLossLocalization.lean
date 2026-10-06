module

public import Boltzmann.Estimates.CollisionProductLocalization
public import Boltzmann.Estimates.CollisionLocalizationIntegral
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Loss localization for every fixed incoming velocity

Source: locked arXiv:2408.07818v3, complete pages 5--7 and 188--189,
the source essential bound and loss contribution to (A.7)--(A.10).
The incoming velocity is fixed BEFORE any AE statement and stays universal.
Only the partner velocity uses the essential bound; the incoming factor
is controlled by the original ordinary local supremum.

An actual measure-preserving spatial translation transports the good
position event separately for each fixed incoming velocity. This is not
restriction of a phase AE event to a velocity fiber. The bound is then
integrated over partner velocity and the full unnormalized sphere.
No velocity or spatial regularity, density measurability, desired finite
norm, or assumed collision-integrability premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The essential phase bound controls the incoming PARTNER factor at AE
position/partner for EVERY fixed incoming velocity after the actual shift. -/
theorem forall_velocity_ae_position_ae_partner_weightedFactor_characteristic_le_of_essSup
    {d : ℕ} {b A : ℝ} {f : NonnegativePhaseDensity d}
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A)
    (r : ℝ) (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        bolIntegrand b f (x - r • v, v₁) ≤ ENNReal.ofReal A := by
  have hphase : ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      bolIntegrand b f z ≤ ENNReal.ofReal A :=
    (ENNReal.ae_le_essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z)).mono (fun _ hz ↦ hz.trans bound)
  rw [Boltzmann.phasePoint_volume_eq_prod] at hphase
  have hposition := Measure.ae_ae_of_ae_prod hphase
  have shifted := (measurePreserving_add_right
    (volume : Measure (Boltzmann.Position d)) (-(r • v))).quasiMeasurePreserving.ae hposition
  simpa only [← sub_eq_add_neg] using shifted

end

end Boltzmann.Kinetic

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

/-- Actual integrated loss localization retains EVERY incoming velocity,
with only an AE-position exceptional set (which may depend on that velocity).
Its actual finite outer weight does not require a finite collision integral. -/
theorem forall_velocity_ae_position_maxwellianWeight_mul_collisionLoss_characteristic_le_dyadic_of_essSup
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
        maxwellianWeight betaTime (x, v) * collisionLoss f (x - r • v) v ≤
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
  let D : ℝ≥0∞ := ENNReal.ofReal A *
    ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup betaEarlier f j.1
  have hmajor : ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
          ∂Boltzmann.HardSphere.collisionSphereMeasure d,
        maxwellianWeight betaTime (x, v) * collisionLossIntegrand f (x - r • v) v v₁ ω ≤
          ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * D := by
    filter_upwards [hxpartner] with v₁ hv₁
    apply Filter.Eventually.of_forall
    intro ω
    simpa only [D, mul_assoc] using
      maxwellianWeight_mul_collisionLossIntegrand_characteristic_shift_le_dyadic_of_partner_weight_bound
        hcover hc hr hrT hbetaBase hdecay f k x v v₁ ω hx hv₁
  have integrated := weighted_lintegral_partnerSphere_le_of_ae_gaussian betaBase
    (fun v₁ ω ↦ collisionLossIntegrand f (x - r • v) v v₁ ω)
    (maxwellianWeight betaTime (x, v)) D ENNReal.ofReal_ne_top hmajor
  simpa only [collisionLoss, D, mul_assoc] using integrated

end

end Boltzmann.Estimates
