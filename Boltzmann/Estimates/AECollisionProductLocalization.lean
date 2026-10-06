module

public import Boltzmann.Estimates.AEWeightedCollisionTransport
public import Boltzmann.Estimates.CollisionProductLocalization

/-!
# Actual gain and loss localization from the essential weighted bound

Source: complete printed pages 188--189 of locked arXiv:2408.07818v3,
the weighted collision factors and localization steps (A.7)--(A.10).
The individual partner bounds are transported through the genuine
measure-preserving characteristic shear before the proved pointwise
gain and loss localizers are applied.

For a fixed lattice center, both conclusions retain the exact AE order:
phase point, partner velocity, then the full unnormalized collision sphere.
The local Euclidean ball condition is inside this AE statement. The single
partner premise has been removed using measurability and the actual
essential weighted bound, without extracting factors from an A-squared
product or specializing a phase null set to an arbitrary characteristic.

No pointwise upgrade, finite Bol-norm, time integrability, or continuity is
assumed or derived. The Euclidean covering premise and the weight ordering,
decrease rate and positive time gap remain explicit. This is not (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Actual gain localization at its genuine AE scope, with the individual
post-collision partner bound proved from the essential bound after transport. -/
theorem ae_ae_ae_maxwellianWeight_mul_collisionGainIntegrand_characteristic_shift_le_dyadic_of_essSup
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T A : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (bound : essSup (fun z : Boltzmann.PhasePoint d =>
      maxwellianWeight betaEarlier z * f z) volume ≤ ENNReal.ofReal A)
    (k : Fin d → ℤ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
            ∂Boltzmann.HardSphere.collisionSphereMeasure d,
          ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ) →
            maxwellianWeight betaTime z *
              collisionGainIntegrand f (z.1 - r • z.2) z.2 v₁ ω ≤
                ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A *
                  ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
                    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
                      ∑' j : {j : Fin d → ℤ //
                        ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
                        bolLocalSup betaEarlier f j.1 := by
  filter_upwards [ae_phase_ae_ae_postCollision_weightedFactors_characteristic_le_of_essSup
    hf bound r] with z hz
  filter_upwards [hz] with v₁ hv₁
  filter_upwards [hv₁] with ω hω
  intro hx
  exact maxwellianWeight_mul_collisionGainIntegrand_characteristic_shift_le_dyadic_of_partner_weight_bound
    hcover hc hr hrT hbetaBase hdecay f k z.1 z.2 v₁ ω hx hω.2

/-- Actual loss localization in the same AE integration order, using the
transported individual incoming partner bound rather than a gain identity. -/
theorem ae_ae_ae_maxwellianWeight_mul_collisionLossIntegrand_characteristic_shift_le_dyadic_of_essSup
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T A : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (bound : essSup (fun z : Boltzmann.PhasePoint d =>
      maxwellianWeight betaEarlier z * f z) volume ≤ ENNReal.ofReal A)
    (k : Fin d → ℤ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
            ∂Boltzmann.HardSphere.collisionSphereMeasure d,
          ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ) →
            maxwellianWeight betaTime z *
              collisionLossIntegrand f (z.1 - r • z.2) z.2 v₁ ω ≤
                ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A *
                  ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
                    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
                      ∑' j : {j : Fin d → ℤ //
                        ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
                        bolLocalSup betaEarlier f j.1 := by
  filter_upwards [ae_phase_ae_ae_incoming_weightedFactors_characteristic_le_of_essSup
    hf bound r] with z hz
  filter_upwards [hz] with v₁ hv₁
  filter_upwards [hv₁] with ω hω
  intro hx
  exact maxwellianWeight_mul_collisionLossIntegrand_characteristic_shift_le_dyadic_of_partner_weight_bound
    hcover hc hr hrT hbetaBase hdecay f k z.1 z.2 v₁ ω hx hω.2

end

end Boltzmann.Estimates
