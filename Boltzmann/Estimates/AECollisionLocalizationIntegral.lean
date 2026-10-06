module

public import Boltzmann.Estimates.AECollisionProductLocalization
public import Boltzmann.Estimates.CollisionLocalizationIntegral

/-!
# Actual collision gain and loss localization after partner integration

Source: locked arXiv:2408.07818v3, complete Appendix A, printed pages
188--189, the partner Gaussian integration in (A.7)--(A.10). The genuine
characteristic AE integrand bounds are integrated over partner velocity
and the actual unnormalized full collision sphere. The outer Maxwellian
weight is finite, but the collision integral and localization sum may be
infinite. There is no integrability or finite Bol-norm premise.

For each fixed lattice center, the literal Euclidean unit-ball condition
remains inside the AE phase statement. The same one-factor essential
bound, positive time gap, weight ordering and explicit Euclidean covering
premise are retained. No pointwise upgrade or assertion of (A.5) is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Integrating the genuine AE gain majorant preserves the exact dyadic
neighborhood sum and the full-sphere Gaussian coefficient. -/
theorem ae_maxwellianWeight_mul_collisionGain_characteristic_shift_le_dyadic_of_essSup
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T A : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight betaEarlier z * f z) volume ≤ ENNReal.ofReal A)
    (k : Fin d → ℤ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ) →
        maxwellianWeight betaTime z * collisionGain f (z.1 - r • z.2) z.2 ≤
          collisionLocalizationMass betaBase d * ENNReal.ofReal A *
            ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
              ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
                ∑' j : {j : Fin d → ℤ //
                  ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
                  bolLocalSup betaEarlier f j.1 := by
  filter_upwards
    [ae_ae_ae_maxwellianWeight_mul_collisionGainIntegrand_characteristic_shift_le_dyadic_of_essSup
      hcover hc hr hrT hbetaBase hdecay hf bound k] with z hz
  intro hx
  let D : ℝ≥0∞ := ENNReal.ofReal A *
    ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup betaEarlier f j.1
  have hw : maxwellianWeight betaTime z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmajor : ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
          ∂Boltzmann.HardSphere.collisionSphereMeasure d,
        maxwellianWeight betaTime z *
          collisionGainIntegrand f (z.1 - r • z.2) z.2 v₁ ω ≤
            ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * D := by
    filter_upwards [hz] with v₁ hv₁
    filter_upwards [hv₁] with ω hω
    simpa only [D, mul_assoc] using hω hx
  have integrated := weighted_lintegral_partnerSphere_le_of_ae_gaussian betaBase
    (fun v₁ ω ↦ collisionGainIntegrand f (z.1 - r • z.2) z.2 v₁ ω)
    (maxwellianWeight betaTime z) D hw hmajor
  simpa only [collisionGain, D, mul_assoc] using integrated

/-- The same actual partner/full-sphere integration applies directly to
loss, retaining its separate AE majorant and the single factor `A`. -/
theorem ae_maxwellianWeight_mul_collisionLoss_characteristic_shift_le_dyadic_of_essSup
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T A : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight betaEarlier z * f z) volume ≤ ENNReal.ofReal A)
    (k : Fin d → ℤ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ) →
        maxwellianWeight betaTime z * collisionLoss f (z.1 - r • z.2) z.2 ≤
          collisionLocalizationMass betaBase d * ENNReal.ofReal A *
            ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
              ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
                ∑' j : {j : Fin d → ℤ //
                  ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
                  bolLocalSup betaEarlier f j.1 := by
  filter_upwards
    [ae_ae_ae_maxwellianWeight_mul_collisionLossIntegrand_characteristic_shift_le_dyadic_of_essSup
      hcover hc hr hrT hbetaBase hdecay hf bound k] with z hz
  intro hx
  let D : ℝ≥0∞ := ENNReal.ofReal A *
    ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup betaEarlier f j.1
  have hw : maxwellianWeight betaTime z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmajor : ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
          ∂Boltzmann.HardSphere.collisionSphereMeasure d,
        maxwellianWeight betaTime z *
          collisionLossIntegrand f (z.1 - r • z.2) z.2 v₁ ω ≤
            ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * D := by
    filter_upwards [hz] with v₁ hv₁
    filter_upwards [hv₁] with ω hω
    simpa only [D, mul_assoc] using hω hx
  have integrated := weighted_lintegral_partnerSphere_le_of_ae_gaussian betaBase
    (fun v₁ ω ↦ collisionLossIntegrand f (z.1 - r • z.2) z.2 v₁ ω)
    (maxwellianWeight betaTime z) D hw hmajor
  simpa only [collisionLoss, D, mul_assoc] using integrated

end

end Boltzmann.Estimates
