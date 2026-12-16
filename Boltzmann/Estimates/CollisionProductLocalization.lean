module

public import Boltzmann.Estimates.CollisionWeightFactorization
public import Boltzmann.Estimates.BolCollisionLocalization

/-!
# Actual gain and loss localization with one explicit partner bound

Source: complete printed pages 188--189 of locked arXiv:2408.07818v3,
the weighted factorization and localization steps (A.7)--(A.10).
The gain and loss conclusions concern the actual positive-kernel
integrands at the characteristic position. Energy conservation enters
through the exact gain factorization, not through a product estimate.

Each theorem assumes exactly one weighted partner-density bound at its
displayed phase point. This is an explicit pointwise premise, not an
all-phase conclusion extracted from an essential supremum. The remaining
weighted density is controlled by the proved one-density localizer.
There is one factor A, not A squared, and no division by a density.

The literal Euclidean unit-ball covering premise, positive time gap, weight
ordering and decrease rate are explicit. No finite Bol-norm, continuity,
AE-to-pointwise upgrade, complete collision bound, or (A.5) is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem weighted_collision_product_le_oneDensity
    {betaBase betaTime betaEarlier c r A : ℝ}
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    (v v₁ : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d)
    (D P : ℝ≥0∞) (partner_weight_bound : P ≤ ENNReal.ofReal A) :
    ENNReal.ofReal (Real.exp (-betaTime * ‖v₁‖ ^ 2)) *
      (ENNReal.ofReal (Real.exp ((betaTime - betaEarlier) *
        (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) * (collisionKernelENNReal v v₁ ω * (D * P))) ≤
      ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A *
        (ENNReal.ofReal (collisionKernel v v₁ ω *
          Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) * D) := by
  have hpartnerGaussian : ENNReal.ofReal (Real.exp (-betaTime * ‖v₁‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hbetaBase (sq_nonneg ‖v₁‖)]
  have henergyGaussian :
      ENNReal.ofReal (Real.exp ((betaTime - betaEarlier) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) ≤
        ENNReal.ofReal (Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hdecay (by positivity)
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
        (ENNReal.ofReal (Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
          (collisionKernelENNReal v v₁ ω * (D * ENNReal.ofReal A))) :=
      mul_le_mul' hpartnerGaussian
        (mul_le_mul' henergyGaussian (mul_le_mul' le_rfl (mul_le_mul' le_rfl partner_weight_bound)))
    _ = _ := by
      rw [ENNReal.ofReal_mul (collisionKernel_nonneg v v₁ ω)]
      unfold collisionKernelENNReal
      ring

/-- Actual gain localization with one explicit bound on the actual
post-collision partner factor at the shifted position. -/
theorem maxwellianWeight_mul_collisionGainIntegrand_characteristic_shift_le_dyadic_of_partner_weight_bound
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T A : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    (f : NonnegativePhaseDensity d) (k : Fin d → ℤ)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d)
    (hx : ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ))
    (partner_weight_bound : bolIntegrand betaEarlier f
      (x - r • v, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω) ≤ ENNReal.ofReal A) :
    maxwellianWeight betaTime (x, v) * collisionGainIntegrand f (x - r • v) v v₁ ω ≤
      ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A *
        ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
            ∑' j : {j : Fin d → ℤ //
              ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
              bolLocalSup betaEarlier f j.1 := by
  change maxwellianWeight betaTime (x - r • v, v) *
    collisionGainIntegrand f (x - r • v) v v₁ ω ≤ _
  rw [maxwellianWeight_mul_collisionGainIntegrand_eq betaTime betaEarlier]
  have hfactor := weighted_collision_product_le_oneDensity hbetaBase hdecay v v₁ ω
    (bolIntegrand betaEarlier f (x - r • v, Boltzmann.HardSphere.postVelocity v v₁ ω))
    (bolIntegrand betaEarlier f (x - r • v, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω))
    partner_weight_bound
  have hlocal := collisionKernel_mul_bolIntegrand_characteristic_shift_le_dyadic
    hcover (beta := betaEarlier) hc hr hrT f k x v v₁
      (Boltzmann.HardSphere.postVelocity v v₁ ω) ω hx
  simpa only [mul_assoc] using hfactor.trans (mul_le_mul' le_rfl hlocal)

/-- Actual loss localization with one explicit bound on the incoming
partner factor at the shifted position. This is separate from gain. -/
theorem maxwellianWeight_mul_collisionLossIntegrand_characteristic_shift_le_dyadic_of_partner_weight_bound
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T A : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    (f : NonnegativePhaseDensity d) (k : Fin d → ℤ)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d)
    (hx : ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ))
    (partner_weight_bound : bolIntegrand betaEarlier f (x - r • v, v₁) ≤ ENNReal.ofReal A) :
    maxwellianWeight betaTime (x, v) * collisionLossIntegrand f (x - r • v) v v₁ ω ≤
      ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A *
        ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
            ∑' j : {j : Fin d → ℤ //
              ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
              bolLocalSup betaEarlier f j.1 := by
  change maxwellianWeight betaTime (x - r • v, v) *
    collisionLossIntegrand f (x - r • v) v v₁ ω ≤ _
  rw [maxwellianWeight_mul_collisionLossIntegrand_eq betaTime betaEarlier]
  have hfactor := weighted_collision_product_le_oneDensity hbetaBase hdecay v v₁ ω
    (bolIntegrand betaEarlier f (x - r • v, v))
    (bolIntegrand betaEarlier f (x - r • v, v₁)) partner_weight_bound
  have hlocal := collisionKernel_mul_bolIntegrand_characteristic_shift_le_dyadic
    hcover (beta := betaEarlier) hc hr hrT f k x v v₁ v ω hx
  simpa only [mul_assoc] using hfactor.trans (mul_le_mul' le_rfl hlocal)

end

end Boltzmann.Estimates
