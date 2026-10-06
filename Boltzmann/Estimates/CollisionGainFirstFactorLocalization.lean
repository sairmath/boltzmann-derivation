module

public import Boltzmann.Estimates.CollisionWeightFactorization
public import Boltzmann.Estimates.BolCollisionLocalization

/-!
# Actual gain localization with the first outgoing factor bounded

Source: locked arXiv:2408.07818v3, complete printed pages 188--189,
the two outgoing factors in (A.7)--(A.10). The FIRST outgoing weighted
density has an explicit pointwise bound; the second outgoing density is
localized by the existing arbitrary-velocity one-density estimate.

This is the algebraic companion of a possible fixed-incoming-velocity
null-set pullback route. It neither assumes nor proves that pullback.
The incoming positive kernel, partner Gaussian, weight difference, one
factor A, actual characteristic point and exact nearby-cell sum are kept.
There is no change of collision variables or division by a density.
All identities and inequalities retain extended values. No AE bound is
promoted to pointwise, no velocity regularity is assumed, and neither
finite Bol norm nor (A.5) is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The actual weighted gain integrand is localized with one bound on its
FIRST outgoing density, while the actual partner outgoing density remains
under the original local supremum. The first-factor premise is explicit. -/
theorem maxwellianWeight_mul_collisionGainIntegrand_characteristic_shift_le_dyadic_of_first_outgoing_weight_bound
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T A : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    (f : NonnegativePhaseDensity d) (k : Fin d → ℤ)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d)
    (hx : ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ))
    (first_outgoing_weight_bound : bolIntegrand betaEarlier f
      (x - r • v, Boltzmann.HardSphere.postVelocity v v₁ ω) ≤ ENNReal.ofReal A) :
    maxwellianWeight betaTime (x, v) * collisionGainIntegrand f (x - r • v) v v₁ ω ≤
      ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A *
        ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
          ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
            ∑' j : {j : Fin d → ℤ //
              ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
              bolLocalSup betaEarlier f j.1 := by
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
  have hlocal := collisionKernel_mul_bolIntegrand_characteristic_shift_le_dyadic
    hcover (beta := betaEarlier) hc hr hrT f k x v v₁
      (Boltzmann.HardSphere.postPartnerVelocity v v₁ ω) ω hx
  change maxwellianWeight betaTime (x - r • v, v) *
    collisionGainIntegrand f (x - r • v) v v₁ ω ≤ _
  rw [maxwellianWeight_mul_collisionGainIntegrand_eq betaTime betaEarlier]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
        (ENNReal.ofReal (Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
          (collisionKernelENNReal v v₁ ω * (ENNReal.ofReal A *
            bolIntegrand betaEarlier f
              (x - r • v, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)))) :=
      mul_le_mul' hpartnerGaussian
        (mul_le_mul' henergyGaussian
          (mul_le_mul' le_rfl (mul_le_mul' first_outgoing_weight_bound le_rfl)))
    _ = (ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A) *
        (ENNReal.ofReal (collisionKernel v v₁ ω *
          Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
            bolIntegrand betaEarlier f
              (x - r • v, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)) := by
      rw [ENNReal.ofReal_mul (collisionKernel_nonneg v v₁ ω)]
      unfold collisionKernelENNReal
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul'
        (le_rfl : ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A ≤
          ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A) hlocal

end

end Boltzmann.Estimates
