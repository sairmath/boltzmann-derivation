module

public import Boltzmann.Estimates.FixedVelocityGainLocalization

/-!
# Actual real collision localization for every fixed incoming velocity

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the source essential bound and the estimate following (A.7)--(A.10).
The genuine gain and loss estimates hold for every fixed incoming velocity
and almost every position. Their sum bounds the absolute value of the actual
finite gain-minus-loss collision operator, with exactly the factor two.

The actual local collision-finiteness certificate is quantified inside the
position event, at the shifted phase point. No global finiteness, density
measurability, spatial or velocity regularity, or finite desired norm is
assumed. The exceptional position set may depend on the incoming velocity.
No uncountable intersection or upgrade to every position is asserted.

The full unnormalized sphere, partner Gaussian mass, single factor A,
positive-gap coefficient and original nearby dyadic local-supremum sum
remain unchanged. This is not the nonlinear propagation estimate (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem ofReal_abs_collisionOperator_le_gain_add_loss
    (f : NonnegativePhaseDensity d) (x : Boltzmann.Position d)
    (v : Boltzmann.Velocity d) (finite : CollisionIntegralsFinite f x v) :
    ENNReal.ofReal |collisionOperator f x v finite| ≤
      collisionGain f x v + collisionLoss f x v := by
  have habs : |(collisionGain f x v).toReal - (collisionLoss f x v).toReal| ≤
      (collisionGain f x v).toReal + (collisionLoss f x v).toReal := by
    simpa only [sub_zero, zero_sub, abs_neg, ENNReal.abs_toReal] using
      abs_sub_le (collisionGain f x v).toReal 0 (collisionLoss f x v).toReal
  calc
    _ ≤ ENNReal.ofReal ((collisionGain f x v).toReal + (collisionLoss f x v).toReal) :=
      ENNReal.ofReal_le_ofReal habs
    _ = _ := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal finite.gain_ne_top, ENNReal.ofReal_toReal finite.loss_ne_top]

/-- The actual real collision operator satisfies the factor-two bound for
every fixed incoming velocity and AE position, wherever the actual local
finiteness certificate is supplied. No representation regularity is needed. -/
theorem forall_velocity_ae_position_maxwellianWeight_mul_ofReal_abs_collisionOperator_characteristic_le_dyadic_of_essSup
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T A : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    {f : NonnegativePhaseDensity d}
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight betaEarlier z * f z) volume ≤ ENNReal.ofReal A)
    (k : Fin d → ℤ) (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ) →
        ∀ finite : CollisionIntegralsFinite f (x - r • v) v,
          maxwellianWeight betaTime (x, v) *
            ENNReal.ofReal |collisionOperator f (x - r • v) v finite| ≤
              2 * collisionLocalizationMass betaBase d * ENNReal.ofReal A *
                ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
                  ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
                    ∑' j : {j : Fin d → ℤ //
                      ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
                      bolLocalSup betaEarlier f j.1 := by
  filter_upwards
    [forall_velocity_ae_position_maxwellianWeight_mul_collisionGain_characteristic_le_dyadic_of_essSup
      hcover hc hr hrT hbetaBase hdecay bound k v,
     forall_velocity_ae_position_maxwellianWeight_mul_collisionLoss_characteristic_le_dyadic_of_essSup
      hcover hc hr hrT hbetaBase hdecay bound k v] with x hgain hloss
  intro hx finite
  let D : ℝ≥0∞ := collisionLocalizationMass betaBase d * ENNReal.ofReal A *
    ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup betaEarlier f j.1
  calc
    _ ≤ maxwellianWeight betaTime (x, v) *
        (collisionGain f (x - r • v) v + collisionLoss f (x - r • v) v) :=
      mul_le_mul' le_rfl (ofReal_abs_collisionOperator_le_gain_add_loss f _ _ finite)
    _ = maxwellianWeight betaTime (x, v) * collisionGain f (x - r • v) v +
        maxwellianWeight betaTime (x, v) * collisionLoss f (x - r • v) v := mul_add _ _ _
    _ ≤ D + D := add_le_add (hgain hx) (hloss hx)
    _ = _ := by
      dsimp [D]
      ring

end

end Boltzmann.Estimates
