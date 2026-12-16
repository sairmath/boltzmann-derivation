module

public import Boltzmann.Estimates.AECollisionLocalizationIntegral

/-!
# Absolute real collision-operator localization at its actual AE scope

Source: complete printed pages 188--189 of locked arXiv:2408.07818v3,
the weighted collision estimate following (A.7)--(A.10). The actual real
collision operator is the finite gain-minus-loss difference. Its absolute
value is bounded by the sum of the two actual nonnegative collision
integrals, giving exactly the displayed factor two.

The partner Gaussian mass, full unnormalized sphere mass, single factor A,
positive-gap coefficient and exact nearby dyadic local-supremum sum are
unchanged. The collision-finiteness certificate is quantified locally at
the shifted phase point; no global finiteness or desired Bol-norm bound
is assumed. An existing solution may supply this actual domain certificate.

This remains an AE-phase inequality with the literal local-ball condition
inside that event. No pointwise upgrade, time measurability, continuity,
or full Appendix-A density estimate (A.5) is asserted.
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

/-- The actual weighted absolute real collision operator has the exact
factor-two localization bound wherever its genuine finiteness certificate
is supplied. The essential bound is used only at the proved AE scope. -/
theorem ae_maxwellianWeight_mul_ofReal_abs_collisionOperator_characteristic_shift_le_dyadic_of_essSup
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T A : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (bound : essSup (fun z : Boltzmann.PhasePoint d =>
      maxwellianWeight betaEarlier z * f z) volume ≤ ENNReal.ofReal A)
    (k : Fin d → ℤ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ‖z.1 - latticePosition k‖ ≤ Real.sqrt (d : ℝ) →
        ∀ finite : CollisionIntegralsFinite f (z.1 - r • z.2) z.2,
          maxwellianWeight betaTime z *
            ENNReal.ofReal |collisionOperator f (z.1 - r • z.2) z.2 finite| ≤
              2 * collisionLocalizationMass betaBase d * ENNReal.ofReal A *
                ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
                  ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
                    ∑' j : {j : Fin d → ℤ //
                      ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
                      bolLocalSup betaEarlier f j.1 := by
  filter_upwards
    [ae_maxwellianWeight_mul_collisionGain_characteristic_shift_le_dyadic_of_essSup
      hcover hc hr hrT hbetaBase hdecay hf bound k,
     ae_maxwellianWeight_mul_collisionLoss_characteristic_shift_le_dyadic_of_essSup
      hcover hc hr hrT hbetaBase hdecay hf bound k] with z hgain hloss
  intro hx finite
  let D : ℝ≥0∞ := collisionLocalizationMass betaBase d * ENNReal.ofReal A *
    ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          bolLocalSup betaEarlier f j.1
  calc
    _ ≤ maxwellianWeight betaTime z *
        (collisionGain f (z.1 - r • z.2) z.2 + collisionLoss f (z.1 - r • z.2) z.2) :=
      mul_le_mul' le_rfl (ofReal_abs_collisionOperator_le_gain_add_loss f _ _ finite)
    _ = maxwellianWeight betaTime z * collisionGain f (z.1 - r • z.2) z.2 +
        maxwellianWeight betaTime z * collisionLoss f (z.1 - r • z.2) z.2 := mul_add _ _ _
    _ ≤ D + D := add_le_add (hgain hx) (hloss hx)
    _ = _ := by
      dsimp [D]
      ring

end

end Boltzmann.Estimates
