module

public import Boltzmann.Estimates.CollisionGainLossParameterizedDerivative

/-!
# Separate physical gain and loss-frequency difference bounds

Source: locked paper, complete pages 5--7 and 188--189, the separate gain
and loss in equation (1.13) and the characteristic formula (A.6). The
positive collision kernel and full unnormalized sphere are unchanged.

Both densities are specified and measurable. Their pointwise Gaussian
caps supply genuine finite density values and physical collision/frequency
finiteness. Actual product integrability precedes subtraction of their
real integrals. The gain uses its own two-product polarization and exact
collision energy; the frequency uses its linear partner difference.
No termwise bound is inferred from a signed collision-operator estimate.
The pointwise density-difference bound remains explicit generic data.
No spatial regularity, time continuity, reserve, norm, iteration invariant,
or convergence is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.HardSphere MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem real_density_le_of_pointwise_gaussian
    {q : NonnegativePhaseDensity d} {A b : ℝ} (hA : 0 ≤ A)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (z : PhasePoint d) : (q z).toReal ≤ A * Real.exp (-b * ‖z.2‖ ^ 2) := by
  have hR : ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hq : q z ≠ ⊤ := ne_top_of_le_ne_top hR (source z)
  have h := (ENNReal.toReal_le_toReal hq hR).2 (source z)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h

private theorem norm_gainRealIntegrand_sub_le_gaussian
    {q r : NonnegativePhaseDensity d} {A Delta b : ℝ}
    (hA : 0 ≤ A) (hDelta : 0 ≤ Delta)
    (sourceQ : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (sourceR : ∀ z : PhasePoint d,
      r z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (difference : ∀ z : PhasePoint d,
      |(q z).toReal - (r z).toReal| ≤ Delta * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v v₁ : Velocity d) (ω : CollisionNormal d) :
    ‖collisionGainRealIntegrand q x v v₁ ω - collisionGainRealIntegrand r x v v₁ ω‖ ≤
      (2 * A * Delta * Real.exp (-b * ‖v‖ ^ 2)) *
        (collisionKernel v v₁ ω * Real.exp (-b * ‖v₁‖ ^ 2)) := by
  let g : Velocity d → ℝ := fun u => Real.exp (-b * ‖u‖ ^ 2)
  have hpair (u w : Velocity d) :
      |(q (x, u)).toReal * (q (x, w)).toReal -
        (r (x, u)).toReal * (r (x, w)).toReal| ≤ 2 * A * Delta * (g u * g w) := by
    calc
      _ = |((q (x, u)).toReal - (r (x, u)).toReal) * (q (x, w)).toReal +
          (r (x, u)).toReal * ((q (x, w)).toReal - (r (x, w)).toReal)| := by
        congr 1
        ring
      _ ≤ |((q (x, u)).toReal - (r (x, u)).toReal) * (q (x, w)).toReal| +
          |(r (x, u)).toReal * ((q (x, w)).toReal - (r (x, w)).toReal)| := abs_add_le _ _
      _ = |(q (x, u)).toReal - (r (x, u)).toReal| * (q (x, w)).toReal +
          (r (x, u)).toReal * |(q (x, w)).toReal - (r (x, w)).toReal| := by
        rw [abs_mul, abs_mul, ENNReal.abs_toReal, ENNReal.abs_toReal]
      _ ≤ (Delta * g u) * (A * g w) + (A * g u) * (Delta * g w) :=
        add_le_add
          (mul_le_mul (difference (x, u)) (real_density_le_of_pointwise_gaussian hA sourceQ (x, w))
            ENNReal.toReal_nonneg (mul_nonneg hDelta (Real.exp_nonneg _)))
          (mul_le_mul (real_density_le_of_pointwise_gaussian hA sourceR (x, u)) (difference (x, w))
            (abs_nonneg _) (mul_nonneg hA (Real.exp_nonneg _)))
      _ = _ := by ring
  have henergy : g (postVelocity v v₁ ω) * g (postPartnerVelocity v v₁ ω) = g v * g v₁ := by
    dsimp only [g]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [← mul_add, ← mul_add, postCollision_energy v v₁ ω (CollisionNormal.norm_coe ω)]
  calc
    _ = collisionKernel v v₁ ω *
        |(q (x, postVelocity v v₁ ω)).toReal * (q (x, postPartnerVelocity v v₁ ω)).toReal -
          (r (x, postVelocity v v₁ ω)).toReal * (r (x, postPartnerVelocity v v₁ ω)).toReal| := by
      rw [collisionGainRealIntegrand, collisionGainRealIntegrand, Real.norm_eq_abs,
        mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (collisionKernel_nonneg _ _ _)]
    _ ≤ collisionKernel v v₁ ω *
        (2 * A * Delta * (g (postVelocity v v₁ ω) * g (postPartnerVelocity v v₁ ω))) :=
      mul_le_mul_of_nonneg_left (hpair _ _) (collisionKernel_nonneg _ _ _)
    _ = _ := by rw [henergy]; dsimp only [g]; ring

/-- The two physical gains satisfy the exact two-factor comparison.
Physical finiteness and real product L1 are derived separately for each
density before their integrals are subtracted. -/
theorem abs_collisionGain_toReal_sub_le_of_pointwise_gaussian_difference
    {q r : NonnegativePhaseDensity d} {A Delta b : ℝ}
    (hq : Measurable q) (hr : Measurable r) (hb : 0 < b)
    (hA : 0 ≤ A) (hDelta : 0 ≤ Delta)
    (sourceQ : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (sourceR : ∀ z : PhasePoint d,
      r z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (difference : ∀ z : PhasePoint d,
      |(q z).toReal - (r z).toReal| ≤ Delta * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v : Velocity d) :
    |(collisionGain q x v).toReal - (collisionGain r x v).toReal| ≤
      (2 * A * Delta * Real.exp (-b * ‖v‖ ^ 2)) *
        ∫ u : Velocity d × CollisionNormal d,
          collisionKernel v u.1 u.2 * Real.exp (-b * ‖u.1‖ ^ 2)
            ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) := by
  have fq := collisionIntegralsFinite_of_pointwise_gaussian A hb x (fun u => sourceQ (x, u)) v
  have fr := collisionIntegralsFinite_of_pointwise_gaussian A hb x (fun u => sourceR (x, u)) v
  have iq := integrable_collisionGainRealIntegrand hq fq
  have ir := integrable_collisionGainRealIntegrand hr fr
  have eqQ := (collisionGain_toReal_eq_iteratedIntegral hq fq).trans (integral_prod _ iq).symm
  have eqR := (collisionGain_toReal_eq_iteratedIntegral hr fr).trans (integral_prod _ ir).symm
  rw [eqQ, eqR, ← integral_sub iq ir, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ u : Velocity d × CollisionNormal d,
        (2 * A * Delta * Real.exp (-b * ‖v‖ ^ 2)) *
          (collisionKernel v u.1 u.2 * Real.exp (-b * ‖u.1‖ ^ 2))
            ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) :=
      norm_integral_le_of_norm_le ((integrable_collisionKernel_mul_gaussian hb v).const_mul _)
        (Eventually.of_forall fun u => norm_gainRealIntegrand_sub_le_gaussian
          hA hDelta sourceQ sourceR difference x v u.1 u.2)
    _ = _ := integral_const_mul _ _

/-- The frequency has the independent linear partner comparison. Its own
two finite frequency integrals supply L1 before subtraction; no incoming
density factor or aggregate signed collision estimate is involved.
The linear estimate needs no separate sign hypotheses on A or Delta. -/
theorem abs_collisionLossFrequency_toReal_sub_le_of_pointwise_gaussian_difference
    {q r : NonnegativePhaseDensity d} {A Delta b : ℝ}
    (hq : Measurable q) (hr : Measurable r) (hb : 0 < b)
    (sourceQ : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (sourceR : ∀ z : PhasePoint d,
      r z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (difference : ∀ z : PhasePoint d,
      |(q z).toReal - (r z).toReal| ≤ Delta * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v : Velocity d) :
    |(collisionLossFrequency q x v).toReal - (collisionLossFrequency r x v).toReal| ≤
      Delta * ∫ u : Velocity d × CollisionNormal d,
        collisionKernel v u.1 u.2 * Real.exp (-b * ‖u.1‖ ^ 2)
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) := by
  have fq : collisionLossFrequency q x v ≠ ⊤ :=
    ne_top_of_le_ne_top (gaussianCollisionFrequencyMajorant_ne_top A hb v)
      (collisionLossFrequency_le_gaussianMajorant_of_ae_velocity_gaussian x
        (Eventually.of_forall fun u => sourceQ (x, u)) v)
  have fr : collisionLossFrequency r x v ≠ ⊤ :=
    ne_top_of_le_ne_top (gaussianCollisionFrequencyMajorant_ne_top A hb v)
      (collisionLossFrequency_le_gaussianMajorant_of_ae_velocity_gaussian x
        (Eventually.of_forall fun u => sourceR (x, u)) v)
  have iq := integrable_collisionLossFrequencyRealIntegrand hq x v fq
  have ir := integrable_collisionLossFrequencyRealIntegrand hr x v fr
  rw [collisionLossFrequency_toReal_eq_integral_prod hq x v fq,
    collisionLossFrequency_toReal_eq_integral_prod hr x v fr,
    ← integral_sub iq ir, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ u : Velocity d × CollisionNormal d,
        Delta * (collisionKernel v u.1 u.2 * Real.exp (-b * ‖u.1‖ ^ 2))
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) := by
      apply norm_integral_le_of_norm_le ((integrable_collisionKernel_mul_gaussian hb v).const_mul Delta)
      apply Eventually.of_forall
      intro u
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (collisionKernel_nonneg _ _ _)]
      calc
        _ ≤ collisionKernel v u.1 u.2 * (Delta * Real.exp (-b * ‖u.1‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (difference (x, u.1)) (collisionKernel_nonneg _ _ _)
        _ = _ := by ring
    _ = _ := integral_const_mul _ _

end

end Boltzmann.Estimates
