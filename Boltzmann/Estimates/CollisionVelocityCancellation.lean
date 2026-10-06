module

public import Boltzmann.Estimates.GaussianCollisionMajorantIntegrable
public import Boltzmann.Estimates.CollisionGaussianAE
public import Boltzmann.HardSphere.CollisionExchange

/-!
# Collision velocity integrability and cancellation from the essential bound

Source: Definition 1.4, equations (1.13)--(1.16), and the Duhamel formula
(A.6), locked-paper pages 5--7 and 188--189. The phase essential bound is
disintegrated into almost every position and almost every velocity. No
pointwise-in-position bound or whole-space integrability is inferred.

The original real collision operator retains its everywhere finiteness
certificates. Whole-phase cancellation retains the separate whole-phase
integrability needed by Fubini. The Gaussian velocity bound alone does not
control integration over the unbounded position space.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {f : NonnegativePhaseDensity d} {A b : ℝ}

/-- Both original collision terms are genuinely velocity-integrable at
almost every position; no exceptional position is made pointwise good. -/
theorem ae_integrable_collisionGainLoss_velocity_of_essSup
    (hf : Measurable f) (hb : 0 < b)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      Integrable (fun v : Boltzmann.Velocity d ↦ (collisionGain f x v).toReal) volume ∧
      Integrable (fun v : Boltzmann.Velocity d ↦ (collisionLoss f x v).toReal) volume := by
  have hmajorant := integrable_gaussianCollisionMajorant_toReal (d := d) A hb
  have hbound := ae_collisionGainLoss_le_gaussianMajorant_of_essSup hf bound
  rw [Boltzmann.phasePoint_volume_eq_prod] at hbound
  filter_upwards [Measure.ae_ae_of_ae_prod hbound] with x hx
  constructor
  · apply hmajorant.mono_nonneg
      (Boltzmann.HardSphere.measurable_collisionGain_marginal hf x).ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    filter_upwards [hx] with v hv
    exact ENNReal.toReal_mono (gaussianCollisionMajorant_ne_top A hb v) hv.1
  · apply hmajorant.mono_nonneg
      (Boltzmann.HardSphere.measurable_collisionLoss_marginal hf x).ennreal_toReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    filter_upwards [hx] with v hv
    exact ENNReal.toReal_mono (gaussianCollisionMajorant_ne_top A hb v) hv.2

/-- Actual collision differences are velocity-integrable at almost every
position, using the supplied certificates solely to name the operator. -/
theorem ae_integrable_collisionOperator_velocity_of_essSup
    (hf : Measurable f) (hb : 0 < b)
    (finite : ∀ z : Boltzmann.PhasePoint d, CollisionIntegralsFinite f z.1 z.2)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      Integrable (fun v : Boltzmann.Velocity d ↦
        collisionOperator f x v (finite (x, v))) volume := by
  filter_upwards [ae_integrable_collisionGainLoss_velocity_of_essSup
    hf hb bound] with x hx
  exact hx.1.sub hx.2

/-- Gain/loss exchange now cancels the actual velocity integral at almost
every position without separate gain/loss integrability hypotheses. -/
theorem ae_integral_collisionOperator_velocity_eq_zero_of_essSup
    (hf : Measurable f) (hb : 0 < b)
    (finite : ∀ z : Boltzmann.PhasePoint d, CollisionIntegralsFinite f z.1 z.2)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      (∫ v : Boltzmann.Velocity d,
        collisionOperator f x v (finite (x, v)) ∂volume) = 0 := by
  filter_upwards [ae_integrable_collisionGainLoss_velocity_of_essSup
    hf hb bound] with x hx
  exact Boltzmann.HardSphere.integral_collisionOperator_eq_zero hf x
    (fun v ↦ finite (x, v)) hx.1 hx.2

/-- Whole-phase cancellation follows under its separate spatial
integrability obligation; the Gaussian bound does not discharge that input. -/
theorem integral_collisionOperator_phase_eq_zero_of_essSup
    (hf : Measurable f) (hb : 0 < b)
    (finite : ∀ z : Boltzmann.PhasePoint d, CollisionIntegralsFinite f z.1 z.2)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A)
    (hprod : Integrable (fun z : Boltzmann.PhasePoint d ↦
      collisionOperator f z.1 z.2 (finite z)) volume) :
    (∫ z : Boltzmann.PhasePoint d,
      collisionOperator f z.1 z.2 (finite z) ∂volume) = 0 := by
  rw [Boltzmann.phasePoint_volume_eq_prod] at hprod ⊢
  rw [integral_prod _ hprod]
  calc
    (∫ x : Boltzmann.Position d, ∫ v : Boltzmann.Velocity d,
        collisionOperator f x v (finite (x, v)) ∂volume ∂volume) =
        ∫ _ : Boltzmann.Position d, (0 : ℝ) ∂volume :=
      integral_congr_ae (ae_integral_collisionOperator_velocity_eq_zero_of_essSup
        hf hb finite bound)
    _ = 0 := integral_zero _ _

/-- Free transport preserves the same whole-phase zero integral, with
unchanged spatial integrability and finiteness requirements. -/
theorem integral_collisionOperator_backTransport_eq_zero_of_essSup
    (hf : Measurable f) (hb : 0 < b)
    (finite : ∀ z : Boltzmann.PhasePoint d, CollisionIntegralsFinite f z.1 z.2)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A)
    (hprod : Integrable (fun z : Boltzmann.PhasePoint d ↦
      collisionOperator f z.1 z.2 (finite z)) volume)
    (r : ℝ) :
    (∫ z : Boltzmann.PhasePoint d,
      collisionOperator f (freeTransport r z).1 (freeTransport r z).2
        (finite (freeTransport r z)) ∂volume) = 0 :=
  (Boltzmann.HardSphere.integral_collisionOperator_backTransport
    (fun x v ↦ finite (x, v)) r).trans
      (integral_collisionOperator_phase_eq_zero_of_essSup hf hb finite bound hprod)

end Boltzmann.Kinetic

end
