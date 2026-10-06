module

public import Boltzmann.Estimates.AEWeightedCollisionTransport

/-!
# Exact collision congruence for almost-everywhere density representatives

Source context: locked arXiv:2408.07818v3, complete printed pages 5--7
and 188--189. A spatially regular representative must preserve the
actual collision integrals, not merely have the same essential bound.

The mismatch indicator is measurable and zero almost everywhere.
The established whole-pair collision transport is applied to its two
individual factors. This proves equality of the actual incoming and
outgoing density values in the true phase/partner/full-sphere AE order.
No fixed incoming velocity fiber or pointwise spatial equality is inferred.
The nested nonnegative integrals remain valid even when infinite;
physical finiteness is transferred only after their equality is proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {f g : NonnegativePhaseDensity d}

/-- Almost-everywhere equality transports through both actual outgoing
factors and retains both incoming factors, at phase-essential scope. -/
theorem ae_phase_ae_ae_collisionFactors_eq_of_ae_eq
    (hf : Measurable f) (hg : Measurable g) (heq : f =ᵐ[volume] g) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
            ∂Boltzmann.HardSphere.collisionSphereMeasure d,
          f z = g z ∧ f (z.1, v₁) = g (z.1, v₁) ∧
          f (z.1, Boltzmann.HardSphere.postVelocity z.2 v₁ ω) =
            g (z.1, Boltzmann.HardSphere.postVelocity z.2 v₁ ω) ∧
          f (z.1, Boltzmann.HardSphere.postPartnerVelocity z.2 v₁ ω) =
            g (z.1, Boltzmann.HardSphere.postPartnerVelocity z.2 v₁ ω) := by
  classical
  let mismatch : NonnegativePhaseDensity d := fun z ↦ if f z = g z then 0 else 1
  have hm : Measurable mismatch :=
    Measurable.ite (measurableSet_eq_fun hf hg) measurable_const measurable_const
  have hzero : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight 0 z * mismatch z) volume ≤ ENNReal.ofReal 0 := by
    apply essSup_le_of_ae_le _
    filter_upwards [heq] with z hz
    simp [mismatch, hz]
  have hin := ae_phase_ae_ae_incoming_weightedFactors_characteristic_le_of_essSup hm hzero 0
  have hout := ae_phase_ae_ae_postCollision_weightedFactors_characteristic_le_of_essSup hm hzero 0
  filter_upwards [hin, hout] with z hz hz'
  filter_upwards [hz, hz'] with v₁ hv hv'
  filter_upwards [hv, hv'] with ω hω hω'
  have hin' : f z = g z ∧ f (z.1, v₁) = g (z.1, v₁) := by
    simpa [bolIntegrand, maxwellianWeight, mismatch] using hω
  have hout' :
      f (z.1, Boltzmann.HardSphere.postVelocity z.2 v₁ ω) =
        g (z.1, Boltzmann.HardSphere.postVelocity z.2 v₁ ω) ∧
      f (z.1, Boltzmann.HardSphere.postPartnerVelocity z.2 v₁ ω) =
        g (z.1, Boltzmann.HardSphere.postPartnerVelocity z.2 v₁ ω) := by
    simpa [bolIntegrand, maxwellianWeight, mismatch] using hω'
  exact ⟨hin'.1, hin'.2, hout'⟩

/-- Both actual nested nonnegative collision integrals depend only on the
phase almost-everywhere density class. No finiteness is needed here. -/
theorem ae_collisionGain_collisionLoss_eq_of_ae_eq
    (hf : Measurable f) (hg : Measurable g) (heq : f =ᵐ[volume] g) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      collisionGain f z.1 z.2 = collisionGain g z.1 z.2 ∧
        collisionLoss f z.1 z.2 = collisionLoss g z.1 z.2 := by
  filter_upwards [ae_phase_ae_ae_collisionFactors_eq_of_ae_eq hf hg heq] with z hz
  constructor
  · apply lintegral_congr_ae
    filter_upwards [hz] with v₁ hv
    apply lintegral_congr_ae
    filter_upwards [hv] with ω hω
    simp only [collisionGainIntegrand, hω.2.2.1, hω.2.2.2]
  · apply lintegral_congr_ae
    filter_upwards [hz] with v₁ hv
    apply lintegral_congr_ae
    filter_upwards [hv] with ω hω
    simp only [collisionLossIntegrand, hω.1, hω.2.1]

/-- Actual collision finiteness and, where defined, the physical real
operator are invariant under the same phase almost-everywhere change. -/
theorem ae_collisionFinite_iff_and_operator_eq_of_ae_eq
    (hf : Measurable f) (hg : Measurable g) (heq : f =ᵐ[volume] g) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      (CollisionIntegralsFinite f z.1 z.2 ↔ CollisionIntegralsFinite g z.1 z.2) ∧
        ∀ (hF : CollisionIntegralsFinite f z.1 z.2)
          (hG : CollisionIntegralsFinite g z.1 z.2),
          collisionOperator f z.1 z.2 hF = collisionOperator g z.1 z.2 hG := by
  filter_upwards [ae_collisionGain_collisionLoss_eq_of_ae_eq hf hg heq] with z hz
  constructor
  · constructor
    · intro hF
      exact ⟨hz.1 ▸ hF.gain_ne_top, hz.2 ▸ hF.loss_ne_top⟩
    · intro hG
      exact ⟨hz.1.symm ▸ hG.gain_ne_top, hz.2.symm ▸ hG.loss_ne_top⟩
  · intro hF hG
    simp only [collisionOperator, hz.1, hz.2]

end

end Boltzmann.Kinetic
