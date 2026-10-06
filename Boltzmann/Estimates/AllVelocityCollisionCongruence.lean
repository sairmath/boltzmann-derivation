module

public import Boltzmann.Estimates.CollisionAECongruence

/-!
# Exact collision congruence at every fixed incoming velocity

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual collision rule (1.13)--(1.14) and the representative
step needed for the original density estimate. The densities are jointly
measurable and spatial-AE equal at EVERY fixed velocity.

For each fixed incoming velocity, actual partner and outgoing velocities
are substituted into that universal slice equality before measurable
parameter-position Fubini. The incoming density equality is retained
separately outside the partner/sphere AE event. No uncountable intersection
over velocities, restriction of a phase-AE theorem to a velocity fiber,
or outgoing-map null-pullback premise is used.

The exact nested gain and loss integrals, actual positive-part kernel,
and full unnormalized collision sphere are unchanged. Their equality is
extended and requires no finiteness. Physical finiteness is transferred
only afterward; the real operator equality retains both actual local
certificates. No all-position equality, spatial or velocity regularity,
ordinary norm bound, time evolution, or representative existence is asserted.
The result holds in every dimension, including an empty normal sphere.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {f q : NonnegativePhaseDensity d}

private theorem ae_position_ae_parameter_eq_of_forall_velocity_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (hf : Measurable f) (hq : Measurable q)
    (hequal : ∀ u : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      f (x, u) = q (x, u))
    (u : Ω → Boltzmann.Velocity d) (hu : Measurable u) :
    ∀ᵐ x : Boltzmann.Position d ∂volume, ∀ᵐ p : Ω ∂μ,
      f (x, u p) = q (x, u p) := by
  have hcoord : Measurable (fun p : Ω × Boltzmann.Position d => (p.2, u p.1)) :=
    measurable_snd.prodMk (hu.comp measurable_fst)
  exact (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure (Boltzmann.Position d)))
    (measurableSet_eq_fun (hf.comp hcoord) (hq.comp hcoord))).mp
      (Filter.Eventually.of_forall fun p => hequal (u p))

/-- Every fixed incoming velocity retains its own spatial-AE incoming
equality and the three actual partner/outgoing factor equalities in nested
partner/full-sphere AE order. No exceptional velocity is discarded. -/
theorem forall_velocity_ae_position_collisionFactors_eq_of_forall_velocity_ae_eq
    (hf : Measurable f) (hq : Measurable q)
    (hequal : ∀ u : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      f (x, u) = q (x, u)) :
    ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      f (x, v) = q (x, v) ∧
        ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
          ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
              ∂Boltzmann.HardSphere.collisionSphereMeasure d,
            f (x, v₁) = q (x, v₁) ∧
              f (x, Boltzmann.HardSphere.postVelocity v v₁ ω) =
                q (x, Boltzmann.HardSphere.postVelocity v v₁ ω) ∧
              f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω) =
                q (x, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω) := by
  intro v
  let μ := (volume : Measure (Boltzmann.Velocity d)).prod
    (Boltzmann.HardSphere.collisionSphereMeasure d)
  have hfirst : Measurable
      (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
        Boltzmann.HardSphere.postVelocity v p.1 p.2) := by
    unfold Boltzmann.HardSphere.postVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hsecond : Measurable
      (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
        Boltzmann.HardSphere.postPartnerVelocity v p.1 p.2) := by
    unfold Boltzmann.HardSphere.postPartnerVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  filter_upwards [hequal v,
    ae_position_ae_parameter_eq_of_forall_velocity_ae_eq μ hf hq hequal Prod.fst measurable_fst,
    ae_position_ae_parameter_eq_of_forall_velocity_ae_eq μ hf hq hequal _ hfirst,
    ae_position_ae_parameter_eq_of_forall_velocity_ae_eq μ hf hq hequal _ hsecond]
      with x hx hpartner hfirst hsecond
  refine ⟨hx, ?_⟩
  exact Measure.ae_ae_of_ae_prod (hpartner.and (hfirst.and hsecond))

/-- The actual nested gain and loss integrals agree at spatial-AE
positions for every incoming velocity. Infinite extended integrals are
permitted, and no physical finiteness certificate is needed yet. -/
theorem forall_velocity_ae_position_collisionGain_collisionLoss_eq_of_forall_velocity_ae_eq
    (hf : Measurable f) (hq : Measurable q)
    (hequal : ∀ u : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      f (x, u) = q (x, u)) :
    ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      collisionGain f x v = collisionGain q x v ∧
        collisionLoss f x v = collisionLoss q x v := by
  intro v
  filter_upwards [forall_velocity_ae_position_collisionFactors_eq_of_forall_velocity_ae_eq
    hf hq hequal v] with x hx
  constructor
  · apply lintegral_congr_ae
    filter_upwards [hx.2] with v₁ hv₁
    apply lintegral_congr_ae
    filter_upwards [hv₁] with ω hω
    simp only [collisionGainIntegrand, hω.2.1, hω.2.2]
  · apply lintegral_congr_ae
    filter_upwards [hx.2] with v₁ hv₁
    apply lintegral_congr_ae
    filter_upwards [hv₁] with ω hω
    simp only [collisionLossIntegrand, hx.1, hω.1]

/-- Exact gain/loss equality transfers actual collision finiteness and
the physical real operator at every fixed incoming velocity. Both local
certificates remain explicit; no real inverse is applied to an infinite
gain or loss value. -/
theorem forall_velocity_ae_position_collisionFinite_iff_and_operator_eq_of_forall_velocity_ae_eq
    (hf : Measurable f) (hq : Measurable q)
    (hequal : ∀ u : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      f (x, u) = q (x, u)) :
    ∀ v : Boltzmann.Velocity d, ∀ᵐ x : Boltzmann.Position d ∂volume,
      (CollisionIntegralsFinite f x v ↔ CollisionIntegralsFinite q x v) ∧
        ∀ (hF : CollisionIntegralsFinite f x v) (hQ : CollisionIntegralsFinite q x v),
          collisionOperator f x v hF = collisionOperator q x v hQ := by
  intro v
  filter_upwards [forall_velocity_ae_position_collisionGain_collisionLoss_eq_of_forall_velocity_ae_eq
    hf hq hequal v] with x hx
  constructor
  · constructor
    · intro hF
      exact ⟨hx.1 ▸ hF.gain_ne_top, hx.2 ▸ hF.loss_ne_top⟩
    · intro hQ
      exact ⟨hx.1.symm ▸ hQ.gain_ne_top, hx.2.symm ▸ hQ.loss_ne_top⟩
  · intro hF hQ
    simp only [collisionOperator, hx.1, hx.2]

end

end Boltzmann.Kinetic
