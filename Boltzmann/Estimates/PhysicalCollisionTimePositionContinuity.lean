module

public import Boltzmann.Estimates.CollisionGainLossCharacteristicContinuity

/-!
# Actual gain and loss-frequency joint time-position continuity

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. The separate physical coefficients retain the literal positive
kernel, partner Lebesgue measure and unnormalized full sphere in (1.13).

The specified density's Gaussian cap gives actual physical finiteness and
individual real product integrability BEFORE either real-integral identity
is used. The integrable Gaussian envelopes are uniform in time and position
at each fixed output velocity. Each partner and normal is fixed before
applying the supplied joint time-position continuity at its actual outgoing
velocities. Dominated parameter-integral continuity therefore requires no
velocity continuity, spatial derivative or desired coefficient continuity.

The SAME density and closed time-position domain are retained, including
both endpoints and T=0. No sign premise on T is needed: a negative T gives
the empty domain. No mild/classical equation, derivative of the limit,
ordinary Bol-norm bound or identification with another density is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.HardSphere Boltzmann.Estimates MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

private theorem gainRealIntegrand_norm_le_fixed_gaussian
    {f : NonnegativePhaseDensity d} {A b : ℝ} (x : Position d)
    (source : ∀ u : Velocity d,
      f (x, u) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2)))
    (v v₁ : Velocity d) (ω : CollisionNormal d) :
    ‖collisionGainRealIntegrand f x v v₁ ω‖ ≤
      ((ENNReal.ofReal A).toReal ^ 2 * Real.exp (-b * ‖v‖ ^ 2)) *
        (collisionKernel v v₁ ω * Real.exp (-b * ‖v₁‖ ^ 2)) := by
  let M : ℝ≥0∞ := (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
    (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
  have hM : M ≠ ⊤ := by
    simp only [M, collisionKernelENNReal]
    finiteness
  have hbound := ENNReal.toReal_mono hM
    (collisionGainIntegrand_le_gaussian A b x source v v₁ ω)
  rw [collisionGainIntegrand_toReal] at hbound
  have hMreal : M.toReal = ((ENNReal.ofReal A).toReal ^ 2 * Real.exp (-b * ‖v‖ ^ 2)) *
      (collisionKernel v v₁ ω * Real.exp (-b * ‖v₁‖ ^ 2)) := by
    simp only [M, ENNReal.toReal_mul, ENNReal.toReal_pow, collisionKernelENNReal,
      ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (collisionKernel_nonneg _ _ _)]
  rw [hMreal] at hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ collisionGainRealIntegrand f x v v₁ ω from
    mul_nonneg (mul_nonneg (collisionKernel_nonneg _ _ _) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg)]
  exact hbound

/-- Separate actual physical gain and frequency are finite and jointly
continuous in time and position at EVERY fixed output velocity. The
continuity and integrability conclusions are derived, not assumed. -/
theorem continuousOn_time_position_collisionGain_and_lossFrequency_of_pointwise_gaussian
    {T A b : ℝ} {q : TimeDependentDensity d}
    (hq : Measurable (fun p : ℝ × PhasePoint d => q p.1 p.2))
    (hb : 0 < b)
    (source : ∀ s ∈ Icc 0 T, ∀ z : PhasePoint d,
      q s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hcontinuity : ∀ u : Velocity d,
      ContinuousOn (fun p : ℝ × Position d => (q p.1 (p.2,u)).toReal)
        ((Icc 0 T) ×ˢ (univ : Set (Position d))))
    (v : Velocity d) :
    (∀ s ∈ Icc 0 T, ∀ x : Position d,
      collisionGain (q s) x v ≠ ⊤ ∧ collisionLossFrequency (q s) x v ≠ ⊤) ∧
    ContinuousOn (fun p : ℝ × Position d => (collisionGain (q p.1) p.2 v).toReal)
      ((Icc 0 T) ×ˢ (univ : Set (Position d))) ∧
    ContinuousOn (fun p : ℝ × Position d => (collisionLossFrequency (q p.1) p.2 v).toReal)
      ((Icc 0 T) ×ˢ (univ : Set (Position d))) := by
  let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
  let S : Set (ℝ × Position d) := (Icc 0 T) ×ˢ univ
  let F := fun p : ℝ × Position d => fun a : Velocity d × CollisionNormal d =>
    collisionGainRealIntegrand (q p.1) p.2 v a.1 a.2
  let N := fun p : ℝ × Position d => fun a : Velocity d × CollisionNormal d =>
    collisionKernel v a.1 a.2 * (q p.1 (p.2,a.1)).toReal
  let B := fun a : Velocity d × CollisionNormal d =>
    ((ENNReal.ofReal A).toReal ^ 2 * Real.exp (-b * ‖v‖ ^ 2)) *
      (collisionKernel v a.1 a.2 * Real.exp (-b * ‖a.1‖ ^ 2))
  let BN := fun a : Velocity d × CollisionNormal d =>
    (ENNReal.ofReal A).toReal * (collisionKernel v a.1 a.2 * Real.exp (-b * ‖a.1‖ ^ 2))
  have hslice (s : ℝ) : Measurable (q s) := hq.comp measurable_prodMk_left
  have hfinite (p : ℝ × Position d) (hp : p ∈ S) : CollisionIntegralsFinite (q p.1) p.2 v :=
    collisionIntegralsFinite_of_pointwise_gaussian A hb p.2
      (fun u => source p.1 hp.1 (p.2,u)) v
  have hfrequency (p : ℝ × Position d) (hp : p ∈ S) :
      collisionLossFrequency (q p.1) p.2 v ≠ ⊤ :=
    ne_top_of_le_ne_top (gaussianCollisionFrequencyMajorant_ne_top A hb v)
      (collisionLossFrequency_le_gaussianMajorant_of_ae_velocity_gaussian p.2
        (Eventually.of_forall fun u => source p.1 hp.1 (p.2,u)) v)
  have hF (p : ℝ × Position d) (hp : p ∈ S) : Integrable (F p) μ :=
    integrable_collisionGainRealIntegrand (hslice p.1) (hfinite p hp)
  have hN (p : ℝ × Position d) (hp : p ∈ S) : Integrable (N p) μ :=
    integrable_collisionLossFrequencyRealIntegrand (hslice p.1) p.2 v (hfrequency p hp)
  have hB : Integrable B μ := (integrable_collisionKernel_mul_gaussian hb v).const_mul _
  have hBN : Integrable BN μ := (integrable_collisionKernel_mul_gaussian hb v).const_mul _
  have hbound (p : ℝ × Position d) (hp : p ∈ S) : ∀ᵐ a ∂μ, ‖F p a‖ ≤ B a :=
    Eventually.of_forall fun a => gainRealIntegrand_norm_le_fixed_gaussian p.2
      (fun u => source p.1 hp.1 (p.2,u)) v a.1 a.2
  have hNbound (p : ℝ × Position d) (hp : p ∈ S) : ∀ᵐ a ∂μ, ‖N p a‖ ≤ BN a := by
    apply Eventually.of_forall
    intro a
    have hcap := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (source p.1 hp.1 (p.2,a.1))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hcap
    dsimp only [N, BN]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (collisionKernel_nonneg _ _ _) ENNReal.toReal_nonneg)]
    simpa only [mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left hcap (collisionKernel_nonneg v a.1 a.2)
  have hFcont : ∀ᵐ a ∂μ, ContinuousOn (fun p => F p a) S := by
    apply Eventually.of_forall
    intro a
    exact ((hcontinuity (postVelocity v a.1 a.2)).const_mul (collisionKernel v a.1 a.2)).mul
      (hcontinuity (postPartnerVelocity v a.1 a.2))
  have hNcont : ∀ᵐ a ∂μ, ContinuousOn (fun p => N p a) S :=
    Eventually.of_forall fun a => (hcontinuity a.1).const_mul (collisionKernel v a.1 a.2)
  have hgain := continuousOn_of_dominated
    (fun p hp => (hF p hp).aestronglyMeasurable) hbound hB hFcont
  have hfreq := continuousOn_of_dominated
    (fun p hp => (hN p hp).aestronglyMeasurable) hNbound hBN hNcont
  refine ⟨fun s hs x => ⟨(hfinite (s,x) ⟨hs, mem_univ x⟩).gain_ne_top,
    hfrequency (s,x) ⟨hs, mem_univ x⟩⟩, ?_, ?_⟩
  · apply hgain.congr
    intro p hp
    exact (collisionGain_toReal_eq_iteratedIntegral (hslice p.1) (hfinite p hp)).trans
      (integral_prod _ (hF p hp)).symm
  · apply hfreq.congr
    intro p hp
    exact collisionLossFrequency_toReal_eq_integral_prod
      (hslice p.1) p.2 v (hfrequency p hp)

end

end Boltzmann.Kinetic
