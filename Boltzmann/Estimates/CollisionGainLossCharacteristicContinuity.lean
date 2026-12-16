module

public import Boltzmann.Estimates.CollisionCharacteristicContinuity
public import Boltzmann.Estimates.FixedVelocityGaussianCollision
public import Boltzmann.Estimates.CollisionLossFrequencySpatialDerivative

/-!
# Actual gain and loss-frequency continuity along characteristics

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the separate physical gain/loss quantities in equation (1.13)
and Duhamel formula (A.6). Their incoming kernel, partner measure and
full unnormalized sphere remain unchanged.

Each actual gain factor and the partner-frequency factor is controlled
separately. Genuine Gaussian integrability and physical-real product
identities precede dominated convergence. The same density's spatial
Lipschitz and characteristic continuity imply continuity along the
needed spatial curve at EVERY fixed velocity; no velocity continuity
or desired coefficient time continuity is assumed. The physical
coefficients are finite and nonnegative throughout the closed interval.
This is not a spatial derivative or an iteration/convergence theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.HardSphere Boltzmann.Estimates MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

private theorem norm_collisionGainRealIntegrand_le_gaussian_of_pointwise
    {f : NonnegativePhaseDensity d} {A b : ℝ} (x : Boltzmann.Position d)
    (source : ∀ u : Boltzmann.Velocity d,
      f (x, u) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2)))
    (v v₁ : Boltzmann.Velocity d) (ω : CollisionNormal d) :
    ‖collisionGainRealIntegrand f x v v₁ ω‖ ≤
      ((ENNReal.ofReal A).toReal ^ 2 * Real.exp (-b * ‖v‖ ^ 2)) *
        (collisionKernel v v₁ ω * Real.exp (-b * ‖v₁‖ ^ 2)) := by
  let M : ℝ≥0∞ := (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
    (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
  have hM : M ≠ ⊤ := by
    simp only [M, collisionKernelENNReal]
    finiteness
  have hg := ENNReal.toReal_mono hM (collisionGainIntegrand_le_gaussian A b x source v v₁ ω)
  rw [collisionGainIntegrand_toReal] at hg
  have hMreal : M.toReal = ((ENNReal.ofReal A).toReal ^ 2 * Real.exp (-b * ‖v‖ ^ 2)) *
      (collisionKernel v v₁ ω * Real.exp (-b * ‖v₁‖ ^ 2)) := by
    simp only [M, ENNReal.toReal_mul, ENNReal.toReal_pow, collisionKernelENNReal,
      ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (collisionKernel_nonneg _ _ _)]
  rw [hMreal] at hg
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ collisionGainRealIntegrand f x v v₁ ω from
    mul_nonneg (mul_nonneg (collisionKernel_nonneg _ _ _) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg)]
  exact hg

/-- Both ACTUAL physical gain and partner-frequency coefficients are
finite and continuous along every characteristic. Desired coefficient
continuity, spatial derivatives and velocity continuity are not premises. -/
theorem continuousOn_collisionGain_and_lossFrequency_of_pointwise_gaussian
    {T A b : ℝ} {f : TimeDependentDensity d}
    (hf : ∀ s ∈ paperSolutionTimeInterval T, Measurable (f s))
    (hb : 0 < b)
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : Boltzmann.PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    {K : Boltzmann.Velocity d → ℝ≥0}
    (spatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      LipschitzWith (K v) (fun x : Boltzmann.Position d ↦ (f s (x, v)).toReal))
    (time : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (w : Boltzmann.PhasePoint d) :
    (∀ s ∈ paperSolutionTimeInterval T,
      collisionGain (f s) (freeTransport s w).1 w.2 ≠ ⊤ ∧
        collisionLossFrequency (f s) (freeTransport s w).1 w.2 ≠ ⊤) ∧
    ContinuousOn (fun s ↦ (collisionGain (f s) (freeTransport s w).1 w.2).toReal)
      (paperSolutionTimeInterval T) ∧
    ContinuousOn (fun s ↦ (collisionLossFrequency (f s) (freeTransport s w).1 w.2).toReal)
      (paperSolutionTimeInterval T) := by
  let μ := (volume : Measure (Boltzmann.Velocity d)).prod (collisionSphereMeasure d)
  let F := fun s (p : Boltzmann.Velocity d × CollisionNormal d) ↦
    collisionGainRealIntegrand (f s) (freeTransport s w).1 w.2 p.1 p.2
  let N := fun s (p : Boltzmann.Velocity d × CollisionNormal d) ↦
    collisionKernel w.2 p.1 p.2 * (f s ((freeTransport s w).1, p.1)).toReal
  let B := fun p : Boltzmann.Velocity d × CollisionNormal d ↦
    ((ENNReal.ofReal A).toReal ^ 2 * Real.exp (-b * ‖w.2‖ ^ 2)) *
      (collisionKernel w.2 p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2))
  let BN := fun p : Boltzmann.Velocity d × CollisionNormal d ↦
    (ENNReal.ofReal A).toReal * (collisionKernel w.2 p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2))
  have hfinite (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
      CollisionIntegralsFinite (f s) (freeTransport s w).1 w.2 :=
    collisionIntegralsFinite_of_pointwise_gaussian A hb (freeTransport s w).1
      (fun u ↦ source s hs ((freeTransport s w).1, u)) w.2
  have hfrequency (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
      collisionLossFrequency (f s) (freeTransport s w).1 w.2 ≠ ⊤ :=
    ne_top_of_le_ne_top (gaussianCollisionFrequencyMajorant_ne_top A hb w.2)
      (collisionLossFrequency_le_gaussianMajorant_of_ae_velocity_gaussian
        (freeTransport s w).1 (Eventually.of_forall fun u ↦
          source s hs ((freeTransport s w).1, u)) w.2)
  have hB : Integrable B μ :=
    (integrable_collisionKernel_mul_gaussian hb w.2).const_mul _
  have hBN : Integrable BN μ :=
    (integrable_collisionKernel_mul_gaussian hb w.2).const_mul _
  have hF (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : AEStronglyMeasurable (F s) μ :=
    (integrable_collisionGainRealIntegrand (hf s hs) (hfinite s hs)).aestronglyMeasurable
  have hN (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : AEStronglyMeasurable (N s) μ := by
    have hq : Measurable (fun p : Boltzmann.Velocity d × CollisionNormal d ↦
        (f s ((freeTransport s w).1, p.1)).toReal) :=
      (hf s hs).ennreal_toReal.comp (measurable_const.prodMk measurable_fst)
    exact ((show Measurable (fun p : Boltzmann.Velocity d × CollisionNormal d ↦
      collisionKernel w.2 p.1 p.2) by
        unfold collisionKernel collisionCoefficient
        fun_prop).mul hq).aestronglyMeasurable
  have hbound (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
      ∀ᵐ p ∂μ, ‖F s p‖ ≤ B p :=
    Eventually.of_forall fun p ↦ norm_collisionGainRealIntegrand_le_gaussian_of_pointwise
      (freeTransport s w).1 (fun u ↦ source s hs ((freeTransport s w).1, u)) w.2 p.1 p.2
  have hNbound (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
      ∀ᵐ p ∂μ, ‖N s p‖ ≤ BN p := by
    apply Eventually.of_forall
    intro p
    have hbnd := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (source s hs ((freeTransport s w).1, p.1))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hbnd
    dsimp only [N, BN]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (collisionKernel_nonneg _ _ _) ENNReal.toReal_nonneg)]
    simpa only [mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left hbnd (collisionKernel_nonneg w.2 p.1 p.2)
  have hcurve (v : Boltzmann.Velocity d) :
      ContinuousOn (fun s : ℝ ↦ (f s ((freeTransport s w).1, v)).toReal)
        (paperSolutionTimeInterval T) :=
    continuousOn_density_along_spatialCurve_of_characteristic spatial time
      (by unfold freeTransport; fun_prop) v
  have hcont : ∀ᵐ p ∂μ, ContinuousOn (fun s ↦ F s p) (paperSolutionTimeInterval T) := by
    apply Eventually.of_forall
    intro p
    exact ((hcurve (postVelocity w.2 p.1 p.2)).const_mul (collisionKernel w.2 p.1 p.2)).mul
      (hcurve (postPartnerVelocity w.2 p.1 p.2))
  have hNcont : ∀ᵐ p ∂μ, ContinuousOn (fun s ↦ N s p) (paperSolutionTimeInterval T) :=
    Eventually.of_forall fun p ↦ (hcurve p.1).const_mul (collisionKernel w.2 p.1 p.2)
  have hgain := continuousOn_of_dominated hF hbound hB hcont
  have hfreq := continuousOn_of_dominated hN hNbound hBN hNcont
  refine ⟨fun s hs ↦ ⟨(hfinite s hs).gain_ne_top, hfrequency s hs⟩, ?_, ?_⟩
  · apply hgain.congr
    intro s hs
    exact (collisionGain_toReal_eq_iteratedIntegral (hf s hs) (hfinite s hs)).trans
      (integral_prod _ (integrable_collisionGainRealIntegrand (hf s hs) (hfinite s hs))).symm
  · apply hfreq.congr
    intro s hs
    exact collisionLossFrequency_toReal_eq_integral_prod
      (hf s hs) (freeTransport s w).1 w.2 (hfrequency s hs)

end

end Boltzmann.Kinetic
