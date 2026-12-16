module

public import Boltzmann.Estimates.GaussianCollisionMoment
public import Boltzmann.Kinetic.IntervalDuhamel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Actual collision continuity from characteristic continuity

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. This bridge retains the actual positive collision kernel,
partner Lebesgue measure and unnormalized full sphere. Spatial Lipschitz
control is uniform in physical time but may depend on the fixed velocity.

Characteristic continuity and spatial Lipschitz control imply continuity
along every continuous spatial curve at each fixed velocity. Hence all
four actual collision factors vary continuously in time without ANY
velocity continuity. Separate finite Gaussian gain/loss bounds dominate
the true signed integrand by a genuinely integrable Gaussian moment.
Dominated convergence then proves actual collision continuity along
every characteristic, including endpoints and the singleton interval.

The existing within-interval FTC adapter converts the SAME mild density
to the interval-classical equation. No desired collision continuity,
derivative or integrability is inserted as a conclusion-bearing premise.
The source-class equivalence for unspecified weak solutions, everywhere
spatial derivatives, gradient Bol bounds and full (A.5) are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.HardSphere Boltzmann.Estimates MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

/-- Uniform spatial Lipschitz control transfers actual characteristic
continuity to any continuous spatial curve, at each fixed velocity. -/
theorem continuousOn_density_along_spatialCurve_of_characteristic
    {T : ℝ} {f : TimeDependentDensity d} {K : Boltzmann.Velocity d → ℝ≥0}
    (spatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Boltzmann.Velocity d,
      LipschitzWith (K v) (fun x : Boltzmann.Position d ↦ (f s (x, v)).toReal))
    (time : ∀ w : Boltzmann.PhasePoint d,
      ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    {x : ℝ → Boltzmann.Position d}
    (hx : ContinuousOn x (paperSolutionTimeInterval T)) (v : Boltzmann.Velocity d) :
    ContinuousOn (fun s : ℝ ↦ (f s (x s, v)).toReal)
      (paperSolutionTimeInterval T) := by
  intro t ht
  let w : Boltzmann.PhasePoint d := (x t - t • v, v)
  have hw : freeTransport t w = (x t, v) := by
    ext <;> simp [freeTransport, w]
  have href : Tendsto (fun s : ℝ ↦ (f s (freeTransport s w)).toReal)
      (𝓝[paperSolutionTimeInterval T] t) (𝓝 (f t (x t, v)).toReal) := by
    have h := time w t ht
    change Tendsto _ _ (𝓝 (f t (freeTransport t w)).toReal) at h
    simpa only [hw] using h
  have hpos : Continuous (fun s : ℝ ↦ (freeTransport s w).1) := by
    unfold freeTransport
    fun_prop
  have hdist : Tendsto (fun s : ℝ ↦
      (K v : ℝ) * dist (freeTransport s w).1 (x s))
      (𝓝[paperSolutionTimeInterval T] t) (𝓝 0) := by
    have h := (hpos.continuousAt.continuousWithinAt.dist (hx t ht)).const_mul (K v : ℝ)
    simpa only [hw, dist_self, mul_zero] using h
  apply href.congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (spatial s hs v).dist_le_mul (freeTransport s w).1 (x s)
  · exact hdist

/-- The literal signed real collision integrand has one finite Gaussian
majorant, obtained from separate actual gain and loss bounds. -/
theorem norm_collisionRealIntegrand_le_gaussian_of_pointwise
    {f : NonnegativePhaseDensity d} {A b : ℝ} (x : Boltzmann.Position d)
    (source : ∀ u : Boltzmann.Velocity d,
      f (x, u) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2)))
    (v v₁ : Boltzmann.Velocity d) (ω : CollisionNormal d) :
    ‖collisionRealIntegrand f x v v₁ ω‖ ≤
      (2 * (ENNReal.ofReal A).toReal ^ 2 * Real.exp (-b * ‖v‖ ^ 2)) *
        (collisionKernel v v₁ ω * Real.exp (-b * ‖v₁‖ ^ 2)) := by
  let M : ℝ≥0∞ := (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
    (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
  have hM : M ≠ ⊤ := by
    simp only [M, collisionKernelENNReal]
    finiteness
  have hg := ENNReal.toReal_mono hM (collisionGainIntegrand_le_gaussian A b x source v v₁ ω)
  have hl := ENNReal.toReal_mono hM (collisionLossIntegrand_le_gaussian A b x source v v₁ ω)
  rw [collisionGainIntegrand_toReal] at hg
  rw [collisionLossIntegrand_toReal] at hl
  have hMreal : M.toReal = ((ENNReal.ofReal A).toReal ^ 2 * Real.exp (-b * ‖v‖ ^ 2)) *
      (collisionKernel v v₁ ω * Real.exp (-b * ‖v₁‖ ^ 2)) := by
    simp only [M, ENNReal.toReal_mul, ENNReal.toReal_pow, collisionKernelENNReal,
      ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (collisionKernel_nonneg _ _ _)]
  rw [hMreal] at hg hl
  rw [collisionRealIntegrand_eq_gain_sub_loss, Real.norm_eq_abs]
  have hg0 : 0 ≤ collisionGainRealIntegrand f x v v₁ ω := by
    unfold collisionGainRealIntegrand
    exact mul_nonneg (mul_nonneg (collisionKernel_nonneg _ _ _) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  have hl0 : 0 ≤ collisionLossRealIntegrand f x v v₁ ω := by
    unfold collisionLossRealIntegrand
    exact mul_nonneg (mul_nonneg (collisionKernel_nonneg _ _ _) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg
  calc
    _ ≤ |collisionGainRealIntegrand f x v v₁ ω| + |collisionLossRealIntegrand f x v v₁ ω| :=
      abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hg0, abs_of_nonneg hl0]
      nlinarith

/-- Actual physical collision continuity follows from pointwise Gaussian
control and the same density's characteristic and spatial regularity.
The collision finiteness certificate is used only on the physical interval. -/
theorem continuousOn_intervalCharacteristicCollision_of_pointwise_gaussian
    {T A b : ℝ} {f : TimeDependentDensity d}
    (finite : IntervalCollisionIntegralsFinite T f)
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
    ContinuousOn (intervalCharacteristicCollision T f finite w)
      (paperSolutionTimeInterval T) := by
  let μ := (volume : Measure (Boltzmann.Velocity d)).prod (collisionSphereMeasure d)
  let F := fun s (p : Boltzmann.Velocity d × CollisionNormal d) ↦
    collisionRealIntegrand (f s) (freeTransport s w).1 w.2 p.1 p.2
  let B := fun p : Boltzmann.Velocity d × CollisionNormal d ↦
    (2 * (ENNReal.ofReal A).toReal ^ 2 * Real.exp (-b * ‖w.2‖ ^ 2)) *
      (collisionKernel w.2 p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2))
  have hB : Integrable B μ :=
    (integrable_collisionKernel_mul_gaussian hb w.2).const_mul _
  have hF (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) : AEStronglyMeasurable (F s) μ :=
    (integrable_collisionRealIntegrand (hf s hs) (finite s hs (freeTransport s w))).aestronglyMeasurable
  have hbound (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
      ∀ᵐ p ∂μ, ‖F s p‖ ≤ B p :=
    Eventually.of_forall fun p ↦ norm_collisionRealIntegrand_le_gaussian_of_pointwise
      (freeTransport s w).1 (fun u ↦ source s hs ((freeTransport s w).1, u)) w.2 p.1 p.2
  have hcurve (v : Boltzmann.Velocity d) :
      ContinuousOn (fun s : ℝ ↦ (f s ((freeTransport s w).1, v)).toReal)
        (paperSolutionTimeInterval T) :=
    continuousOn_density_along_spatialCurve_of_characteristic spatial time
      (by unfold freeTransport; fun_prop) v
  have hcont : ∀ᵐ p ∂μ, ContinuousOn (fun s ↦ F s p) (paperSolutionTimeInterval T) := by
    apply Eventually.of_forall
    intro p
    exact ((hcurve (postVelocity w.2 p.1 p.2)).mul
      (hcurve (postPartnerVelocity w.2 p.1 p.2)) |>.sub
      ((hcurve w.2).mul (hcurve p.1))).const_mul (collisionKernel w.2 p.1 p.2)
  have hQ := continuousOn_of_dominated hF hbound hB hcont
  apply hQ.congr
  intro s hs
  rw [intervalCharacteristicCollision, intervalCollisionOperator_of_mem T f finite s hs]
  have heq := collisionOperator_eq_iteratedIntegral (hf s hs) (finite s hs (freeTransport s w))
  change collisionOperator (f s) (freeTransport s w).1 w.2 _ =
    ∫ v₁, ∫ ω, collisionRealIntegrand (f s) (freeTransport s w).1 w.2 v₁ ω
      ∂collisionSphereMeasure d ∂volume at heq
  exact heq.trans (integral_prod _ (integrable_collisionRealIntegrand
    (hf s hs) (finite s hs (freeTransport s w)))).symm

end

end Boltzmann.Kinetic
