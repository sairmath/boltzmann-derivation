module

public import Boltzmann.Estimates.FixedVelocityGaussianCollision
public import Boltzmann.Estimates.ParameterizedDerivativeMeasurable
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Genuine spatial differentiation of the physical loss frequency

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual loss in (1.13), (A.6), and differentiated collision
argument after (A.10). The frequency omits the incoming density factor.

The exact frequency is treated independently of the signed collision
operator. Its real product integral and genuine integrability are proved
from its own finite extended integral, without derivative hypotheses.
The linear CLM integrand then has precisely B times the actual kernel
and partner Gaussian as its envelope. The full unnormalized sphere and
actual partner-velocity measure are unchanged.

In the differentiation theorem, the Gaussian cap supplies actual frequency
finiteness, and joint derivative measurability follows from the measurable
density and its genuine EVERYPOINT spatial derivatives. Value and derivative
integrabilities precede differentiation under the integral. No derivative
continuity, velocity continuity, incoming-value division, aggregate-term
inference, evolved everywhere derivative, positive iteration or full (A.5)
is assumed or claimed. The linear bound does not need separate sign
hypotheses on the real amplitudes: the stated pointwise bounds suffice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.HardSphere MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- The actual linear spatial derivative integrand of loss frequency. -/
def collisionLossFrequencySpatialDerivativeIntegrand
    (D : PhasePoint d → Position d →L[ℝ] ℝ)
    (x : Position d) (v v₁ : Velocity d) (ω : CollisionNormal d) : Position d →L[ℝ] ℝ :=
  collisionKernel v v₁ ω • D (x, v₁)

/-- The frequency derivative has one derivative amplitude, no incoming
density factor, and the unchanged positive kernel and partner Gaussian. -/
theorem norm_collisionLossFrequencySpatialDerivativeIntegrand_le_gaussian
    {D : PhasePoint d → Position d →L[ℝ] ℝ} {B b : ℝ}
    (derivativeBound : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v v₁ : Velocity d) (ω : CollisionNormal d) :
    ‖collisionLossFrequencySpatialDerivativeIntegrand D x v v₁ ω‖ ≤
      B * (collisionKernel v v₁ ω * Real.exp (-b * ‖v₁‖ ^ 2)) := by
  rw [collisionLossFrequencySpatialDerivativeIntegrand, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (collisionKernel_nonneg _ _ _)]
  calc
    _ ≤ collisionKernel v v₁ ω * (B * Real.exp (-b * ‖v₁‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (derivativeBound (x, v₁)) (collisionKernel_nonneg _ _ _)
    _ = _ := by ring

private theorem measurable_frequencyIntegrand
    {q : NonnegativePhaseDensity d} (hq : Measurable q) (x : Position d) (v : Velocity d) :
    Measurable (fun p : Velocity d × CollisionNormal d ↦
      collisionKernelENNReal v p.1 p.2 * q (x, p.1)) := by
  have hk : Measurable (fun p : Velocity d × CollisionNormal d ↦ collisionKernelENNReal v p.1 p.2) := by
    unfold collisionKernelENNReal collisionKernel collisionCoefficient
    fun_prop
  exact hk.mul (hq.comp (measurable_const.prodMk measurable_fst))

private theorem frequency_eq_lintegral_prod
    {q : NonnegativePhaseDensity d} (hq : Measurable q) (x : Position d) (v : Velocity d) :
    collisionLossFrequency q x v =
      ∫⁻ p : Velocity d × CollisionNormal d,
        collisionKernelENNReal v p.1 p.2 * q (x, p.1)
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) :=
  (lintegral_prod _ (measurable_frequencyIntegrand hq x v).aemeasurable).symm

/-- Finite physical frequency supplies genuine real product integrability,
independently of a Gaussian or derivative assumption. -/
theorem integrable_collisionLossFrequencyRealIntegrand
    {q : NonnegativePhaseDensity d} (hq : Measurable q) (x : Position d) (v : Velocity d)
    (hfinite : collisionLossFrequency q x v ≠ ⊤) :
    Integrable (fun p : Velocity d × CollisionNormal d ↦
      collisionKernel v p.1 p.2 * (q (x, p.1)).toReal)
        ((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) := by
  have hprod : (∫⁻ p : Velocity d × CollisionNormal d,
      collisionKernelENNReal v p.1 p.2 * q (x, p.1)
        ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) ≠ ⊤ := by
    rw [← frequency_eq_lintegral_prod hq x v]
    exact hfinite
  simpa only [ENNReal.toReal_mul, collisionKernelENNReal,
    ENNReal.toReal_ofReal (collisionKernel_nonneg _ _ _)] using
    integrable_toReal_of_lintegral_ne_top (measurable_frequencyIntegrand hq x v).aemeasurable hprod

/-- The actual finite frequency equals its literal real product integral.
Finiteness is the frequency's own certificate, not one inferred from a
signed aggregate. No derivative or Gaussian assumption is needed. -/
theorem collisionLossFrequency_toReal_eq_integral_prod
    {q : NonnegativePhaseDensity d} (hq : Measurable q) (x : Position d) (v : Velocity d)
    (hfinite : collisionLossFrequency q x v ≠ ⊤) :
    (collisionLossFrequency q x v).toReal =
      ∫ p : Velocity d × CollisionNormal d,
        collisionKernel v p.1 p.2 * (q (x, p.1)).toReal
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) := by
  have hmeas := measurable_frequencyIntegrand hq x v
  have hprod : (∫⁻ p : Velocity d × CollisionNormal d,
      collisionKernelENNReal v p.1 p.2 * q (x, p.1)
        ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) ≠ ⊤ := by
    rw [← frequency_eq_lintegral_prod hq x v]
    exact hfinite
  rw [frequency_eq_lintegral_prod hq x v,
    ← integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hprod)]
  simp only [ENNReal.toReal_mul, collisionKernelENNReal,
    ENNReal.toReal_ofReal (collisionKernel_nonneg _ _ _)]

/-- Differentiate the ACTUAL finite frequency by its own linear integral.
The Gaussian hypotheses supply its physical finiteness and an integrable
derivative envelope; joint derivative measurability is derived first. -/
theorem hasFDerivAt_collisionLossFrequency_of_gaussian_spatial_derivative
    {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    {A B b : ℝ} (hq : Measurable q) (hb : 0 < b)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hD : ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d ↦ (q (y, z.2)).toReal) (D z) z.1)
    (derivativeBound : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v : Velocity d) :
    let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
    collisionLossFrequency q x v ≠ ⊤ ∧
      Integrable (fun p : Velocity d × CollisionNormal d ↦
        collisionKernel v p.1 p.2 * (q (x, p.1)).toReal) μ ∧
      Integrable (fun p : Velocity d × CollisionNormal d ↦
        collisionLossFrequencySpatialDerivativeIntegrand D x v p.1 p.2) μ ∧
      HasFDerivAt (fun y : Position d ↦ (collisionLossFrequency q y v).toReal)
        (∫ p : Velocity d × CollisionNormal d,
          collisionLossFrequencySpatialDerivativeIntegrand D x v p.1 p.2 ∂μ) x := by
  dsimp only
  let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
  let F : Position d → Velocity d × CollisionNormal d → ℝ := fun y p ↦
    collisionKernel v p.1 p.2 * (q (y, p.1)).toReal
  let F' : Position d → Velocity d × CollisionNormal d → Position d →L[ℝ] ℝ := fun y p ↦
    collisionLossFrequencySpatialDerivativeIntegrand D y v p.1 p.2
  let G : Velocity d × CollisionNormal d → ℝ := fun p ↦
    B * (collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2))
  have hfinite (y : Position d) : collisionLossFrequency q y v ≠ ⊤ :=
    ne_top_of_le_ne_top (gaussianCollisionFrequencyMajorant_ne_top A hb v)
      (collisionLossFrequency_le_gaussianMajorant_of_ae_velocity_gaussian y
        (Eventually.of_forall fun u ↦ source (y, u)) v)
  have hF (y : Position d) : Integrable (F y) μ :=
    integrable_collisionLossFrequencyRealIntegrand hq y v (hfinite y)
  have hDmeas : Measurable D :=
    measurable_spatialDerivativeField_of_hasFDerivAt hq.ennreal_toReal hD
  have hF'meas (y : Position d) : AEStronglyMeasurable (F' y) μ := by
    have hk : Measurable (fun p : Velocity d × CollisionNormal d ↦ collisionKernel v p.1 p.2) := by
      unfold collisionKernel collisionCoefficient
      fun_prop
    exact (hk.smul (hDmeas.comp (measurable_const.prodMk measurable_fst))).aestronglyMeasurable
  have hG : Integrable G μ := (integrable_collisionKernel_mul_gaussian hb v).const_mul B
  have hnorm (y : Position d) (p : Velocity d × CollisionNormal d) : ‖F' y p‖ ≤ G p :=
    norm_collisionLossFrequencySpatialDerivativeIntegrand_le_gaussian derivativeBound y v p.1 p.2
  have hF'int : Integrable (F' x) μ := hG.mono' (hF'meas x) (Eventually.of_forall (hnorm x))
  have hder : HasFDerivAt (fun y : Position d ↦ ∫ p, F y p ∂μ) (∫ p, F' x p ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (by simp)
      (Eventually.of_forall fun y ↦ (hF y).aestronglyMeasurable) (hF x) (hF'meas x)
      (Eventually.of_forall fun p y _ ↦ hnorm y p) hG
      (Eventually.of_forall fun p y _ ↦ (hD (y, p.1)).const_mul (collisionKernel v p.1 p.2))
  refine ⟨hfinite x, hF x, hF'int, ?_⟩
  have heq : (fun y : Position d ↦ (collisionLossFrequency q y v).toReal) =
      (fun y : Position d ↦ ∫ p, F y p ∂μ) := by
    funext y
    exact collisionLossFrequency_toReal_eq_integral_prod hq y v (hfinite y)
  rw [heq]
  exact hder

end

end Boltzmann.Estimates
