module

public import Boltzmann.Estimates.FrozenGainLossSpatialDerivative
public import Boltzmann.Estimates.CollisionGainLossParameterizedDerivative
public import Boltzmann.Estimates.PhysicalFrozenGainLossStep

/-!
# Genuine spatial derivative of the actual physical frozen step

Source: locked paper pages 5--7 and 188--189, equations (1.13), (A.6)
and the differentiation argument after (A.10). This is one constructed
positive physical step, not an assertion about the existing solution.

Jointly measurable density and specified derivative fields are explicit
generic data. Genuine EVERYPOINT spatial derivatives and uniform Gaussian
caps are required only at admitted times. Separate physical collision
theorems derive the actual coefficient derivatives, their joint
measurability and finite Gaussian time envelopes; these are not premises
about arbitrary replacement coefficients. No derivative continuity or
velocity continuity is assumed.

The output is at the final physical position: initial data are evaluated
at x-t*v, and all coefficient integrals at x+(s-t)*v. Both the literal real
step and the exact nonnegative-density representation have the same
displayed derivative. This does not prove an invariant weight schedule,
Cauchy convergence, a current-solution derivative, or full (A.5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates Boltzmann.HardSphere MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

private theorem gain_le_pointwise_gaussian_majorant
    {q : NonnegativePhaseDensity d} (A b : ℝ) (x : Position d)
    (source : ∀ u : Velocity d,
      q (x,u) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖u‖^2)))
    (v : Velocity d) :
    collisionGain q x v ≤ gaussianCollisionMajorant A b v := by
  unfold collisionGain gaussianCollisionMajorant
  calc
    _ ≤ ∫⁻ v₁ : Velocity d, ∫⁻ ω : CollisionNormal d,
        (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
          (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
            ∂collisionSphereMeasure d ∂volume :=
      lintegral_mono fun v₁ ↦ lintegral_mono fun ω ↦
        collisionGainIntegrand_le_gaussian A b x source v v₁ ω
    _ = _ := by
      simp_rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)]

/-- The actual positive frozen step has the genuine literal spatial
derivative. All physical coefficient measurability, derivative identities
and time-integrable envelopes are derived from the specified density data.
Neither current-solution differentiability nor convergence is asserted. -/
theorem hasFDerivAt_physicalFrozenGainLossStep_of_gaussian_spatial_derivative
    {t A B b : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    {D : ℝ → PhasePoint d → Position d →L[ℝ] ℝ}
    (hf : Measurable (fun p : ℝ × PhasePoint d ↦ f p.1 p.2))
    (hDmeas : Measurable (fun p : ℝ × PhasePoint d ↦ D p.1 p.2))
    (source : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      f s z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hD : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d ↦ (f s (y,z.2)).toReal) (D s z) z.1)
    (derivativeBound : ∀ s ∈ Icc 0 t, ∀ z : PhasePoint d,
      ‖D s z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v : Velocity d) {Di : Position d →L[ℝ] ℝ}
    (hi : HasFDerivAt (fun y : Position d ↦ (initial (y,v)).toReal) Di
      (x + (-t) • v)) :
    let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
    let X : Position d → ℝ → Position d := fun y s ↦ y + (s-t) • v
    let N := fun p : Position d × ℝ ↦ (collisionLossFrequency (f p.2) (X p.1 p.2) v).toReal
    let G := fun p : Position d × ℝ ↦ (collisionGain (f p.2) (X p.1 p.2) v).toReal
    let DN := fun p : Position d × ℝ ↦
      ∫ c : Velocity d × CollisionNormal d,
        collisionLossFrequencySpatialDerivativeIntegrand (D p.2) (X p.1 p.2) v c.1 c.2 ∂μ
    let DG := fun p : Position d × ℝ ↦
      ∫ c : Velocity d × CollisionNormal d,
        collisionGainSpatialDerivativeIntegrand (f p.2) (D p.2) (X p.1 p.2) v c.1 c.2 ∂μ
    let E : Position d → ℝ → ℝ := fun y s ↦ Real.exp (-(∫ r in s..t, N (y,r)))
    let J : Position d → ℝ → (Position d →L[ℝ] ℝ) := fun y s ↦ ∫ r in s..t, DN (y,r)
    let R : Position d →L[ℝ] ℝ := E x 0 • Di - (E x 0 * (initial (x + (-t) • v,v)).toReal) • J x 0 +
      ∫ s in (0 : ℝ)..t, E x s • DG (x,s) - (E x s * G (x,s)) • J x s
    HasFDerivAt (fun y : Position d ↦ physicalFrozenGainLossStepReal initial f t (y,v)) R x ∧
      HasFDerivAt (fun y : Position d ↦ (physicalFrozenGainLossStep initial f t (y,v)).toReal) R x := by
  intro μ X N G DN DG E J R
  let K : ℝ := ∫ c : Velocity d × CollisionNormal d,
    collisionKernel v c.1 c.2 * Real.exp (-b * ‖c.1‖ ^ 2) ∂μ
  have hmap : Measurable (fun p : Position d × ℝ ↦ (p.2, (X p.1 p.2,v))) := by
    dsimp only [X]
    exact measurable_snd.prodMk ((measurable_fst.add
      ((measurable_snd.sub measurable_const).smul measurable_const)).prodMk measurable_const)
  -- Elaborate each family and composition before assigning its local coefficient type.
  have hNm0 := (measurable_collisionLossFrequency_with_parameter (d := d) (q := f) hf).ennreal_toReal
  have hNm1 := hNm0.comp hmap
  have hNm : Measurable N := hNm1
  have hGm0 := (measurable_collisionGain_with_parameter (d := d) (F := f) hf).ennreal_toReal
  have hGm1 := hGm0.comp hmap
  have hGm : Measurable G := hGm1
  have hDNm0 := measurable_collisionLossFrequencySpatialDerivativeIntegral_with_parameter (d := d) (D := D) hDmeas
  have hDNm1 := hDNm0.comp hmap
  have hDNm : Measurable DN := hDNm1
  have hDGm0 := measurable_collisionGainSpatialDerivativeIntegral_with_parameter (d := d) (q := f) (D := D) hf hDmeas
  have hDGm1 := hDGm0.comp hmap
  have hDGm : Measurable DG := hDGm1
  have hNbound (y : Position d) (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖N (y,s)‖ ≤ (gaussianCollisionFrequencyMajorant A b v).toReal := by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (gaussianCollisionFrequencyMajorant_ne_top A hb v)
      (collisionLossFrequency_le_gaussianMajorant_of_ae_velocity_gaussian (X y s)
        (Eventually.of_forall fun u ↦ source s hs (X y s,u)) v)
  have hGbound (y : Position d) (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖G (y,s)‖ ≤ (gaussianCollisionMajorant A b v).toReal := by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (gaussianCollisionMajorant_ne_top A hb v)
      (gain_le_pointwise_gaussian_majorant A b (X y s) (fun u ↦ source s hs (X y s,u)) v)
  have hNspec (y : Position d) (s : ℝ) (hs : s ∈ Icc 0 t) :=
    hasFDerivAt_collisionLossFrequency_and_norm_le_of_gaussian_spatial_derivative
      (hf.comp measurable_prodMk_left) hb (source s hs) (hD s hs) (derivativeBound s hs) (X y s) v
  have hGspec (y : Position d) (s : ℝ) (hs : s ∈ Icc 0 t) :=
    hasFDerivAt_collisionGain_and_norm_le_of_gaussian_spatial_derivative
      (hf.comp measurable_prodMk_left) hb hA hB (source s hs) (hD s hs)
      (derivativeBound s hs) (X y s) v
  have hNder (y : Position d) (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasFDerivAt (fun z : Position d ↦ N (z,s)) (DN (y,s)) y := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (hNspec y s hs).1.comp y ((hasFDerivAt_id y).add_const ((s-t) • v))
  have hGder (y : Position d) (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasFDerivAt (fun z : Position d ↦ G (z,s)) (DG (y,s)) y := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (hGspec y s hs).1.comp y ((hasFDerivAt_id y).add_const ((s-t) • v))
  have hDNbound (y : Position d) (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖DN (y,s)‖ ≤ B * K := (hNspec y s hs).2
  have hDGbound (y : Position d) (s : ℝ) (hs : s ∈ Icc 0 t) :
      ‖DG (y,s)‖ ≤ (2 * A * B * Real.exp (-b * ‖v‖ ^ 2)) * K :=
    (hGspec y s hs).2
  have hi' : HasFDerivAt (fun y : Position d ↦ (initial (y + (-t) • v,v)).toReal) Di x := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      hi.comp x ((hasFDerivAt_id x).add_const ((-t) • v))
  have hs := hasFDerivAt_frozenGainLossFlow_of_integrable_spatial_derivatives
    ht isOpen_univ (mem_univ x) hi' hNm hGm hDNm hDGm
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ ↦ (gaussianCollisionFrequencyMajorant A b v).toReal) volume 0 t)
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ ↦ (gaussianCollisionMajorant A b v).toReal) volume 0 t)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ B * K) volume 0 t)
    (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ ↦ (2 * A * B * Real.exp (-b * ‖v‖ ^ 2)) * K) volume 0 t)
    (fun y _ s hs ↦ hNbound y s hs) (fun y _ s hs ↦ hGbound y s hs)
    (fun y _ s hs ↦ hDNbound y s hs) (fun y _ s hs ↦ hDGbound y s hs)
    (fun _ _ _ _ ↦ ENNReal.toReal_nonneg)
    (fun y _ s hs ↦ hNder y s hs) (fun y _ s hs ↦ hGder y s hs)
  have hreal := hs.2.2.2
  change HasFDerivAt (fun y : Position d ↦ physicalFrozenGainLossStepReal initial f t (y,v)) _ x at hreal
  refine ⟨hreal, ?_⟩
  have heq : (fun y : Position d ↦ (physicalFrozenGainLossStep initial f t (y,v)).toReal) =
      (fun y : Position d ↦ physicalFrozenGainLossStepReal initial f t (y,v)) := by
    funext y
    exact (physicalFrozenGainLossStep_finite_and_toReal initial f ht (y,v)).2
  rw [heq]
  exact hreal

end

end Boltzmann.Kinetic
