module

public import Boltzmann.Estimates.CollisionSpatialIncrementWeightedBound

/-!
# Genuine pointwise spatial regularity of the physical collision operator

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189. These are candidate-density estimates under explicit POINTWISE
Maxwellian and weighted spatial Lipschitz bounds, not upgrades of essential
bounds or assertions about the original exceptional point values.

All four actual collision velocities receive individual background and
increment estimates. The real collision subtraction uses both physical
finiteness certificates before integration. The finite outer weight is
pulled into the true partner/full-sphere product integral, then the actual
four-term majorant is dominated pointwise by a measurable Gaussian. Fubini
is applied to that Gaussian, not assumed for a nonmeasurable majorant.

Positive base decay makes the exact four-term coefficient finite before
real conversion. The result gives weighted spatial Lipschitz continuity
of the actual physical Q at EVERY fixed velocity, with a coefficient
linear in the given Lipschitz constant. No velocity regularity, ordinary
Bol norm, lattice cover, time evolution, or candidate equation is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.HardSphere MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ}

/-- Every-point collision increments from actual pointwise background and
increment bounds. The increment multiplier may be infinite. -/
theorem maxwellianWeight_mul_abs_collisionOperator_spatial_sub_le_of_pointwise
    {f : NonnegativePhaseDensity d} {betaBase betaTime betaEarlier c r A : ℝ}
    {D : ℝ≥0∞} (hbase : betaBase ≤ betaTime) (hc : 0 < c) (hr : 0 < r)
    (hdecay : betaTime - betaEarlier ≤ -(c * r)) (hf : Measurable f)
    (source : ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight betaEarlier z * f z ≤ ENNReal.ofReal A)
    (h x : Boltzmann.Position d) (v : Boltzmann.Velocity d)
    (increment : ∀ u : Boltzmann.Velocity d,
      maxwellianWeight betaEarlier (x, u) *
        ENNReal.ofReal |spatialDensityIncrement f h x u| ≤ D)
    (finiteBase : CollisionIntegralsFinite f x v)
    (finiteShift : CollisionIntegralsFinite f (x + h) v) :
    maxwellianWeight betaTime (x, v) *
        ENNReal.ofReal |collisionOperator f (x + h) v finiteShift -
          collisionOperator f x v finiteBase| ≤
      collisionIncrementGaussianCoefficient betaBase A (c * r) d * D := by
  let B : Boltzmann.Velocity d × CollisionNormal d → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (-betaBase * ‖p.1‖ ^ 2)) *
      (ENNReal.ofReal (2 / Real.sqrt (c * r)) * (4 * ENNReal.ofReal A * D))
  have hB : Measurable B := by
    unfold B
    fun_prop
  have pointwise (v₁ : Boltzmann.Velocity d) (ω : CollisionNormal d) :
      maxwellianWeight betaTime (x, v) *
        ENNReal.ofReal (collisionSpatialIncrementMajorant f h x v v₁ ω) ≤ B (v₁, ω) := by
    have factors := maxwellianWeight_mul_collisionSpatialIncrementMajorant_le
      hbase f h x v v₁ ω (ENNReal.ofReal A) D (fun u _ ↦
        ⟨source (x, u), by simpa only [maxwellianWeight] using source (x + h, u), increment u⟩)
    apply factors.trans
    dsimp only [B]
    calc
      _ ≤ (ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
          ENNReal.ofReal (2 / Real.sqrt (c * r))) * (4 * ENNReal.ofReal A * D) :=
        mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
          (collisionKernel_mul_full_weightDifference_le_time hc hr hdecay v v₁ ω))) le_rfl
      _ = _ := mul_assoc _ _ _
  have hprod := lintegral_prod
    (μ := (volume : Measure (Boltzmann.Velocity d)))
    (ν := collisionSphereMeasure d) B hB.aemeasurable
  calc
    _ ≤ maxwellianWeight betaTime (x, v) *
        (∫⁻ p : Boltzmann.Velocity d × CollisionNormal d,
          ENNReal.ofReal (collisionSpatialIncrementMajorant f h x v p.1 p.2)
          ∂((volume : Measure (Boltzmann.Velocity d)).prod (collisionSphereMeasure d))) :=
      mul_le_mul' le_rfl
        (ofReal_abs_collisionOperator_spatial_sub_le_lintegral hf h x v finiteBase finiteShift)
    _ = ∫⁻ p : Boltzmann.Velocity d × CollisionNormal d,
        maxwellianWeight betaTime (x, v) *
          ENNReal.ofReal (collisionSpatialIncrementMajorant f h x v p.1 p.2)
          ∂((volume : Measure (Boltzmann.Velocity d)).prod (collisionSphereMeasure d)) :=
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ p : Boltzmann.Velocity d × CollisionNormal d, B p
          ∂((volume : Measure (Boltzmann.Velocity d)).prod (collisionSphereMeasure d)) :=
      lintegral_mono fun p ↦ pointwise p.1 p.2
    _ = _ := by
      rw [hprod]
      dsimp only [B]
      rw [lintegral_partnerSphere_gaussian_mul]
      unfold collisionIncrementGaussianCoefficient
      ring

/-- A genuine weighted-real spatial Lipschitz hypothesis yields a finite
pointwise physical collision increment, with exact linear dependence on K. -/
theorem exp_mul_abs_collisionOperator_spatial_sub_le_of_pointwise_lipschitz
    {f : NonnegativePhaseDensity d} {betaBase betaTime betaEarlier c r A : ℝ}
    {K : ℝ≥0} (hbetaBase : 0 < betaBase) (hbase : betaBase ≤ betaTime)
    (hc : 0 < c) (hr : 0 < r) (hdecay : betaTime - betaEarlier ≤ -(c * r))
    (hf : Measurable f)
    (source : ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight betaEarlier z * f z ≤ ENNReal.ofReal A)
    (spatial : ∀ u : Boltzmann.Velocity d, LipschitzWith K
      (fun y : Boltzmann.Position d ↦ Real.exp (betaEarlier * ‖u‖ ^ 2) * (f (y, u)).toReal))
    (h x : Boltzmann.Position d) (v : Boltzmann.Velocity d)
    (finiteBase : CollisionIntegralsFinite f x v)
    (finiteShift : CollisionIntegralsFinite f (x + h) v) :
    Real.exp (betaTime * ‖v‖ ^ 2) *
        |collisionOperator f (x + h) v finiteShift - collisionOperator f x v finiteBase| ≤
      (collisionIncrementGaussianCoefficient betaBase A (c * r) d).toReal *
        (K : ℝ) * ‖h‖ := by
  have increment (u : Boltzmann.Velocity d) :
      maxwellianWeight betaEarlier (x, u) *
        ENNReal.ofReal |spatialDensityIncrement f h x u| ≤ ENNReal.ofReal ((K : ℝ) * ‖h‖) := by
    have hdist := (spatial u).dist_le_mul (x + h) x
    have hreal : Real.exp (betaEarlier * ‖u‖ ^ 2) *
        |spatialDensityIncrement f h x u| ≤ (K : ℝ) * ‖h‖ := by
      simpa only [Real.dist_eq, ← mul_sub, dist_eq_norm, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), spatialDensityIncrement, add_sub_cancel_left] using hdist
    simpa only [maxwellianWeight, ENNReal.ofReal_mul (Real.exp_nonneg _)] using
      ENNReal.ofReal_le_ofReal hreal
  have hbound := maxwellianWeight_mul_abs_collisionOperator_spatial_sub_le_of_pointwise
    hbase hc hr hdecay hf source h x v increment finiteBase finiteShift
  have hrbound := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (collisionIncrementGaussianCoefficient_ne_top hbetaBase A (c * r))
      ENNReal.ofReal_ne_top) hbound
  simpa only [ENNReal.toReal_mul, maxwellianWeight,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg K.coe_nonneg (norm_nonneg _)), mul_assoc] using hrbound

/-- At every fixed velocity the actual weighted physical Q is spatially
Lipschitz. The certificate family only names its original physical domain. -/
theorem lipschitzWith_weighted_collisionOperator_of_pointwise_spatial_lipschitz
    {f : NonnegativePhaseDensity d} {betaBase betaTime betaEarlier c r A : ℝ}
    {K : ℝ≥0} (hbetaBase : 0 < betaBase) (hbase : betaBase ≤ betaTime)
    (hc : 0 < c) (hr : 0 < r) (hdecay : betaTime - betaEarlier ≤ -(c * r))
    (hf : Measurable f)
    (source : ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight betaEarlier z * f z ≤ ENNReal.ofReal A)
    (spatial : ∀ u : Boltzmann.Velocity d, LipschitzWith K
      (fun y : Boltzmann.Position d ↦ Real.exp (betaEarlier * ‖u‖ ^ 2) * (f (y, u)).toReal))
    (v : Boltzmann.Velocity d) (finite : ∀ x : Boltzmann.Position d, CollisionIntegralsFinite f x v) :
    LipschitzWith ((collisionIncrementGaussianCoefficient betaBase A (c * r) d).toNNReal * K)
      (fun x : Boltzmann.Position d ↦
        Real.exp (betaTime * ‖v‖ ^ 2) * collisionOperator f x v (finite x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hbound := exp_mul_abs_collisionOperator_spatial_sub_le_of_pointwise_lipschitz
    hbetaBase hbase hc hr hdecay hf source spatial (x - y) y v (finite y)
      (finite (y + (x - y)))
  have hxy : y + (x - y) = x := by abel
  rw [hxy] at hbound
  simpa only [Real.dist_eq, ← mul_sub, dist_eq_norm, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), NNReal.coe_mul, ENNReal.toReal] using hbound

/-- The actual physical Q is continuous in position at every fixed velocity,
derived from the pointwise density hypotheses rather than postulated. -/
theorem continuous_collisionOperator_of_pointwise_spatial_lipschitz
    {f : NonnegativePhaseDensity d} {betaBase betaTime betaEarlier c r A : ℝ}
    {K : ℝ≥0} (hbetaBase : 0 < betaBase) (hbase : betaBase ≤ betaTime)
    (hc : 0 < c) (hr : 0 < r) (hdecay : betaTime - betaEarlier ≤ -(c * r))
    (hf : Measurable f)
    (source : ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight betaEarlier z * f z ≤ ENNReal.ofReal A)
    (spatial : ∀ u : Boltzmann.Velocity d, LipschitzWith K
      (fun y : Boltzmann.Position d ↦ Real.exp (betaEarlier * ‖u‖ ^ 2) * (f (y, u)).toReal))
    (v : Boltzmann.Velocity d) (finite : ∀ x : Boltzmann.Position d, CollisionIntegralsFinite f x v) :
    Continuous (fun x : Boltzmann.Position d ↦ collisionOperator f x v (finite x)) := by
  have hcontinuous := (lipschitzWith_weighted_collisionOperator_of_pointwise_spatial_lipschitz
    hbetaBase hbase hc hr hdecay hf source spatial v finite).continuous
  have hscaled := hcontinuous.const_mul (Real.exp (betaTime * ‖v‖ ^ 2))⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul] using hscaled

end

end Boltzmann.Estimates
