module

public import Boltzmann.Kinetic.CollisionRealIntegral

/-!
# Exact spatial translation increments of the actual collision operator

Source: complete locked arXiv:2408.07818v3 Appendix A, printed pages
188--189. This is a non-circular prerequisite for a spatial-translation
argument, NOT a propagation theorem. The existing source essential bound
can bound a weighted essential translation difference without assuming a
finite ordinary Bol norm, but the corresponding dynamical comparison and
representative-regularity conclusion are not established here.

The actual signed collision difference is polarized into four terms, each
containing one actual spatial density increment. Joint integrability of
the original two collision integrands is derived from the supplied physical
collision-finiteness certificates before subtracting their integrals.
An extended nonnegative integral of the four absolute terms bounds the
actual real collision difference; that majorant may be infinite.

No individual mixed product is assumed integrable, and no desired finite
translation modulus, evolved spatial regularity, velocity regularity or
ordinary norm is assumed. The full unnormalized sphere, positive kernel,
actual post-collision velocities and original density are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The actual real density increment under spatial translation by `h`. -/
def spatialDensityIncrement (f : NonnegativePhaseDensity d)
    (h x : Boltzmann.Position d) (v : Boltzmann.Velocity d) : ℝ :=
  (f (x + h, v)).toReal - (f (x, v)).toReal

/-- Exact four-term polarization, with one spatial increment in each term. -/
def collisionSpatialIncrementIntegrand (f : NonnegativePhaseDensity d)
    (h x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ :=
  collisionKernel v v₁ ω *
    (spatialDensityIncrement f h x (Boltzmann.HardSphere.postVelocity v v₁ ω) *
        (f (x + h, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)).toReal +
      (f (x, Boltzmann.HardSphere.postVelocity v v₁ ω)).toReal *
        spatialDensityIncrement f h x (Boltzmann.HardSphere.postPartnerVelocity v v₁ ω) -
      spatialDensityIncrement f h x v * (f (x + h, v₁)).toReal -
      (f (x, v)).toReal * spatialDensityIncrement f h x v₁)

/-- The genuine four-term absolute majorant is linear in spatial increments;
its extended integral is allowed to be infinite. -/
def collisionSpatialIncrementMajorant (f : NonnegativePhaseDensity d)
    (h x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ :=
  collisionKernel v v₁ ω *
    (|spatialDensityIncrement f h x (Boltzmann.HardSphere.postVelocity v v₁ ω)| *
        (f (x + h, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)).toReal +
      (f (x, Boltzmann.HardSphere.postVelocity v v₁ ω)).toReal *
        |spatialDensityIncrement f h x (Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)| +
      |spatialDensityIncrement f h x v| * (f (x + h, v₁)).toReal +
      (f (x, v)).toReal * |spatialDensityIncrement f h x v₁|)

/-- Exact pointwise polarization of the original signed integrands. -/
theorem collisionRealIntegrand_spatial_sub_eq
    (f : NonnegativePhaseDensity d) (h x : Boltzmann.Position d)
    (v v₁ : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionRealIntegrand f (x + h) v v₁ ω - collisionRealIntegrand f x v v₁ ω =
      collisionSpatialIncrementIntegrand f h x v v₁ ω := by
  unfold collisionRealIntegrand collisionSpatialIncrementIntegrand spatialDensityIncrement
  ring

private theorem abs_add_sub_sub_le (a b c e : ℝ) :
    |a + b - c - e| ≤ |a| + |b| + |c| + |e| := by
  calc
    _ ≤ |a + b - c| + |e| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (a + b - c) 0 e
    _ ≤ (|a + b| + |c|) + |e| := by
      apply add_le_add _ le_rfl
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (a + b) 0 c
    _ ≤ _ := add_le_add (add_le_add (abs_add_le a b) le_rfl) le_rfl

/-- The actual polarized integrand is bounded by its four linear-in-increment
absolute terms, using nonnegativity of the actual kernel and real densities. -/
theorem abs_collisionSpatialIncrementIntegrand_le
    (f : NonnegativePhaseDensity d) (h x : Boltzmann.Position d)
    (v v₁ : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d) :
    |collisionSpatialIncrementIntegrand f h x v v₁ ω| ≤
      collisionSpatialIncrementMajorant f h x v v₁ ω := by
  unfold collisionSpatialIncrementIntegrand collisionSpatialIncrementMajorant
  rw [abs_mul, abs_of_nonneg (collisionKernel_nonneg v v₁ ω)]
  apply mul_le_mul_of_nonneg_left _ (collisionKernel_nonneg v v₁ ω)
  simpa only [abs_mul, ENNReal.abs_toReal] using abs_add_sub_sub_le
    (spatialDensityIncrement f h x (Boltzmann.HardSphere.postVelocity v v₁ ω) *
      (f (x + h, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)).toReal)
    ((f (x, Boltzmann.HardSphere.postVelocity v v₁ ω)).toReal *
      spatialDensityIncrement f h x (Boltzmann.HardSphere.postPartnerVelocity v v₁ ω))
    (spatialDensityIncrement f h x v * (f (x + h, v₁)).toReal)
    ((f (x, v)).toReal * spatialDensityIncrement f h x v₁)

private theorem collisionOperator_eq_integral_prod
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    {x : Boltzmann.Position d} {v : Boltzmann.Velocity d}
    (finite : CollisionIntegralsFinite f x v) :
    collisionOperator f x v finite =
      ∫ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
        collisionRealIntegrand f x v p.1 p.2
          ∂((volume : Measure (Boltzmann.Velocity d)).prod
            (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
  have h := collisionOperator_eq_iteratedIntegral hf finite
  change collisionOperator f x v finite =
    ∫ v₁, ∫ ω, collisionRealIntegrand f x v v₁ ω
      ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume at h
  exact h.trans (integral_prod _ (integrable_collisionRealIntegrand hf finite)).symm

/-- The actual real collision increment is the integral of the four-term
polarization. Original integrability justifies subtraction before rewriting. -/
theorem collisionOperator_spatial_sub_eq_integral
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (h x : Boltzmann.Position d) (v : Boltzmann.Velocity d)
    (finiteBase : CollisionIntegralsFinite f x v)
    (finiteShift : CollisionIntegralsFinite f (x + h) v) :
    collisionOperator f (x + h) v finiteShift - collisionOperator f x v finiteBase =
      ∫ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
        collisionSpatialIncrementIntegrand f h x v p.1 p.2
          ∂((volume : Measure (Boltzmann.Velocity d)).prod
            (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
  rw [collisionOperator_eq_integral_prod hf finiteShift,
    collisionOperator_eq_integral_prod hf finiteBase,
    ← integral_sub (integrable_collisionRealIntegrand hf finiteShift)
      (integrable_collisionRealIntegrand hf finiteBase)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p ↦ collisionRealIntegrand_spatial_sub_eq f h x v p.1 p.2

/-- A non-circular extended bound for the actual collision translation
difference. No separate integrability of the mixed absolute terms is assumed. -/
theorem ofReal_abs_collisionOperator_spatial_sub_le_lintegral
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (h x : Boltzmann.Position d) (v : Boltzmann.Velocity d)
    (finiteBase : CollisionIntegralsFinite f x v)
    (finiteShift : CollisionIntegralsFinite f (x + h) v) :
    ENNReal.ofReal |collisionOperator f (x + h) v finiteShift -
        collisionOperator f x v finiteBase| ≤
      ∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
        ENNReal.ofReal (collisionSpatialIncrementMajorant f h x v p.1 p.2)
          ∂((volume : Measure (Boltzmann.Velocity d)).prod
            (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
  rw [collisionOperator_spatial_sub_eq_integral hf h x v finiteBase finiteShift]
  have hintegral := enorm_integral_le_lintegral_enorm
    (μ := (volume : Measure (Boltzmann.Velocity d)).prod
      (Boltzmann.HardSphere.collisionSphereMeasure d))
    (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
      collisionSpatialIncrementIntegrand f h x v p.1 p.2)
  simp only [Real.enorm_eq_ofReal_abs] at hintegral
  exact hintegral.trans (lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal
    (abs_collisionSpatialIncrementIntegrand_le f h x v p.1 p.2))

end

end Boltzmann.Kinetic
