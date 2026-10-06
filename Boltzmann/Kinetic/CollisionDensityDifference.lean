module

public import Boltzmann.Kinetic.CollisionRealIntegral

/-!
# Exact differences of two actual physical collision operators

Source: locked arXiv:2408.07818v3, complete printed pages 188--189,
the actual quadratic collision equation and its linearized comparison.
This is a prerequisite for comparing genuine density iterates or
identifying a constructed limit, not a uniqueness or existence theorem.

Two SPECIFIED densities are evaluated at the same position and the
actual incoming/outgoing velocities. Their signed collision difference
has an exact four-term polarization, with one genuine density difference
in each term. Both original physical integrands are integrable BEFORE
their integrals are subtracted. The full partner-velocity times sphere
measure, positive kernel and original physical certificates are retained.

No mixed-product integrability, desired difference bound, Gaussian cap,
finite norm, representative equality or derivative is assumed. The
extended absolute-majorant integral may be infinite. This does not
construct Picard iterates, prove convergence or upgrade spatial-AE
derivative witnesses to every point.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Four exact terms with one actual real difference of the specified
densities in each term, at the same physical position and velocities. -/
def collisionDensityDifferenceIntegrand (f g : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v u : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ :=
  collisionKernel v u ω *
    (((f (x, Boltzmann.HardSphere.postVelocity v u ω)).toReal -
        (g (x, Boltzmann.HardSphere.postVelocity v u ω)).toReal) *
      (f (x, Boltzmann.HardSphere.postPartnerVelocity v u ω)).toReal +
     (g (x, Boltzmann.HardSphere.postVelocity v u ω)).toReal *
       ((f (x, Boltzmann.HardSphere.postPartnerVelocity v u ω)).toReal -
        (g (x, Boltzmann.HardSphere.postPartnerVelocity v u ω)).toReal) -
     ((f (x, v)).toReal - (g (x, v)).toReal) * (f (x, u)).toReal -
     (g (x, v)).toReal * ((f (x, u)).toReal - (g (x, u)).toReal))

/-- The literal four-term absolute majorant, with no assumed finiteness
or integrability of the mixed products. -/
def collisionDensityDifferenceMajorant (f g : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v u : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ :=
  collisionKernel v u ω *
    (|(f (x, Boltzmann.HardSphere.postVelocity v u ω)).toReal -
        (g (x, Boltzmann.HardSphere.postVelocity v u ω)).toReal| *
      (f (x, Boltzmann.HardSphere.postPartnerVelocity v u ω)).toReal +
     (g (x, Boltzmann.HardSphere.postVelocity v u ω)).toReal *
       |(f (x, Boltzmann.HardSphere.postPartnerVelocity v u ω)).toReal -
        (g (x, Boltzmann.HardSphere.postPartnerVelocity v u ω)).toReal| +
     |(f (x, v)).toReal - (g (x, v)).toReal| * (f (x, u)).toReal +
     (g (x, v)).toReal * |(f (x, u)).toReal - (g (x, u)).toReal|)

/-- Exact algebra at every actual collision point, without a norm
or integrability hypothesis. -/
theorem collisionRealIntegrand_sub_eq_densityDifference
    (f g : NonnegativePhaseDensity d) (x : Boltzmann.Position d)
    (v u : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionRealIntegrand f x v u ω - collisionRealIntegrand g x v u ω =
      collisionDensityDifferenceIntegrand f g x v u ω := by
  unfold collisionRealIntegrand collisionDensityDifferenceIntegrand
  ring

/-- The true polarized difference is bounded by its four absolute terms.
Nonnegativity of actual densities and kernel is used, not cancellation
or termwise inference from an aggregate integral identity. -/
theorem abs_collisionDensityDifferenceIntegrand_le
    (f g : NonnegativePhaseDensity d) (x : Boltzmann.Position d)
    (v u : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d) :
    |collisionDensityDifferenceIntegrand f g x v u ω| ≤
      collisionDensityDifferenceMajorant f g x v u ω := by
  have hfour (a b c e : ℝ) : |a + b - c - e| ≤ |a| + |b| + |c| + |e| := by
    calc
      _ ≤ |a + b - c| + |e| := abs_sub _ _
      _ ≤ (|a + b| + |c|) + |e| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add (abs_add_le a b) le_rfl) le_rfl
  unfold collisionDensityDifferenceIntegrand collisionDensityDifferenceMajorant
  rw [abs_mul, abs_of_nonneg (collisionKernel_nonneg v u ω)]
  apply mul_le_mul_of_nonneg_left _ (collisionKernel_nonneg v u ω)
  simpa only [abs_mul, ENNReal.abs_toReal] using hfour
    (((f (x, Boltzmann.HardSphere.postVelocity v u ω)).toReal -
        (g (x, Boltzmann.HardSphere.postVelocity v u ω)).toReal) *
      (f (x, Boltzmann.HardSphere.postPartnerVelocity v u ω)).toReal)
    ((g (x, Boltzmann.HardSphere.postVelocity v u ω)).toReal *
       ((f (x, Boltzmann.HardSphere.postPartnerVelocity v u ω)).toReal -
        (g (x, Boltzmann.HardSphere.postPartnerVelocity v u ω)).toReal))
    (((f (x, v)).toReal - (g (x, v)).toReal) * (f (x, u)).toReal)
    ((g (x, v)).toReal * ((f (x, u)).toReal - (g (x, u)).toReal))

private theorem collisionOperator_eq_productIntegral
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    {x : Boltzmann.Position d} {v : Boltzmann.Velocity d}
    (finite : CollisionIntegralsFinite f x v) :
    collisionOperator f x v finite =
      ∫ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
        collisionRealIntegrand f x v p.1 p.2
          ∂((volume : Measure (Boltzmann.Velocity d)).prod
            (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
  exact (collisionOperator_eq_iteratedIntegral hf finite).trans
    (integral_prod _ (integrable_collisionRealIntegrand hf finite)).symm

/-- Subtract the two actual physical collision integrals only after both
genuine integrability facts. No mixed-term integrability premise is needed. -/
theorem collisionOperator_sub_eq_densityDifference_integral
    {f g : NonnegativePhaseDensity d} (hf : Measurable f) (hg : Measurable g)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d)
    (finiteF : CollisionIntegralsFinite f x v) (finiteG : CollisionIntegralsFinite g x v) :
    collisionOperator f x v finiteF - collisionOperator g x v finiteG =
      ∫ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
        collisionDensityDifferenceIntegrand f g x v p.1 p.2
          ∂((volume : Measure (Boltzmann.Velocity d)).prod
            (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
  rw [collisionOperator_eq_productIntegral hf finiteF,
    collisionOperator_eq_productIntegral hg finiteG,
    ← integral_sub (integrable_collisionRealIntegrand hf finiteF)
      (integrable_collisionRealIntegrand hg finiteG)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p ↦
    collisionRealIntegrand_sub_eq_densityDifference f g x v p.1 p.2

/-- The actual real collision difference has the extended four-term
majorant. Infinity is retained until a later genuine bound is proved. -/
theorem ofReal_abs_collisionOperator_sub_le_densityDifference_lintegral
    {f g : NonnegativePhaseDensity d} (hf : Measurable f) (hg : Measurable g)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d)
    (finiteF : CollisionIntegralsFinite f x v) (finiteG : CollisionIntegralsFinite g x v) :
    ENNReal.ofReal |collisionOperator f x v finiteF - collisionOperator g x v finiteG| ≤
      ∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
        ENNReal.ofReal (collisionDensityDifferenceMajorant f g x v p.1 p.2)
          ∂((volume : Measure (Boltzmann.Velocity d)).prod
            (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
  rw [collisionOperator_sub_eq_densityDifference_integral hf hg x v finiteF finiteG]
  have hi := enorm_integral_le_lintegral_enorm
    (μ := (volume : Measure (Boltzmann.Velocity d)).prod
      (Boltzmann.HardSphere.collisionSphereMeasure d))
    (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
      collisionDensityDifferenceIntegrand f g x v p.1 p.2)
  simp only [Real.enorm_eq_ofReal_abs] at hi
  exact hi.trans (lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal
    (abs_collisionDensityDifferenceIntegrand_le f g x v p.1 p.2))

end

end Boltzmann.Kinetic
