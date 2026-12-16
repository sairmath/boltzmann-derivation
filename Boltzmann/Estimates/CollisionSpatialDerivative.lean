module

public import Boltzmann.Estimates.GaussianCollisionMoment
public import Boltzmann.Estimates.ParameterizedDerivativeMeasurable
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Genuine spatial differentiation of the physical collision integral

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the signed collision formula (1.13), (A.6), and the differentiated
collision equation in the final paragraph of Proposition A.1.

This is a GENERIC static helper. Genuine spatial derivatives at EVERY point
and a Gaussian bound on those derivatives are explicit hypotheses. They are
not inferred for the current solution from Rademacher, a totalized gradient
norm, or a spatial Lipschitz bound. No derivative continuity or velocity
continuity is required, and no new derivative measurability is assumed.

The actual four-term continuous-linear-map product rule retains both gain
and loss, the positive kernel and the full unnormalized collision sphere.
The pointwise Gaussian density cap gives finite density values before real
conversion and genuine physical gain/loss finiteness before the signed
integral identity is used. The derivative has the exact integrable envelope
4*A*B times the incoming two-particle Gaussian and actual kernel.

Joint derivative measurability follows from the original measurable density,
the genuine derivatives, and the canonical coordinate/Riesz bridge. The
parameterized integral theorem then supplies an ACTUAL HasFDerivAt of the
physical collision operator. No integral derivative, integrability, Picard
convergence, evolved everywhere derivative or full (A.5) is assumed or claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.HardSphere MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- The exact four-term spatial derivative integrand as a continuous linear
map, with the physical gain-minus-loss signs and velocities unchanged. -/
def collisionSpatialDerivativeIntegrand (q : NonnegativePhaseDensity d)
    (D : PhasePoint d → Position d →L[ℝ] ℝ)
    (x : Position d) (v v₁ : Velocity d) (ω : CollisionNormal d) : Position d →L[ℝ] ℝ :=
  collisionKernel v v₁ ω •
    (((q (x, postVelocity v v₁ ω)).toReal • D (x, postPartnerVelocity v v₁ ω) +
      (q (x, postPartnerVelocity v v₁ ω)).toReal • D (x, postVelocity v v₁ ω)) -
      ((q (x, v)).toReal • D (x, v₁) + (q (x, v₁)).toReal • D (x, v)))

/-- The ordinary product rule gives the genuine derivative of the literal
signed real integrand. Only derivatives at this actual position are used. -/
theorem hasFDerivAt_collisionRealIntegrand
    {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    (x : Position d)
    (hD : ∀ u : Velocity d, HasFDerivAt (fun y : Position d ↦ (q (y, u)).toReal) (D (x, u)) x)
    (v v₁ : Velocity d) (ω : CollisionNormal d) :
    HasFDerivAt (fun y : Position d ↦ collisionRealIntegrand q y v v₁ ω)
      (collisionSpatialDerivativeIntegrand q D x v v₁ ω) x := by
  exact ((hD (postVelocity v v₁ ω)).mul (hD (postPartnerVelocity v v₁ ω)) |>.sub
    ((hD v).mul (hD v₁))).const_mul (collisionKernel v v₁ ω)

private theorem density_toReal_le_gaussian
    {q : NonnegativePhaseDensity d} {A b : ℝ} (hA : 0 ≤ A)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (z : PhasePoint d) : (q z).toReal ≤ A * Real.exp (-b * ‖z.2‖ ^ 2) := by
  have hbound : (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfinite : q z ≠ ⊤ := ne_top_of_le_ne_top hbound (source z)
  have hreal := (ENNReal.toReal_le_toReal hfinite hbound).2 (source z)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hreal

/-- The actual CLM derivative is dominated by exactly four times one
density amplitude and one derivative amplitude. No dimension restriction,
cover or desired integral bound is used in this pointwise estimate. -/
theorem norm_collisionSpatialDerivativeIntegrand_le_gaussian
    {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    {A B b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (derivativeBound : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v v₁ : Velocity d) (ω : CollisionNormal d) :
    ‖collisionSpatialDerivativeIntegrand q D x v v₁ ω‖ ≤
      (4 * A * B * Real.exp (-b * ‖v‖ ^ 2)) *
        (collisionKernel v v₁ ω * Real.exp (-b * ‖v₁‖ ^ 2)) := by
  let g : Velocity d → ℝ := fun u ↦ Real.exp (-b * ‖u‖ ^ 2)
  have hpair (u w : Velocity d) :
      ‖(q (x, u)).toReal • D (x, w)‖ ≤ A * B * (g u * g w) := by
    rw [norm_smul, Real.norm_eq_abs, ENNReal.abs_toReal]
    calc
      _ = ‖D (x, w)‖ * (q (x, u)).toReal := mul_comm _ _
      _ ≤ (B * g w) * (A * g u) := mul_le_mul
        (derivativeBound (x, w)) (density_toReal_le_gaussian hA source (x, u))
        ENNReal.toReal_nonneg (mul_nonneg hB (Real.exp_nonneg _))
      _ = _ := by ring
  have henergy : g (postVelocity v v₁ ω) * g (postPartnerVelocity v v₁ ω) = g v * g v₁ := by
    dsimp only [g]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [← mul_add, ← mul_add, postCollision_energy v v₁ ω (CollisionNormal.norm_coe ω)]
  have hsum : ‖((q (x, postVelocity v v₁ ω)).toReal • D (x, postPartnerVelocity v v₁ ω) +
      (q (x, postPartnerVelocity v v₁ ω)).toReal • D (x, postVelocity v v₁ ω)) -
      ((q (x, v)).toReal • D (x, v₁) + (q (x, v₁)).toReal • D (x, v))‖ ≤
        4 * A * B * (g v * g v₁) := by
    calc
      _ ≤ (‖(q (x, postVelocity v v₁ ω)).toReal • D (x, postPartnerVelocity v v₁ ω)‖ +
          ‖(q (x, postPartnerVelocity v v₁ ω)).toReal • D (x, postVelocity v v₁ ω)‖) +
          (‖(q (x, v)).toReal • D (x, v₁)‖ + ‖(q (x, v₁)).toReal • D (x, v)‖) :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ (A * B * (g (postVelocity v v₁ ω) * g (postPartnerVelocity v v₁ ω)) +
          A * B * (g (postPartnerVelocity v v₁ ω) * g (postVelocity v v₁ ω))) +
          (A * B * (g v * g v₁) + A * B * (g v₁ * g v)) :=
        add_le_add (add_le_add (hpair _ _) (hpair _ _)) (add_le_add (hpair _ _) (hpair _ _))
      _ = _ := by
        rw [mul_comm (g (postPartnerVelocity v v₁ ω)) (g (postVelocity v v₁ ω)), henergy]
        ring
  calc
    _ = collisionKernel v v₁ ω *
        ‖((q (x, postVelocity v v₁ ω)).toReal • D (x, postPartnerVelocity v v₁ ω) +
          (q (x, postPartnerVelocity v v₁ ω)).toReal • D (x, postVelocity v v₁ ω)) -
          ((q (x, v)).toReal • D (x, v₁) + (q (x, v₁)).toReal • D (x, v))‖ := by
      rw [collisionSpatialDerivativeIntegrand, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (collisionKernel_nonneg _ _ _)]
    _ ≤ collisionKernel v v₁ ω * (4 * A * B * (g v * g v₁)) :=
      mul_le_mul_of_nonneg_left hsum (collisionKernel_nonneg _ _ _)
    _ = _ := by dsimp only [g]; ring

private theorem measurable_collisionSpatialDerivativeIntegrand
    {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    (hq : Measurable q) (hD : Measurable D) (x : Position d) (v : Velocity d) :
    Measurable (fun p : Velocity d × CollisionNormal d ↦
      collisionSpatialDerivativeIntegrand q D x v p.1 p.2) := by
  have hup : Measurable (fun p : Velocity d × CollisionNormal d ↦
      (x, postVelocity v p.1 p.2)) := by
    unfold postVelocity collisionCoefficient
    fun_prop
  have hpartner : Measurable (fun p : Velocity d × CollisionNormal d ↦
      (x, postPartnerVelocity v p.1 p.2)) := by
    unfold postPartnerVelocity collisionCoefficient
    fun_prop
  have hin : Measurable (fun p : Velocity d × CollisionNormal d ↦ (x, p.1)) := by fun_prop
  have hk : Measurable (fun p : Velocity d × CollisionNormal d ↦ collisionKernel v p.1 p.2) := by
    unfold collisionKernel collisionCoefficient
    fun_prop
  exact hk.smul (((hq.comp hup).ennreal_toReal.smul (hD.comp hpartner) |>.add
    ((hq.comp hpartner).ennreal_toReal.smul (hD.comp hup))).sub
      ((measurable_const (a := (q (x, v)).toReal)).smul (hD.comp hin) |>.add
        ((hq.comp hin).ennreal_toReal.smul (measurable_const (a := D (x, v))))))

/-- Differentiate the ACTUAL physical collision operator. Its physical
finiteness is derived from the Gaussian density bound; derivative measurability
and integrability are proved before the parameterized integral theorem.
Everywhere spatial derivatives remain an explicit, genuine generic hypothesis. -/
theorem hasFDerivAt_collisionOperator_of_gaussian_spatial_derivative
    {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    {A B b : ℝ} (hq : Measurable q) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hD : ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d ↦ (q (y, z.2)).toReal) (D z) z.1)
    (derivativeBound : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v : Velocity d) :
    let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
    let finite := fun y : Position d ↦ collisionIntegralsFinite_of_pointwise_gaussian A hb y
      (fun u ↦ source (y, u)) v
    Integrable (fun p : Velocity d × CollisionNormal d ↦
      collisionSpatialDerivativeIntegrand q D x v p.1 p.2) μ ∧
      HasFDerivAt (fun y : Position d ↦ collisionOperator q y v (finite y))
        (∫ p : Velocity d × CollisionNormal d,
          collisionSpatialDerivativeIntegrand q D x v p.1 p.2 ∂μ) x := by
  dsimp only
  let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
  let F : Position d → Velocity d × CollisionNormal d → ℝ := fun y p ↦
    collisionRealIntegrand q y v p.1 p.2
  let F' : Position d → Velocity d × CollisionNormal d → Position d →L[ℝ] ℝ := fun y p ↦
    collisionSpatialDerivativeIntegrand q D y v p.1 p.2
  let G : Velocity d × CollisionNormal d → ℝ := fun p ↦
    (4 * A * B * Real.exp (-b * ‖v‖ ^ 2)) *
      (collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2))
  have hfinite (y : Position d) : CollisionIntegralsFinite q y v :=
    collisionIntegralsFinite_of_pointwise_gaussian A hb y (fun u ↦ source (y, u)) v
  have hF (y : Position d) : Integrable (F y) μ := integrable_collisionRealIntegrand hq (hfinite y)
  have hDmeas : Measurable D :=
    measurable_spatialDerivativeField_of_hasFDerivAt hq.ennreal_toReal hD
  have hF'meas (y : Position d) : AEStronglyMeasurable (F' y) μ :=
    (measurable_collisionSpatialDerivativeIntegrand hq hDmeas y v).aestronglyMeasurable
  have hG : Integrable G μ := (integrable_collisionKernel_mul_gaussian hb v).const_mul _
  have hnorm (y : Position d) (p : Velocity d × CollisionNormal d) : ‖F' y p‖ ≤ G p :=
    norm_collisionSpatialDerivativeIntegrand_le_gaussian hA hB source derivativeBound y v p.1 p.2
  have hF'int : Integrable (F' x) μ := hG.mono' (hF'meas x) (Eventually.of_forall (hnorm x))
  have hder : HasFDerivAt (fun y : Position d ↦ ∫ p, F y p ∂μ) (∫ p, F' x p ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (by simp)
      (Eventually.of_forall fun y ↦ (hF y).aestronglyMeasurable) (hF x) (hF'meas x)
      (Eventually.of_forall fun p y _ ↦ hnorm y p) hG
      (Eventually.of_forall fun p y _ ↦ hasFDerivAt_collisionRealIntegrand y
        (fun u ↦ hD (y, u)) v p.1 p.2)
  refine ⟨hF'int, ?_⟩
  have heq : (fun y : Position d ↦ collisionOperator q y v (hfinite y)) =
      (fun y : Position d ↦ ∫ p, F y p ∂μ) := by
    funext y
    have h := collisionOperator_eq_iteratedIntegral hq (hfinite y)
    change collisionOperator q y v (hfinite y) =
      ∫ v₁, ∫ ω, collisionRealIntegrand q y v v₁ ω ∂collisionSphereMeasure d ∂volume at h
    exact h.trans (integral_prod _ (hF y)).symm
  rw [heq]
  exact hder

end

end Boltzmann.Estimates
