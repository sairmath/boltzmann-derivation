module

public import Boltzmann.Estimates.GaussianCollisionMoment
public import Boltzmann.Estimates.ParameterizedDerivativeMeasurable
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Genuine spatial differentiation of the physical gain

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual gain in (1.13), (A.6), and the differentiated
collision argument after (A.10). This is a generic static prerequisite.

Genuine spatial derivatives at EVERY point and Gaussian bounds on the
density and derivative remain explicit. No derivative continuity or
velocity continuity is assumed, and no evolved everywhere derivative is
inferred from an almost-everywhere or totalized derivative statement.

The gain is treated independently of signed gain-minus-loss. Its exact
two-term CLM product rule has the envelope 2*A*B times the original
incoming two-particle Gaussian and positive kernel. Pointwise density
finiteness precedes real bounds. Genuine physical gain finiteness and
real product integrability precede the exact physical integral identity.
Joint derivative measurability is derived, then the integrable derivative
envelope justifies differentiation under the FULL unnormalized sphere
times partner-velocity measure. No term is inferred from an aggregate
signed derivative, and no time iteration or full (A.5) is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.HardSphere MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- The literal two-term spatial derivative integrand of physical gain. -/
def collisionGainSpatialDerivativeIntegrand (q : NonnegativePhaseDensity d)
    (D : PhasePoint d → Position d →L[ℝ] ℝ)
    (x : Position d) (v v₁ : Velocity d) (ω : CollisionNormal d) : Position d →L[ℝ] ℝ :=
  collisionKernel v v₁ ω •
    ((q (x, postVelocity v v₁ ω)).toReal • D (x, postPartnerVelocity v v₁ ω) +
      (q (x, postPartnerVelocity v v₁ ω)).toReal • D (x, postVelocity v v₁ ω))

/-- Differentiate the actual real gain integrand by its own product rule. -/
theorem hasFDerivAt_collisionGainRealIntegrand
    {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    (x : Position d)
    (hD : ∀ u : Velocity d, HasFDerivAt (fun y : Position d ↦ (q (y, u)).toReal) (D (x, u)) x)
    (v v₁ : Velocity d) (ω : CollisionNormal d) :
    HasFDerivAt (fun y : Position d ↦ collisionGainRealIntegrand q y v v₁ ω)
      (collisionGainSpatialDerivativeIntegrand q D x v v₁ ω) x := by
  simpa only [collisionGainRealIntegrand, collisionGainSpatialDerivativeIntegrand,
    Pi.mul_apply, mul_assoc] using
    ((hD (postVelocity v v₁ ω)).mul (hD (postPartnerVelocity v v₁ ω))).const_mul
      (collisionKernel v v₁ ω)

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

/-- Exact two-term Gaussian envelope, with one density amplitude and one
derivative amplitude. The actual kernel and outgoing velocities are retained. -/
theorem norm_collisionGainSpatialDerivativeIntegrand_le_gaussian
    {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    {A B b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (derivativeBound : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v v₁ : Velocity d) (ω : CollisionNormal d) :
    ‖collisionGainSpatialDerivativeIntegrand q D x v v₁ ω‖ ≤
      (2 * A * B * Real.exp (-b * ‖v‖ ^ 2)) *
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
  have hsum : ‖(q (x, postVelocity v v₁ ω)).toReal • D (x, postPartnerVelocity v v₁ ω) +
      (q (x, postPartnerVelocity v v₁ ω)).toReal • D (x, postVelocity v v₁ ω)‖ ≤
        2 * A * B * (g v * g v₁) := by
    calc
      _ ≤ ‖(q (x, postVelocity v v₁ ω)).toReal • D (x, postPartnerVelocity v v₁ ω)‖ +
          ‖(q (x, postPartnerVelocity v v₁ ω)).toReal • D (x, postVelocity v v₁ ω)‖ := norm_add_le _ _
      _ ≤ A * B * (g (postVelocity v v₁ ω) * g (postPartnerVelocity v v₁ ω)) +
          A * B * (g (postPartnerVelocity v v₁ ω) * g (postVelocity v v₁ ω)) :=
        add_le_add (hpair _ _) (hpair _ _)
      _ = _ := by
        rw [mul_comm (g (postPartnerVelocity v v₁ ω)) (g (postVelocity v v₁ ω)), henergy]
        ring
  calc
    _ = collisionKernel v v₁ ω *
        ‖(q (x, postVelocity v v₁ ω)).toReal • D (x, postPartnerVelocity v v₁ ω) +
          (q (x, postPartnerVelocity v v₁ ω)).toReal • D (x, postVelocity v v₁ ω)‖ := by
      rw [collisionGainSpatialDerivativeIntegrand, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (collisionKernel_nonneg _ _ _)]
    _ ≤ collisionKernel v v₁ ω * (2 * A * B * (g v * g v₁)) :=
      mul_le_mul_of_nonneg_left hsum (collisionKernel_nonneg _ _ _)
    _ = _ := by dsimp only [g]; ring

private theorem measurable_collisionGainSpatialDerivativeIntegrand
    {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    (hq : Measurable q) (hD : Measurable D) (x : Position d) (v : Velocity d) :
    Measurable (fun p : Velocity d × CollisionNormal d ↦
      collisionGainSpatialDerivativeIntegrand q D x v p.1 p.2) := by
  have hup : Measurable (fun p : Velocity d × CollisionNormal d ↦
      (x, postVelocity v p.1 p.2)) := by
    unfold postVelocity collisionCoefficient
    fun_prop
  have hpartner : Measurable (fun p : Velocity d × CollisionNormal d ↦
      (x, postPartnerVelocity v p.1 p.2)) := by
    unfold postPartnerVelocity collisionCoefficient
    fun_prop
  have hk : Measurable (fun p : Velocity d × CollisionNormal d ↦ collisionKernel v p.1 p.2) := by
    unfold collisionKernel collisionCoefficient
    fun_prop
  exact hk.smul (((hq.comp hup).ennreal_toReal.smul (hD.comp hpartner)).add
    ((hq.comp hpartner).ennreal_toReal.smul (hD.comp hup)))

/-- The ACTUAL finite gain has the CLM-integral spatial derivative. Both
value and derivative product integrabilities are derived independently
before the physical identity and parameterized differentiation are used. -/
theorem hasFDerivAt_collisionGain_of_gaussian_spatial_derivative
    {q : NonnegativePhaseDensity d} {D : PhasePoint d → Position d →L[ℝ] ℝ}
    {A B b : ℝ} (hq : Measurable q) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hD : ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d ↦ (q (y, z.2)).toReal) (D z) z.1)
    (derivativeBound : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v : Velocity d) :
    let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
    collisionGain q x v ≠ ⊤ ∧
      Integrable (fun p : Velocity d × CollisionNormal d ↦ collisionGainRealIntegrand q x v p.1 p.2) μ ∧
      Integrable (fun p : Velocity d × CollisionNormal d ↦
        collisionGainSpatialDerivativeIntegrand q D x v p.1 p.2) μ ∧
      HasFDerivAt (fun y : Position d ↦ (collisionGain q y v).toReal)
        (∫ p : Velocity d × CollisionNormal d,
          collisionGainSpatialDerivativeIntegrand q D x v p.1 p.2 ∂μ) x := by
  dsimp only
  let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
  let F : Position d → Velocity d × CollisionNormal d → ℝ := fun y p ↦
    collisionGainRealIntegrand q y v p.1 p.2
  let F' : Position d → Velocity d × CollisionNormal d → Position d →L[ℝ] ℝ := fun y p ↦
    collisionGainSpatialDerivativeIntegrand q D y v p.1 p.2
  let G : Velocity d × CollisionNormal d → ℝ := fun p ↦
    (2 * A * B * Real.exp (-b * ‖v‖ ^ 2)) *
      (collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2))
  have hfinite (y : Position d) : CollisionIntegralsFinite q y v :=
    collisionIntegralsFinite_of_pointwise_gaussian A hb y (fun u ↦ source (y, u)) v
  have hF (y : Position d) : Integrable (F y) μ := integrable_collisionGainRealIntegrand hq (hfinite y)
  have hDmeas : Measurable D :=
    measurable_spatialDerivativeField_of_hasFDerivAt hq.ennreal_toReal hD
  have hF'meas (y : Position d) : AEStronglyMeasurable (F' y) μ :=
    (measurable_collisionGainSpatialDerivativeIntegrand hq hDmeas y v).aestronglyMeasurable
  have hG : Integrable G μ := (integrable_collisionKernel_mul_gaussian hb v).const_mul _
  have hnorm (y : Position d) (p : Velocity d × CollisionNormal d) : ‖F' y p‖ ≤ G p :=
    norm_collisionGainSpatialDerivativeIntegrand_le_gaussian hA hB source derivativeBound y v p.1 p.2
  have hF'int : Integrable (F' x) μ := hG.mono' (hF'meas x) (Eventually.of_forall (hnorm x))
  have hder : HasFDerivAt (fun y : Position d ↦ ∫ p, F y p ∂μ) (∫ p, F' x p ∂μ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (by simp)
      (Eventually.of_forall fun y ↦ (hF y).aestronglyMeasurable) (hF x) (hF'meas x)
      (Eventually.of_forall fun p y _ ↦ hnorm y p) hG
      (Eventually.of_forall fun p y _ ↦ hasFDerivAt_collisionGainRealIntegrand y
        (fun u ↦ hD (y, u)) v p.1 p.2)
  refine ⟨(hfinite x).gain_ne_top, hF x, hF'int, ?_⟩
  have heq : (fun y : Position d ↦ (collisionGain q y v).toReal) =
      (fun y : Position d ↦ ∫ p, F y p ∂μ) := by
    funext y
    exact (collisionGain_toReal_eq_iteratedIntegral hq (hfinite y)).trans (integral_prod _ (hF y)).symm
  rw [heq]
  exact hder

end

end Boltzmann.Estimates
