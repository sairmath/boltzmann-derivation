module

public import Boltzmann.Estimates.CollisionGainLossParameterizedDerivative

/-!
# Differences of genuine physical gain and frequency derivatives

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the physical gain/loss in (1.13) and differentiated collision
argument following (A.10). This is a static comparison of two genuinely
differentiable inputs, not differentiability of a limit or a Cauchy theorem.

Each gain derivative product is differentiated and integrated separately by
the existing physical theorem, which derives density finiteness, actual
value and derivative product L1, and derivative-field measurability. Only
after BOTH individual derivative integrabilities are available is their
integral difference rewritten as the integral of their difference.

The gain comparison polarizes BOTH product-rule terms into density
difference times derivative and density times derivative difference.
Their exact coefficient is 2*A*Gamma+2*B*Delta, times the conserved incoming
Gaussian and actual positive kernel. Frequency is independently linear,
with coefficient Gamma and no incoming density factor. The full original
unnormalized sphere and partner measure remain unchanged. No termwise
facts are inferred from a signed gain-minus-loss aggregate, no mixed L1
or desired stability estimate is assumed, and no derivative continuity,
velocity regularity, evolution, or ordinary Bol norm is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.HardSphere MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem density_real_gaussian_bound
    {q : NonnegativePhaseDensity d} {A b : ℝ} (hA : 0 ≤ A)
    (source : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (z : PhasePoint d) : (q z).toReal ≤ A * Real.exp (-b * ‖z.2‖ ^ 2) := by
  have hbound : ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hfinite : q z ≠ ⊤ := ne_top_of_le_ne_top hbound (source z)
  have hreal := (ENNReal.toReal_le_toReal hfinite hbound).2 (source z)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hreal

private theorem norm_gain_derivative_integrand_sub_le
    {q r : NonnegativePhaseDensity d}
    {D E : PhasePoint d → Position d →L[ℝ] ℝ} {A B Delta Gamma b : ℝ}
    (hA : 0 ≤ A) (hDelta : 0 ≤ Delta) (hGamma : 0 ≤ Gamma)
    (sourceR : ∀ z : PhasePoint d,
      r z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (Dcap : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (densityDifference : ∀ z : PhasePoint d,
      |(q z).toReal - (r z).toReal| ≤ Delta * Real.exp (-b * ‖z.2‖ ^ 2))
    (derivativeDifference : ∀ z : PhasePoint d,
      ‖D z - E z‖ ≤ Gamma * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v v₁ : Velocity d) (ω : CollisionNormal d) :
    ‖collisionGainSpatialDerivativeIntegrand q D x v v₁ ω -
      collisionGainSpatialDerivativeIntegrand r E x v v₁ ω‖ ≤
      ((2 * A * Gamma + 2 * B * Delta) * Real.exp (-b * ‖v‖ ^ 2)) *
        (collisionKernel v v₁ ω * Real.exp (-b * ‖v₁‖ ^ 2)) := by
  let g : Velocity d → ℝ := fun u => Real.exp (-b * ‖u‖ ^ 2)
  have hpair (u w : Velocity d) :
      ‖(q (x,u)).toReal • D (x,w) - (r (x,u)).toReal • E (x,w)‖ ≤
        (A * Gamma + B * Delta) * (g u * g w) := by
    calc
      _ = ‖((q (x,u)).toReal - (r (x,u)).toReal) • D (x,w) +
          (r (x,u)).toReal • (D (x,w) - E (x,w))‖ := by
        congr 1
        rw [sub_smul (q (x,u)).toReal (r (x,u)).toReal (D (x,w)),
          smul_sub (r (x,u)).toReal (D (x,w)) (E (x,w))]
        abel
      _ ≤ ‖((q (x,u)).toReal - (r (x,u)).toReal) • D (x,w)‖ +
          ‖(r (x,u)).toReal • (D (x,w) - E (x,w))‖ := norm_add_le _ _
      _ = |(q (x,u)).toReal - (r (x,u)).toReal| * ‖D (x,w)‖ +
          ‖D (x,w) - E (x,w)‖ * (r (x,u)).toReal := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ENNReal.abs_toReal]
        ring
      _ ≤ (Delta * g u) * (B * g w) + (Gamma * g w) * (A * g u) :=
        add_le_add
          (mul_le_mul (densityDifference (x,u)) (Dcap (x,w))
            (norm_nonneg _) (mul_nonneg hDelta (Real.exp_nonneg _)))
          (mul_le_mul (derivativeDifference (x,w)) (density_real_gaussian_bound hA sourceR (x,u))
            ENNReal.toReal_nonneg (mul_nonneg hGamma (Real.exp_nonneg _)))
      _ = _ := by ring
  have henergy : g (postVelocity v v₁ ω) * g (postPartnerVelocity v v₁ ω) = g v * g v₁ := by
    dsimp only [g]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [← mul_add, ← mul_add, postCollision_energy v v₁ ω (CollisionNormal.norm_coe ω)]
  have hsum :
      ‖((q (x,postVelocity v v₁ ω)).toReal • D (x,postPartnerVelocity v v₁ ω) +
          (q (x,postPartnerVelocity v v₁ ω)).toReal • D (x,postVelocity v v₁ ω)) -
        ((r (x,postVelocity v v₁ ω)).toReal • E (x,postPartnerVelocity v v₁ ω) +
          (r (x,postPartnerVelocity v v₁ ω)).toReal • E (x,postVelocity v v₁ ω))‖ ≤
        (2 * A * Gamma + 2 * B * Delta) * (g v * g v₁) := by
    calc
      _ = ‖((q (x,postVelocity v v₁ ω)).toReal • D (x,postPartnerVelocity v v₁ ω) -
          (r (x,postVelocity v v₁ ω)).toReal • E (x,postPartnerVelocity v v₁ ω)) +
          ((q (x,postPartnerVelocity v v₁ ω)).toReal • D (x,postVelocity v v₁ ω) -
          (r (x,postPartnerVelocity v v₁ ω)).toReal • E (x,postVelocity v v₁ ω))‖ := by
        congr 1
        abel
      _ ≤ _ := (norm_add_le _ _).trans (by
        have h := add_le_add (hpair (postVelocity v v₁ ω) (postPartnerVelocity v v₁ ω))
          (hpair (postPartnerVelocity v v₁ ω) (postVelocity v v₁ ω))
        refine h.trans_eq ?_
        rw [mul_comm (g (postPartnerVelocity v v₁ ω)) (g (postVelocity v v₁ ω)), henergy]
        ring)
  unfold collisionGainSpatialDerivativeIntegrand
  rw [← smul_sub (collisionKernel v v₁ ω)
    ((q (x,postVelocity v v₁ ω)).toReal • D (x,postPartnerVelocity v v₁ ω) +
      (q (x,postPartnerVelocity v v₁ ω)).toReal • D (x,postVelocity v v₁ ω))
    ((r (x,postVelocity v v₁ ω)).toReal • E (x,postPartnerVelocity v v₁ ω) +
      (r (x,postPartnerVelocity v v₁ ω)).toReal • E (x,postVelocity v v₁ ω)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (collisionKernel_nonneg _ _ _)]
  calc
    _ ≤ collisionKernel v v₁ ω * ((2 * A * Gamma + 2 * B * Delta) * (g v * g v₁)) :=
      mul_le_mul_of_nonneg_left hsum (collisionKernel_nonneg _ _ _)
    _ = _ := by dsimp only [g]; ring

/-- Difference of the two ACTUAL gain derivative integrals. Both physical
derivative products are genuinely integrable before subtraction; the
two product-rule polarizations give the exact 2*A*Gamma+2*B*Delta factor. -/
theorem norm_collisionGainSpatialDerivativeIntegral_sub_le_gaussian
    {q r : NonnegativePhaseDensity d}
    {D E : PhasePoint d → Position d →L[ℝ] ℝ} {A B Delta Gamma b : ℝ}
    (hq : Measurable q) (hr : Measurable r) (hb : 0 < b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hDelta : 0 ≤ Delta) (hGamma : 0 ≤ Gamma)
    (sourceQ : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (sourceR : ∀ z : PhasePoint d,
      r z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hD : ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d => (q (y,z.2)).toReal) (D z) z.1)
    (hE : ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d => (r (y,z.2)).toReal) (E z) z.1)
    (Dcap : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (Ecap : ∀ z : PhasePoint d, ‖E z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (densityDifference : ∀ z : PhasePoint d,
      |(q z).toReal - (r z).toReal| ≤ Delta * Real.exp (-b * ‖z.2‖ ^ 2))
    (derivativeDifference : ∀ z : PhasePoint d,
      ‖D z - E z‖ ≤ Gamma * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v : Velocity d) :
    let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
    ‖(∫ p : Velocity d × CollisionNormal d,
        collisionGainSpatialDerivativeIntegrand q D x v p.1 p.2 ∂μ) -
      (∫ p : Velocity d × CollisionNormal d,
        collisionGainSpatialDerivativeIntegrand r E x v p.1 p.2 ∂μ)‖ ≤
      ((2 * A * Gamma + 2 * B * Delta) * Real.exp (-b * ‖v‖ ^ 2)) *
        ∫ p : Velocity d × CollisionNormal d,
          collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2) ∂μ := by
  dsimp only
  have hqPhysical := hasFDerivAt_collisionGain_of_gaussian_spatial_derivative
    hq hb hA hB sourceQ hD Dcap x v
  have hrPhysical := hasFDerivAt_collisionGain_of_gaussian_spatial_derivative
    hr hb hA hB sourceR hE Ecap x v
  rw [← integral_sub hqPhysical.2.2.1 hrPhysical.2.2.1]
  calc
    _ ≤ ∫ p : Velocity d × CollisionNormal d,
        ((2 * A * Gamma + 2 * B * Delta) * Real.exp (-b * ‖v‖ ^ 2)) *
          (collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2))
            ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) :=
      norm_integral_le_of_norm_le ((integrable_collisionKernel_mul_gaussian hb v).const_mul _)
        (Eventually.of_forall fun p => norm_gain_derivative_integrand_sub_le
          hA hDelta hGamma sourceR Dcap densityDifference derivativeDifference x v p.1 p.2)
    _ = _ := integral_const_mul _ _

/-- Frequency is independently linear in the genuine derivative field.
Its two individual physical derivative integrabilities precede integral
subtraction. The bound has no density difference or incoming density factor. -/
theorem norm_collisionLossFrequencySpatialDerivativeIntegral_sub_le_gaussian
    {q r : NonnegativePhaseDensity d}
    {D E : PhasePoint d → Position d →L[ℝ] ℝ} {A B Gamma b : ℝ}
    (hq : Measurable q) (hr : Measurable r) (hb : 0 < b)
    (sourceQ : ∀ z : PhasePoint d,
      q z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (sourceR : ∀ z : PhasePoint d,
      r z ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖z.2‖ ^ 2)))
    (hD : ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d => (q (y,z.2)).toReal) (D z) z.1)
    (hE : ∀ z : PhasePoint d,
      HasFDerivAt (fun y : Position d => (r (y,z.2)).toReal) (E z) z.1)
    (Dcap : ∀ z : PhasePoint d, ‖D z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (Ecap : ∀ z : PhasePoint d, ‖E z‖ ≤ B * Real.exp (-b * ‖z.2‖ ^ 2))
    (derivativeDifference : ∀ z : PhasePoint d,
      ‖D z - E z‖ ≤ Gamma * Real.exp (-b * ‖z.2‖ ^ 2))
    (x : Position d) (v : Velocity d) :
    let μ := (volume : Measure (Velocity d)).prod (collisionSphereMeasure d)
    ‖(∫ p : Velocity d × CollisionNormal d,
        collisionLossFrequencySpatialDerivativeIntegrand D x v p.1 p.2 ∂μ) -
      (∫ p : Velocity d × CollisionNormal d,
        collisionLossFrequencySpatialDerivativeIntegrand E x v p.1 p.2 ∂μ)‖ ≤
      Gamma * ∫ p : Velocity d × CollisionNormal d,
        collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2) ∂μ := by
  dsimp only
  have hqPhysical := hasFDerivAt_collisionLossFrequency_of_gaussian_spatial_derivative
    hq hb sourceQ hD Dcap x v
  have hrPhysical := hasFDerivAt_collisionLossFrequency_of_gaussian_spatial_derivative
    hr hb sourceR hE Ecap x v
  rw [← integral_sub hqPhysical.2.2.1 hrPhysical.2.2.1]
  calc
    _ ≤ ∫ p : Velocity d × CollisionNormal d,
        Gamma * (collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2))
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) := by
      apply norm_integral_le_of_norm_le ((integrable_collisionKernel_mul_gaussian hb v).const_mul _)
      apply Eventually.of_forall
      intro p
      simpa only [collisionLossFrequencySpatialDerivativeIntegrand, smul_sub] using
        norm_collisionLossFrequencySpatialDerivativeIntegrand_le_gaussian
          derivativeDifference x v p.1 p.2
    _ = _ := integral_const_mul _ _

end

end Boltzmann.Estimates
