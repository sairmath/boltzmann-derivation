module

public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.Kinetic.CollisionRealIntegral

/-!
# Gaussian first moments for the actual hard-sphere collision kernel

Source: complete Definition 1.4 and Theorem 1, printed pages 5--7, and
Proposition A.1 with its complete proof, pages 188--189 of the locked paper.
These are analytic prerequisites for the Gaussian factors in (1.16) and
(A.6)--(A.10), not a proof of the time-dependent bounds in Appendix A.

The velocity first moment is bounded pointwise by a broader Gaussian and
is genuinely Bochner integrable in every finite dimension. The actual
positive-part collision kernel is then integrable against the partner
Gaussian and the ordinary, unnormalized full-sphere measure. No finiteness
of the desired integral is assumed, no hemisphere replacement is made, and
no almost-everywhere density estimate is strengthened to a fixed-position
pointwise estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Estimates

open MeasureTheory

variable {d : ℕ}

/-- An explicit Gaussian majorant for the first velocity moment. -/
theorem norm_mul_gaussian_le_half {b : ℝ} (hb : 0 < b)
    (v : Boltzmann.Velocity d) :
    ‖v‖ * Real.exp (-b * ‖v‖ ^ 2) ≤
      (1 + (b / 2)⁻¹) * Real.exp (-(b / 2) * ‖v‖ ^ 2) := by
  have hc : 0 < b / 2 := half_pos hb
  have hone : 1 ≤ Real.exp ((b / 2) * ‖v‖ ^ 2) :=
    Real.one_le_exp (mul_nonneg hc.le (sq_nonneg _))
  have hsquare : ‖v‖ ^ 2 ≤ (b / 2)⁻¹ * Real.exp ((b / 2) * ‖v‖ ^ 2) := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hc).mpr
    have hexp := Real.add_one_le_exp ((b / 2) * ‖v‖ ^ 2)
    nlinarith
  have hnorm : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
  have hbound : ‖v‖ ≤ (1 + (b / 2)⁻¹) * Real.exp ((b / 2) * ‖v‖ ^ 2) := by
    calc
      ‖v‖ ≤ 1 + ‖v‖ ^ 2 := hnorm
      _ ≤ Real.exp ((b / 2) * ‖v‖ ^ 2) +
          (b / 2)⁻¹ * Real.exp ((b / 2) * ‖v‖ ^ 2) := add_le_add hone hsquare
      _ = _ := by ring
  calc
    ‖v‖ * Real.exp (-b * ‖v‖ ^ 2) ≤
        ((1 + (b / 2)⁻¹) * Real.exp ((b / 2) * ‖v‖ ^ 2)) *
          Real.exp (-b * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)
    _ = (1 + (b / 2)⁻¹) * Real.exp (-(b / 2) * ‖v‖ ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The first Gaussian velocity moment is finite in every finite dimension. -/
theorem integrable_norm_mul_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Boltzmann.Velocity d ↦
      ‖v‖ * Real.exp (-b * ‖v‖ ^ 2)) volume := by
  apply ((integrable_gaussian (d := d) (half_pos hb)).const_mul
    (1 + (b / 2)⁻¹)).mono_nonneg (by fun_prop)
  · exact Filter.Eventually.of_forall fun v ↦
      mul_nonneg (norm_nonneg v) (Real.exp_nonneg _)
  · exact Filter.Eventually.of_forall (norm_mul_gaussian_le_half hb)

end Boltzmann.Estimates

namespace Boltzmann.Kinetic

open MeasureTheory

variable {d : ℕ}

/-- The positive part is controlled by the sum of the two speeds on the
actual unit sphere; its sign and full-sphere domain are unchanged. -/
theorem collisionKernel_le_norm_add (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionKernel v v₁ ω ≤ ‖v‖ + ‖v₁‖ := by
  apply max_le
  · calc
      Boltzmann.HardSphere.collisionCoefficient v v₁ ω ≤
          ‖v - v₁‖ * ‖(ω : Boltzmann.Velocity d)‖ := real_inner_le_norm _ _
      _ = ‖v - v₁‖ := by rw [Boltzmann.HardSphere.CollisionNormal.norm_coe, mul_one]
      _ ≤ ‖v‖ + ‖v₁‖ := norm_sub_le _ _
  · positivity

/-- Genuine joint integrability of the positive collision kernel times a
partner Gaussian, with the unnormalized full-sphere surface measure. -/
theorem integrable_collisionKernel_mul_gaussian {b : ℝ} (hb : 0 < b)
    (v : Boltzmann.Velocity d) :
    Integrable (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
      collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2))
      ((volume : Measure (Boltzmann.Velocity d)).prod
        (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
  have majorant := (Boltzmann.Estimates.integrable_gaussian (d := d) (half_pos hb)).const_mul
    (‖v‖ + (1 + (b / 2)⁻¹))
  apply (majorant.comp_fst (Boltzmann.HardSphere.collisionSphereMeasure d)).mono_nonneg
  · unfold collisionKernel Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  · exact Filter.Eventually.of_forall fun p ↦
      mul_nonneg (collisionKernel_nonneg v p.1 p.2) (Real.exp_nonneg _)
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    have hgauss : Real.exp (-b * ‖p.1‖ ^ 2) ≤
        Real.exp (-(b / 2) * ‖p.1‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg ‖p.1‖]
    calc
      collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2) ≤
          (‖v‖ + ‖p.1‖) * Real.exp (-b * ‖p.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (collisionKernel_le_norm_add v p.1 p.2)
          (Real.exp_nonneg _)
      _ = ‖v‖ * Real.exp (-b * ‖p.1‖ ^ 2) +
          ‖p.1‖ * Real.exp (-b * ‖p.1‖ ^ 2) := add_mul _ _ _
      _ ≤ ‖v‖ * Real.exp (-(b / 2) * ‖p.1‖ ^ 2) +
          (1 + (b / 2)⁻¹) * Real.exp (-(b / 2) * ‖p.1‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hgauss (norm_nonneg v))
          (Boltzmann.Estimates.norm_mul_gaussian_le_half hb p.1)
      _ = _ := by ring

/-- The corresponding nonnegative iterated integral is finite, in exactly
the velocity-then-full-sphere order used by the collision operator. -/
theorem lintegral_collisionKernel_mul_gaussian_ne_top {b : ℝ} (hb : 0 < b)
    (v : Boltzmann.Velocity d) :
    (∫⁻ v₁ : Boltzmann.Velocity d,
      ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))
        ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume) ≠ ⊤ := by
  have hint := integrable_collisionKernel_mul_gaussian hb v
  have hnonneg : ∀ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
      0 ≤ collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2) :=
    fun p ↦ mul_nonneg (collisionKernel_nonneg v p.1 p.2) (Real.exp_nonneg _)
  have hfinite := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall hnonneg)).mp hint.hasFiniteIntegral
  have hmeasurable : Measurable
      (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
        collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)) := by
    unfold collisionKernel Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hmeasurableENN : Measurable
      (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
        ENNReal.ofReal (collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp hmeasurable
  rw [lintegral_prod _ hmeasurableENN.aemeasurable] at hfinite
  simpa only [collisionKernelENNReal,
    ENNReal.ofReal_mul (collisionKernel_nonneg _ _ _)] using hfinite.ne

/-- Energy conservation identifies the entire outgoing Gaussian product
with the incoming product on every actual collision normal. -/
theorem gaussian_postCollision_product (b : ℝ)
    (v v₁ : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d) :
    ENNReal.ofReal (Real.exp (-b * ‖Boltzmann.HardSphere.postVelocity v v₁ ω‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-b * ‖Boltzmann.HardSphere.postPartnerVelocity v v₁ ω‖ ^ 2)) =
      ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add]
  congr 2
  rw [← mul_add, ← mul_add,
    Boltzmann.HardSphere.postCollision_energy v v₁ ω
      (Boltzmann.HardSphere.CollisionNormal.norm_coe ω)]

/-- An explicit pointwise Gaussian bound at one position dominates the
actual gain integrand. It is not deduced from a phase-space essential bound. -/
theorem collisionGainIntegrand_le_gaussian {f : NonnegativePhaseDensity d}
    (A b : ℝ) (x : Boltzmann.Position d)
    (bound : ∀ w : Boltzmann.Velocity d,
      f (x, w) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖w‖ ^ 2)))
    (v v₁ : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionGainIntegrand f x v v₁ ω ≤
      (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
        (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))) := by
  calc
    collisionGainIntegrand f x v v₁ ω ≤
        collisionKernelENNReal v v₁ ω *
          (ENNReal.ofReal A * ENNReal.ofReal
            (Real.exp (-b * ‖Boltzmann.HardSphere.postVelocity v v₁ ω‖ ^ 2))) *
          (ENNReal.ofReal A * ENNReal.ofReal
            (Real.exp (-b * ‖Boltzmann.HardSphere.postPartnerVelocity v v₁ ω‖ ^ 2))) :=
      mul_le_mul' (mul_le_mul_right (bound _) _) (bound _)
    _ = (ENNReal.ofReal A ^ 2 *
        (ENNReal.ofReal (Real.exp (-b * ‖Boltzmann.HardSphere.postVelocity v v₁ ω‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (-b * ‖Boltzmann.HardSphere.postPartnerVelocity v v₁ ω‖ ^ 2)))) *
        collisionKernelENNReal v v₁ ω := by ring
    _ = _ := by rw [gaussian_postCollision_product]; ring

/-- The same explicit bound dominates the loss integrand with exactly the
same finite Gaussian majorant as the gain integrand. -/
theorem collisionLossIntegrand_le_gaussian {f : NonnegativePhaseDensity d}
    (A b : ℝ) (x : Boltzmann.Position d)
    (bound : ∀ w : Boltzmann.Velocity d,
      f (x, w) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖w‖ ^ 2)))
    (v v₁ : Boltzmann.Velocity d) (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionLossIntegrand f x v v₁ ω ≤
      (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
        (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))) := by
  calc
    collisionLossIntegrand f x v v₁ ω ≤
        collisionKernelENNReal v v₁ ω *
          (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
          (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))) :=
      mul_le_mul' (mul_le_mul_right (bound _) _) (bound _)
    _ = _ := by ring

/-- A pointwise-at-position Gaussian estimate supplies both actual collision
integral finiteness fields. The premise bounds density values, not integrals;
it is not asserted to follow at every position from an essential bound. -/
theorem collisionIntegralsFinite_of_pointwise_gaussian {f : NonnegativePhaseDensity d}
    (A : ℝ) {b : ℝ} (hb : 0 < b) (x : Boltzmann.Position d)
    (bound : ∀ w : Boltzmann.Velocity d,
      f (x, w) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖w‖ ^ 2)))
    (v : Boltzmann.Velocity d) : CollisionIntegralsFinite f x v := by
  let C := ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have finite : (∫⁻ v₁ : Boltzmann.Velocity d,
      ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        C * (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
        ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume) < ⊤ := by
    simp_rw [lintegral_const_mul' C _ hC]
    exact ENNReal.mul_lt_top hC.lt_top
      (lintegral_collisionKernel_mul_gaussian_ne_top hb v).lt_top
  constructor
  · exact (lt_of_le_of_lt
      (lintegral_mono fun v₁ ↦ lintegral_mono fun ω ↦
        collisionGainIntegrand_le_gaussian A b x bound v v₁ ω) finite).ne
  · exact (lt_of_le_of_lt
      (lintegral_mono fun v₁ ↦ lintegral_mono fun ω ↦
        collisionLossIntegrand_le_gaussian A b x bound v v₁ ω) finite).ne

end Boltzmann.Kinetic

end
