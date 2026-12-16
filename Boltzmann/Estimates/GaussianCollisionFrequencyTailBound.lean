module

public import Boltzmann.Estimates.GaussianCollisionMoment
public import Boltzmann.Estimates.CollisionLocalizationIntegral
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Linear Gaussian collision frequency and the exact tail-square bound

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual positive collision kernel in (1.13) and the
Gaussian/time-gap argument after (A.7). The literal real moment uses
partner-velocity volume times the full unnormalized collision sphere.

Its linear growth follows from genuine Gaussian product integrability
and an exact real/extended Gaussian-mass identity. The broader partner
Gaussian at b/2 defines a FIXED finite kernel-moment coefficient; it is
not a change of an iteration weight or a new reserve spent each step.

The factor r is retained before bounding the square of the moment.
This yields a bound valid even at r=0, without introducing a spurious
inverse-time singularity. No density derivative, iteration invariant,
Cauchy convergence, ordinary Bol norm, or full (A.5) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates Boltzmann.HardSphere MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem integral_partnerSphere_gaussian_eq_toReal_mass
    {a : ℝ} (ha : 0 < a) :
    (∫ p : Velocity d × CollisionNormal d, Real.exp (-a * ‖p.1‖ ^ 2)
      ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) =
        (collisionLocalizationMass a d).toReal := by
  have hI : Integrable (fun p : Velocity d × CollisionNormal d ↦
      Real.exp (-a * ‖p.1‖ ^ 2))
      ((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) :=
    (integrable_gaussian ha).comp_fst (collisionSphereMeasure d)
  have hnonneg : ∀ p : Velocity d × CollisionNormal d,
      0 ≤ Real.exp (-a * ‖p.1‖ ^ 2) := fun _ ↦ Real.exp_nonneg _
  have hmeas : Measurable (fun p : Velocity d × CollisionNormal d ↦
      ENNReal.ofReal (Real.exp (-a * ‖p.1‖ ^ 2))) := by fun_prop
  have hmass : (∫⁻ p : Velocity d × CollisionNormal d,
      ENNReal.ofReal (Real.exp (-a * ‖p.1‖ ^ 2))
        ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) =
      collisionLocalizationMass a d := by
    rw [lintegral_prod _ hmeas.aemeasurable]
    simpa only [mul_one] using lintegral_partnerSphere_gaussian_mul (d := d) a 1
  have heq := (ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall hnonneg)).trans hmass
  have hreal := congrArg ENNReal.toReal heq
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hnonneg)] using hreal

/-- Nonnegativity of the literal real full-product collision moment. -/
theorem integral_collisionKernel_mul_gaussian_nonneg (b : ℝ) (v : Velocity d) :
    0 ≤ ∫ p : Velocity d × CollisionNormal d,
      collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
        ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) :=
  integral_nonneg fun p ↦ mul_nonneg (collisionKernel_nonneg v p.1 p.2) (Real.exp_nonneg _)

/-- The actual Gaussian collision-frequency moment grows at most linearly
in incoming speed, with an exact finite full-sphere Gaussian coefficient. -/
theorem integral_collisionKernel_mul_gaussian_le_linear
    {b : ℝ} (hb : 0 < b) (v : Velocity d) :
    (∫ p : Velocity d × CollisionNormal d,
      collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
        ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) ≤
      (collisionLocalizationMass (b / 2) d).toReal * (‖v‖ + (1 + 2 / b)) := by
  have hG : Integrable (fun p : Velocity d × CollisionNormal d ↦
      (‖v‖ + (1 + 2 / b)) * Real.exp (-(b / 2) * ‖p.1‖ ^ 2))
      ((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) :=
    ((integrable_gaussian (half_pos hb)).comp_fst (collisionSphereMeasure d)).const_mul _
  have hpoint (p : Velocity d × CollisionNormal d) :
      collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2) ≤
        (‖v‖ + (1 + 2 / b)) * Real.exp (-(b / 2) * ‖p.1‖ ^ 2) := by
    have hgauss : Real.exp (-b * ‖p.1‖ ^ 2) ≤
        Real.exp (-(b / 2) * ‖p.1‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg ‖p.1‖]
    have hmoment := norm_mul_gaussian_le_half hb p.1
    have hinv : (b / 2)⁻¹ = 2 / b := by field_simp
    rw [hinv] at hmoment
    calc
      _ ≤ (‖v‖ + ‖p.1‖) * Real.exp (-b * ‖p.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (collisionKernel_le_norm_add v p.1 p.2)
          (Real.exp_nonneg _)
      _ = ‖v‖ * Real.exp (-b * ‖p.1‖ ^ 2) +
          ‖p.1‖ * Real.exp (-b * ‖p.1‖ ^ 2) := add_mul _ _ _
      _ ≤ ‖v‖ * Real.exp (-(b / 2) * ‖p.1‖ ^ 2) +
          (1 + 2 / b) * Real.exp (-(b / 2) * ‖p.1‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hgauss (norm_nonneg v)) hmoment
      _ = _ := by ring
  calc
    _ ≤ ∫ p : Velocity d × CollisionNormal d,
        (‖v‖ + (1 + 2 / b)) * Real.exp (-(b / 2) * ‖p.1‖ ^ 2)
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)) :=
      integral_mono_ae (integrable_collisionKernel_mul_gaussian hb v) hG
        (Filter.Eventually.of_forall hpoint)
    _ = _ := by
      rw [integral_const_mul, integral_partnerSphere_gaussian_eq_toReal_mass (half_pos hb)]
      exact mul_comm _ _

private theorem mul_gaussian_square_le_of_linear_bound
    {J H x m c r : ℝ} (hJ : 0 ≤ J) (hbound : J ≤ H * (x + m))
    (hc : 0 < c) (hr : 0 ≤ r) :
    r * Real.exp (-(c * r) * x ^ 2) * J ^ 2 ≤
      2 * H ^ 2 / c + 2 * H ^ 2 * m ^ 2 * r := by
  have hsquare : J ^ 2 ≤ H ^ 2 * (2 * x ^ 2 + 2 * m ^ 2) := by
    calc
      _ ≤ (H * (x + m)) ^ 2 := by
        simpa only [pow_two] using mul_self_le_mul_self hJ hbound
      _ = H ^ 2 * (x + m) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x - m)]) (sq_nonneg H)
  have hexp : Real.exp (-(c * r) * x ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg hc.le hr)) (sq_nonneg x))
  have hunit : (c * r * x ^ 2) * Real.exp (-(c * r) * x ^ 2) ≤ 1 := by
    have h := Real.mul_exp_neg_le_exp_neg_one (c * r * x ^ 2)
    have hone : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    simpa only [neg_mul] using h.trans hone
  have hspeed : r * x ^ 2 * Real.exp (-(c * r) * x ^ 2) ≤ 1 / c := by
    apply (le_div_iff₀ hc).mpr
    calc
      _ = (c * r * x ^ 2) * Real.exp (-(c * r) * x ^ 2) := by ring
      _ ≤ 1 := hunit
  calc
    _ ≤ r * Real.exp (-(c * r) * x ^ 2) *
        (H ^ 2 * (2 * x ^ 2 + 2 * m ^ 2)) :=
      mul_le_mul_of_nonneg_left hsquare (mul_nonneg hr (Real.exp_nonneg _))
    _ = (2 * H ^ 2) * (r * x ^ 2 * Real.exp (-(c * r) * x ^ 2)) +
        (2 * H ^ 2 * m ^ 2 * r) * Real.exp (-(c * r) * x ^ 2) := by ring
    _ ≤ (2 * H ^ 2) * (1 / c) + (2 * H ^ 2 * m ^ 2 * r) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hspeed (by positivity))
        (mul_le_mul_of_nonneg_left hexp (by positivity))
    _ = _ := by ring

/-- Retain the exact nonnegative tail length before squaring the actual
frequency moment. The estimate includes r=0 and has no inverse-time pole. -/
theorem mul_timeGaussian_sq_integral_collisionKernel_mul_gaussian_le
    {b c r : ℝ} (hb : 0 < b) (hc : 0 < c) (hr : 0 ≤ r) (v : Velocity d) :
    r * Real.exp (-(c * r) * ‖v‖ ^ 2) *
        (∫ p : Velocity d × CollisionNormal d,
          collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
            ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) ^ 2 ≤
      2 * (collisionLocalizationMass (b / 2) d).toReal ^ 2 / c +
        2 * (collisionLocalizationMass (b / 2) d).toReal ^ 2 * (1 + 2 / b) ^ 2 * r :=
  mul_gaussian_square_le_of_linear_bound
    (integral_collisionKernel_mul_gaussian_nonneg b v)
    (integral_collisionKernel_mul_gaussian_le_linear hb v) hc hr

end

end Boltzmann.Kinetic
