module

public import Boltzmann.Estimates.GaussianCollisionTimeIntegral

/-!
# Retained quadratic and cubic time moments of the collision kernel

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, equation (1.13) and the decreasing Gaussian after (A.7).
These are implementation time estimates for derivative differences,
not new paper definitions or a derivative convergence theorem.

The actual moment retains partner volume and the full unnormalized
sphere. Splitting the time Gaussian into two halves does not change
any density's weight schedule. The literal cubic integrand is proved
continuous and integrable before comparison. Both retained time factors
survive, including the zero-time endpoint; no inverse-time pole is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates Boltzmann.HardSphere MeasureTheory Set

noncomputable section

variable {d : ℕ}

/-- The literal cubic time integrand is genuinely integrable by continuity,
independently of any numerical upper bound. -/
theorem intervalIntegrable_cubicGaussian_collisionMoment_time
    (b c t : ℝ) (v : Velocity d) :
    let J := ∫ p : Velocity d × CollisionNormal d,
      collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
        ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))
    IntervalIntegrable (fun s : ℝ => (t-s) ^ 2 *
      Real.exp (-(c * (t-s)) * ‖v‖ ^ 2) * J ^ 3) volume 0 t := by
  intro J
  apply Continuous.intervalIntegrable
  fun_prop

/-- The genuine initial quadratic-tail moment retains its extra duration. -/
theorem sq_timeGaussian_sq_collisionMoment_le
    {b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (ht : 0 ≤ t) (v : Velocity d) :
    let H := (collisionLocalizationMass (b / 2) d).toReal
    let J := ∫ p : Velocity d × CollisionNormal d,
      collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
        ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))
    t ^ 2 * Real.exp (-(c*t) * ‖v‖ ^ 2) * J ^ 2 ≤
      H ^ 2 * (2*t/c + 2*(1+2/b) ^ 2*t ^ 2) := by
  intro H J
  have h := mul_le_mul_of_nonneg_left
    (mul_timeGaussian_sq_integral_collisionKernel_mul_gaussian_le hb hc ht v) ht
  calc
    _ = t * (t * Real.exp (-(c*t) * ‖v‖ ^ 2) * J ^ 2) := by ring
    _ ≤ t * (2*H ^ 2/c + 2*H ^ 2*(1+2/b) ^ 2*t) := h
    _ = _ := by ring

/-- A half-gap factorization gives a finite explicit bound for the
genuine cubic retained-tail time integral, with the same base moment. -/
theorem integral_sq_timeGaussian_cube_collisionMoment_le
    {b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (ht : 0 ≤ t) (v : Velocity d) :
    let H := (collisionLocalizationMass (b / 2) d).toReal
    let m := 1 + 2/b
    let J := ∫ p : Velocity d × CollisionNormal d,
      collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
        ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))
    (∫ s in (0 : ℝ)..t, (t-s) ^ 2 *
      Real.exp (-(c*(t-s)) * ‖v‖ ^ 2) * J ^ 3) ≤
      t * (4*H ^ 2/c + 2*H ^ 2*m ^ 2*t) *
        (H * (Real.sqrt t / Real.sqrt (c/2) + m*t)) := by
  intro H m J
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hJ : 0 ≤ J := integral_collisionKernel_mul_gaussian_nonneg b v
  have hfrac : 2*H ^ 2/(c/2) = 4*H ^ 2/c := by
    field_simp
    ring
  have hpoint (r : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) :
      r ^ 2 * Real.exp (-(c*r) * ‖v‖ ^ 2) * J ^ 3 ≤
        (4*H ^ 2/c + 2*H ^ 2*m ^ 2*t) *
          (H * (Real.sqrt t / Real.sqrt (c/2) + m*t)) := by
    have hsq := mul_timeGaussian_sq_integral_collisionKernel_mul_gaussian_le
      hb (half_pos hc) hr v
    change r * Real.exp (-((c/2)*r) * ‖v‖ ^ 2) * J ^ 2 ≤
      2*H ^ 2/(c/2) + 2*H ^ 2*m ^ 2*r at hsq
    rw [hfrac] at hsq
    have hsqT := hsq.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ 2*H ^ 2*m ^ 2)))
    have hlin := mul_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt
      hb (half_pos hc) hr v
    have hlinT : r * Real.exp (-((c/2)*r) * ‖v‖ ^ 2) * J ≤
        H * (Real.sqrt t / Real.sqrt (c/2) + m*t) :=
      hlin.trans (mul_le_mul_of_nonneg_left (add_le_add
        (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hrt) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hrt hm)) hH)
    have hsplit : Real.exp (-(c*r) * ‖v‖ ^ 2) =
        Real.exp (-((c/2)*r) * ‖v‖ ^ 2) * Real.exp (-((c/2)*r) * ‖v‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = (r * Real.exp (-((c/2)*r) * ‖v‖ ^ 2) * J ^ 2) *
          (r * Real.exp (-((c/2)*r) * ‖v‖ ^ 2) * J) := by rw [hsplit]; ring
      _ ≤ _ := mul_le_mul hsqT hlinT (by positivity) (by positivity)
  calc
    _ ≤ ∫ _s in (0 : ℝ)..t, (4*H ^ 2/c + 2*H ^ 2*m ^ 2*t) *
        (H * (Real.sqrt t / Real.sqrt (c/2) + m*t)) := by
      apply intervalIntegral.integral_mono_on ht
        (intervalIntegrable_cubicGaussian_collisionMoment_time b c t v) intervalIntegrable_const
      intro s hs
      exact hpoint (t-s) (sub_nonneg.mpr hs.2) (by linarith [hs.1])
    _ = _ := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      ring

end

end Boltzmann.Kinetic
