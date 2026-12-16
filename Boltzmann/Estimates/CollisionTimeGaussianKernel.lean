module

public import Boltzmann.Estimates.GaussianCollisionMoment

/-!
# The exact square-root time singularity in the Appendix-A kernel

Source: complete locked-paper pages 188--189, immediately after (A.7).
The actual positive collision kernel on the existing full unit sphere is
absorbed by half of the velocity-energy Gaussian. The resulting bound is
2 / sqrt(c*r), with no dimension-dependent change to the kernel or measure.

The time gap r is strictly positive: the singular endpoint is not assigned
a finite physical bound. The second theorem consumes the literal decreasing
weight difference. No Duhamel estimate, dyadic decomposition, Bol-norm
propagation, spatial covering, or pointwise upgrade of an essential bound
is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

noncomputable section

variable {d : ℕ}

private theorem speed_mul_half_gaussian_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x * Real.exp (-(a / 2) * x ^ 2) ≤ 1 / Real.sqrt a := by
  have hq : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hqsq := Real.sq_sqrt ha.le
  have hpoly : Real.sqrt a * x ≤ 1 + (a / 2) * x ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt a * x - 1)]
  have hle : Real.sqrt a * x ≤ Real.exp ((a / 2) * x ^ 2) :=
    hpoly.trans (by simpa only [add_comm] using Real.add_one_le_exp ((a / 2) * x ^ 2))
  apply (le_div_iff₀ hq).2
  calc
    x * Real.exp (-(a / 2) * x ^ 2) * Real.sqrt a =
        (Real.sqrt a * x) * Real.exp (-(a / 2) * x ^ 2) := by ring
    _ ≤ Real.exp ((a / 2) * x ^ 2) * Real.exp (-(a / 2) * x ^ 2) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    _ = 1 := by
      rw [← Real.exp_add,
        show (a / 2) * x ^ 2 + -(a / 2) * x ^ 2 = 0 by ring, Real.exp_zero]

/-- Half the decreasing-time energy Gaussian absorbs the actual collision
kernel with the source's integrable square-root time singularity. -/
theorem collisionKernel_mul_timeGaussian_le
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionKernel v v₁ ω *
        Real.exp (-(c * r / 2) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) ≤
      2 / Real.sqrt (c * r) := by
  have ha : 0 < c * r := mul_pos hc hr
  have hfirst : Real.exp (-(c * r / 2) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) ≤
      Real.exp (-(c * r / 2) * ‖v‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg ‖v₁‖]
  have hsecond : Real.exp (-(c * r / 2) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) ≤
      Real.exp (-(c * r / 2) * ‖v₁‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg ‖v‖]
  calc
    _ ≤ (‖v‖ + ‖v₁‖) *
        Real.exp (-(c * r / 2) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right (collisionKernel_le_norm_add v v₁ ω)
        (Real.exp_nonneg _)
    _ ≤ ‖v‖ * Real.exp (-(c * r / 2) * ‖v‖ ^ 2) +
        ‖v₁‖ * Real.exp (-(c * r / 2) * ‖v₁‖ ^ 2) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hfirst (norm_nonneg v))
        (mul_le_mul_of_nonneg_left hsecond (norm_nonneg v₁))
    _ ≤ 1 / Real.sqrt (c * r) + 1 / Real.sqrt (c * r) :=
      add_le_add (speed_mul_half_gaussian_le ha ‖v‖)
        (speed_mul_half_gaussian_le ha ‖v₁‖)
    _ = _ := by ring

/-- The literal weight difference appearing after (A.7) gives the same
bound when it decreases at rate at least c across the positive time gap. -/
theorem collisionKernel_mul_weightDifference_le_time
    {c r delta : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hdelta : delta ≤ -(c * r))
    (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionKernel v v₁ ω *
        Real.exp (delta * (‖v‖ ^ 2 + ‖v₁‖ ^ 2) / 2) ≤
      2 / Real.sqrt (c * r) := by
  apply le_trans _ (collisionKernel_mul_timeGaussian_le hc hr v v₁ ω)
  apply mul_le_mul_of_nonneg_left _ (collisionKernel_nonneg v v₁ ω)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hdelta
    (add_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖v₁‖))]

end

end Boltzmann.Kinetic
