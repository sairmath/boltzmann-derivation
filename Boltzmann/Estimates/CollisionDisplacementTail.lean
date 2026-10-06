module

public import Boltzmann.Estimates.CollisionTimeGaussianKernel

/-!
# Fixed-shell displacement tail for the actual collision kernel

Source context: complete locked arXiv:2408.07818v3 Appendix A, printed pages
188--189, specifically the Gaussian displacement decay between (A.7) and
(A.8). The shell lower bound is an explicit hypothesis on the actual
incoming velocities. This file neither constructs dyadic shells nor claims
that they cover a domain.

The positive time gap, its finite upper bound, the positive decay rate,
and the nonnegative shell parameter are explicit. The actual positive
collision kernel and full unit-sphere carrier are unchanged. No spatial
covering, Bol-norm estimate, density regularity, or AE-to-pointwise upgrade
is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

noncomputable section

variable {d : ℕ}

/-- A fixed incoming displacement shell consumes half the time-energy
Gaussian, with the explicit decay rate `c / (8*T)`. The assumptions imply
`T > 0`, so the displayed denominator is genuinely positive. -/
theorem timeGaussian_le_displacementTail
    {c r T K : ℝ} (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T) (hK : 0 ≤ K)
    (v v₁ : Boltzmann.Velocity d)
    (hshell : K ≤ 2 * r * max ‖v‖ ‖v₁‖) :
    Real.exp (-(c * r / 2) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) ≤
      Real.exp (-c * K ^ 2 / (8 * T)) := by
  have hT : 0 < T := hr.trans_le hrT
  have henergy : max ‖v‖ ‖v₁‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖v₁‖ ^ 2 := by
    rcases le_total ‖v‖ ‖v₁‖ with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg ‖v‖]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg ‖v₁‖]
  have hksq : K ^ 2 ≤ (2 * r * max ‖v‖ ‖v₁‖) ^ 2 :=
    (sq_le_sq₀ hK (by positivity)).mpr hshell
  have hrscale : r ^ 2 ≤ r * T := by
    nlinarith [mul_le_mul_of_nonneg_left hrT hr.le]
  have hsquare : K ^ 2 ≤ 4 * r * T * (‖v‖ ^ 2 + ‖v₁‖ ^ 2) := by
    calc
      K ^ 2 ≤ (2 * r * max ‖v‖ ‖v₁‖) ^ 2 := hksq
      _ = (4 * r ^ 2) * max ‖v‖ ‖v₁‖ ^ 2 := by ring
      _ ≤ (4 * r ^ 2) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2) :=
        mul_le_mul_of_nonneg_left henergy (by positivity)
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right hrscale
          (show 0 ≤ 4 * (‖v‖ ^ 2 + ‖v₁‖ ^ 2) by positivity)]
  apply Real.exp_le_exp.mpr
  apply (le_div_iff₀ (show 0 < 8 * T by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hsquare hc.le]

/-- Splitting the actual time-energy Gaussian in half combines the exact
positive-kernel singularity with the fixed-shell displacement tail. -/
theorem collisionKernel_mul_timeGaussian_le_displacementTail
    {c r T K : ℝ} (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T) (hK : 0 ≤ K)
    (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d)
    (hshell : K ≤ 2 * r * max ‖v‖ ‖v₁‖) :
    collisionKernel v v₁ ω *
        Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) ≤
      (2 / Real.sqrt (c * r)) * Real.exp (-c * K ^ 2 / (8 * T)) := by
  have hsplit : Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) =
      Real.exp (-(c * r / 2) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) *
        Real.exp (-(c * r / 2) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul
    (collisionKernel_mul_timeGaussian_le hc hr v v₁ ω)
    (timeGaussian_le_displacementTail hc hr hrT hK v v₁ hshell)
    (Real.exp_nonneg _) (by positivity)

end

end Boltzmann.Kinetic
