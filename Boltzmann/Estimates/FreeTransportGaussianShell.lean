module

public import Boltzmann.Estimates.CollisionDisplacementTail
public import Boltzmann.Estimates.DyadicDisplacementShell

/-!
# Actual free-transport displacement shells with Gaussian decay

Source: locked arXiv:2408.07818v3, complete Appendix A, printed pages
188--189, the free-transport term preceding the density estimate.
The actual displacement `r * ‖v‖` chooses a genuine dyadic shell. The
low shell is retained explicitly: its compensating factor `exp(c/(8*T))`
cancels the first dyadic Gaussian exactly. Positive shells use the proved
displacement tail, with zero partner velocity, and domination of the full
Gaussian by the half Gaussian.

Both estimates concern only the actual scalar Gaussian and displacement.
There is no density, essential bound, collision kernel or sphere, spatial
cover, regularity or norm-propagation premise. Every finite dimension,
including dimension zero, is allowed. No natural/dyadic domain identity
or full Appendix-A estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

noncomputable section

variable {d : ℕ}

/-- The actual free-transport Gaussian has dyadic displacement decay,
with the low shell covered by the exact compensating exponential. -/
theorem freeTransport_timeGaussian_le_dyadicFactor
    {c r T : ℝ} (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (v : Boltzmann.Velocity d) (n : ℕ)
    (hshell : n = 0 ∨ (2 : ℝ) ^ n ≤ 2 * r * ‖v‖) :
    Real.exp (-(c * r) * ‖v‖ ^ 2) ≤
      Real.exp (c / (8 * T)) *
        Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2) := by
  have hT : 0 < T := hr.trans_le hrT
  have htheta : 0 < c / (8 * T) := by positivity
  have henergy : 0 ≤ (c * r) * ‖v‖ ^ 2 := by positivity
  rcases hshell with rfl | hshell
  · have hunit : Real.exp (-(c * r) * ‖v‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    simpa only [pow_zero, one_pow, mul_one, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero] using hunit
  · have hshell' : (2 : ℝ) ^ n ≤
        2 * r * max ‖v‖ ‖(0 : Boltzmann.Velocity d)‖ := by
      simpa only [norm_zero, max_eq_left (norm_nonneg v)] using hshell
    have htail := timeGaussian_le_displacementTail hc hr hrT
      (by positivity : 0 ≤ (2 : ℝ) ^ n) v (0 : Boltzmann.Velocity d) hshell'
    calc
      Real.exp (-(c * r) * ‖v‖ ^ 2) ≤
          Real.exp (-(c * r / 2) * ‖v‖ ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ ≤ Real.exp (-c * ((2 : ℝ) ^ n) ^ 2 / (8 * T)) := by
        simpa only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using htail
      _ = Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2) := by
        congr 1
        ring
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (Real.one_le_exp htheta.le)
          (Real.exp_nonneg (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2))

/-- A genuine dyadic cover supplies both the actual free-transport
displacement upper bound and the Gaussian shell bound, including zero velocity. -/
theorem exists_freeTransport_dyadic_displacement_gaussian_shell
    {c r T : ℝ} (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (v : Boltzmann.Velocity d) :
    ∃ n : ℕ, |r| * ‖v‖ ≤ (2 : ℝ) ^ n ∧
      Real.exp (-(c * r) * ‖v‖ ^ 2) ≤
        Real.exp (c / (8 * T)) *
          Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2) := by
  obtain ⟨n, hupper, hlower⟩ := exists_dyadic_upper_shell (r * ‖v‖)
  refine ⟨n, ?_, freeTransport_timeGaussian_le_dyadicFactor hc hr hrT v n ?_⟩
  · simpa only [abs_of_pos hr] using hupper
  · simpa only [mul_assoc] using hlower

end

end Boltzmann.Kinetic
