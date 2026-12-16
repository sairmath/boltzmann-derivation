module

public import Boltzmann.Kinetic.FreeTransport
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Exact dyadic cover of incoming displacement

Source context: complete locked arXiv:2408.07818v3 Appendix A, printed
pages 188--189, the dyadic displacement choice between (A.7) and (A.8).
The least index with `a ≤ 2^n` gives a genuine cover and the factor-two
lower shell bound, except for the explicitly retained low shell `n=0`.
In particular zero displacement and the boundary value one are included.

The scalar cover actually holds for every real a. Its incoming-velocity
consumer assumes a positive time gap and retains the actual max-speed
displacement, with both literal characteristic displacement bounds.
No equality of all-natural and dyadic sums, lattice cover, density estimate,
pointwise upgrade, or Bol-norm propagation is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

noncomputable section

/-- The least dyadic upper index covers every nonnegative displacement
(in fact every real input), with its low shell kept as an explicit branch. -/
theorem exists_dyadic_upper_shell (a : ℝ) :
    ∃ n : ℕ, a ≤ (2 : ℝ) ^ n ∧ (n = 0 ∨ (2 : ℝ) ^ n ≤ 2 * a) := by
  classical
  have hexists : ∃ n : ℕ, a ≤ (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt a (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  let n : ℕ := Nat.find hexists
  refine ⟨n, Nat.find_spec hexists, ?_⟩
  by_cases hn : n = 0
  · exact Or.inl hn
  · apply Or.inr
    have hpre : n - 1 < n := by omega
    have hmin : ¬ a ≤ (2 : ℝ) ^ (n - 1) := Nat.find_min hexists hpre
    have hprevious : (2 : ℝ) ^ (n - 1) < a := lt_of_not_ge hmin
    have hnEq : n = n - 1 + 1 := by omega
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      calc
        (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1 + 1) := congrArg (fun m : ℕ ↦ (2 : ℝ) ^ m) hnEq
        _ = _ := by rw [pow_succ]; ring
    rw [hpow]
    linarith

/-- An actual positive-time incoming displacement has a dyadic shell,
including both characteristic shifts and the exact lower shell condition. -/
theorem exists_incoming_dyadic_displacement_shell
    {d : ℕ} {r : ℝ} (hr : 0 < r)
    (v v₁ : Boltzmann.Velocity d) :
    ∃ n : ℕ,
      r * max ‖v‖ ‖v₁‖ ≤ (2 : ℝ) ^ n ∧
      (n = 0 ∨ (2 : ℝ) ^ n ≤ 2 * r * max ‖v‖ ‖v₁‖) ∧
      |r| * ‖v‖ ≤ (2 : ℝ) ^ n ∧ |r| * ‖v₁‖ ≤ (2 : ℝ) ^ n := by
  obtain ⟨n, hupper, hlower⟩ := exists_dyadic_upper_shell (r * max ‖v‖ ‖v₁‖)
  refine ⟨n, hupper, ?_, ?_, ?_⟩
  · simpa only [mul_assoc] using hlower
  · rw [abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (le_max_left ‖v‖ ‖v₁‖) hr.le).trans hupper
  · rw [abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (le_max_right ‖v‖ ‖v₁‖) hr.le).trans hupper

end

end Boltzmann.Kinetic
