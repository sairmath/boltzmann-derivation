module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Closed-interval propagation from one uniform forward step

This elementary finite-grid lemma is an implementation dependency for the
genuine derivative propagation required by the classical interpretation of
Theorem 1 and Appendix A of the locked paper, printed pages 6 and 188--189.
It does not assume that the propagated property is closed under limits.
One fixed positive step and the property at zero suffice, including both
endpoints of every step and the zero-horizon singleton. Negative horizons
have an empty conclusion carrier and need no extra sign hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann

/-- A property with a uniform positive closed forward propagation step
holds throughout the entire supplied finite interval. -/
theorem forall_mem_Icc_of_uniform_forward_step
    {P : ℝ → Prop} {T δ : ℝ} (hδ : 0 < δ) (h0 : P 0)
    (hstep : ∀ a ∈ Set.Icc 0 T, P a →
      ∀ u ∈ Set.Icc 0 (min δ (T-a)), P (a+u)) :
    ∀ t ∈ Set.Icc 0 T, P t := by
  have hgrid (n : ℕ) : ∀ t ∈ Set.Icc 0 T, t ≤ (n : ℝ)*δ → P t := by
    induction n with
    | zero =>
        intro t ht hbound
        have ht0 : t = 0 := le_antisymm (by simpa using hbound) ht.1
        simpa only [ht0] using h0
    | succ n ih =>
        intro t ht hbound
        by_cases hprev : t ≤ (n : ℝ)*δ
        · exact ih t ht hprev
        have ha0 : 0 ≤ (n : ℝ)*δ := mul_nonneg (Nat.cast_nonneg n) hδ.le
        have hat : (n : ℝ)*δ ≤ t := le_of_lt (lt_of_not_ge hprev)
        have haT : (n : ℝ)*δ ≤ T := hat.trans ht.2
        have hPa := ih ((n : ℝ)*δ) ⟨ha0, haT⟩ le_rfl
        have hu : t-(n : ℝ)*δ ∈ Set.Icc 0 (min δ (T-(n : ℝ)*δ)) := by
          refine ⟨sub_nonneg.mpr hat, le_min ?_ ?_⟩
          · simp only [Nat.cast_succ, add_mul, one_mul] at hbound
            linarith
          · linarith [ht.2]
        have heq : (n : ℝ)*δ+(t-(n : ℝ)*δ) = t := by ring
        simpa only [heq] using hstep ((n : ℝ)*δ) ⟨ha0, haT⟩ hPa
          (t-(n : ℝ)*δ) hu
  obtain ⟨n, hn⟩ := exists_nat_gt (T/δ)
  have hcover : T ≤ (n : ℝ)*δ := (div_lt_iff₀ hδ).mp hn |>.le
  exact fun t ht => hgrid n t ht (ht.2.trans hcover)

end Boltzmann
