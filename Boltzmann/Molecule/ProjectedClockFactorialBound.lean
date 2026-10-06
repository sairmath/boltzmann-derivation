module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# The factorial inequality in projected root-clock integration

Locked arXiv:2408.07818v3, printed92, equation(9.94).
The exact factorial ratios are descending factorials. Monotonicity in
their upper counts and the multiplication identity give the two-child
inequality, then the finite-child version used after the actual partition.
The real-ratio endpoint retains both omitted counts and their range bounds.
No time-domain volume, tree encoding or counting estimate is assumed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ProjectedClockFactorialBound

open scoped BigOperators

private theorem two_block_descFactorial_le
    (n₁ n₂ k₁ k₂ : ℕ) (h₁ : k₁ ≤ n₁) :
    n₁.descFactorial k₁ * n₂.descFactorial k₂ ≤
      (n₁ + n₂).descFactorial (k₁ + k₂) := by
  calc
    _ ≤ (n₁ + n₂).descFactorial k₁ * (n₁ + n₂ - k₁).descFactorial k₂ :=
      Nat.mul_le_mul (Nat.descFactorial_le k₁ (by omega))
        (Nat.descFactorial_le k₂ (by omega))
    _ = (n₁ + n₂).descFactorial (k₁ + k₂) := by
      rw [Nat.mul_comm]
      simpa only [Nat.add_sub_cancel_left] using
        (Nat.descFactorial_mul_descFactorial (n := n₁ + n₂)
          (k := k₁) (m := k₁ + k₂) (by omega))

private theorem real_factorial_ratio_eq_descFactorial
    (n k : ℕ) (hk : k ≤ n) :
    (n.factorial : ℝ) / (n - k).factorial = (n.descFactorial k : ℝ) := by
  apply (div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero (n - k))).mpr
  have identity := Nat.factorial_mul_descFactorial hk
  exact_mod_cast (identity.symm.trans (Nat.mul_comm _ _))

/-- The finite-block inequality without natural-number division.
Zero omitted counts and empty child families are included. -/
theorem prod_descFactorial_le_sum_descFactorial
    {ι : Type*} (s : Finset ι) (sizes omitted : ι → ℕ)
    (bounded : ∀ i ∈ s, omitted i ≤ sizes i) :
    (∏ i ∈ s, (sizes i).descFactorial (omitted i)) ≤
      (∑ i ∈ s, sizes i).descFactorial (∑ i ∈ s, omitted i) := by
  classical
  revert bounded
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert i s absent ih =>
      intro bounded
      have rest : ∀ j ∈ s, omitted j ≤ sizes j :=
        fun j member => bounded j (Finset.mem_insert_of_mem member)
      rw [Finset.prod_insert absent, Finset.sum_insert absent, Finset.sum_insert absent]
      exact (Nat.mul_le_mul_left _ (ih rest)).trans
        (two_block_descFactorial_le (sizes i) (∑ j ∈ s, sizes j)
          (omitted i) (∑ j ∈ s, omitted j) (bounded i (Finset.mem_insert_self i s)))

/-- The same factorial comparison for the actual finite child family.
The omitted counts remain bounded in each original child block. -/
theorem prod_real_factorial_ratio_le
    {ι : Type*} (s : Finset ι) (sizes omitted : ι → ℕ)
    (bounded : ∀ i ∈ s, omitted i ≤ sizes i) :
    (∏ i ∈ s, (sizes i).factorial / ((sizes i - omitted i).factorial : ℝ)) ≤
      ((∑ i ∈ s, sizes i).factorial : ℝ) /
        ((∑ i ∈ s, sizes i) - ∑ i ∈ s, omitted i).factorial := by
  have combined : (∑ i ∈ s, omitted i) ≤ ∑ i ∈ s, sizes i :=
    Finset.sum_le_sum bounded
  rw [real_factorial_ratio_eq_descFactorial _ _ combined]
  have factors :
      (∏ i ∈ s, (sizes i).factorial / ((sizes i - omitted i).factorial : ℝ)) =
        ∏ i ∈ s, ((sizes i).descFactorial (omitted i) : ℝ) := by
    apply Finset.prod_congr rfl
    intro i member
    exact real_factorial_ratio_eq_descFactorial _ _ (bounded i member)
  rw [factors]
  exact_mod_cast prod_descFactorial_le_sum_descFactorial s sizes omitted bounded

/-- Literal real factorial ratios in the paper's two-child inequality(9.94).
The denominator counts are unchanged, including either empty remainder. -/
theorem two_block_real_factorial_ratio_le
    (n₁ n₂ k₁ k₂ : ℕ) (h₁ : k₁ ≤ n₁) (h₂ : k₂ ≤ n₂) :
    ((n₁.factorial : ℝ) / (n₁ - k₁).factorial) *
        ((n₂.factorial : ℝ) / (n₂ - k₂).factorial) ≤
      ((n₁ + n₂).factorial : ℝ) / (n₁ + n₂ - k₁ - k₂).factorial := by
  have combined : k₁ + k₂ ≤ n₁ + n₂ := Nat.add_le_add h₁ h₂
  rw [real_factorial_ratio_eq_descFactorial n₁ k₁ h₁,
    real_factorial_ratio_eq_descFactorial n₂ k₂ h₂,
    show n₁ + n₂ - k₁ - k₂ = n₁ + n₂ - (k₁ + k₂) by omega,
    real_factorial_ratio_eq_descFactorial (n₁ + n₂) (k₁ + k₂) combined]
  exact_mod_cast two_block_descFactorial_le n₁ n₂ k₁ k₂ h₁

end Boltzmann.Molecule.ProjectedClockFactorialBound
