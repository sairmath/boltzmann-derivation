module

public import Boltzmann.HardSphere.TruncatedCorrelation
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The factorial coefficient in equation (5.37)

Passing from arbitrary non-root label subsets to the normalized particle set
in the proof of Proposition 5.12 contributes a binomial coefficient.  This
file proves the exact real factorial identity used in equation (5.37), both
in a generic `k <= n` form and in the paper variables
`k = |M|_p - s`.  The paper's nonnegative quantity `n - |M|_p + s`
is represented as the natural subtraction `n - (|M|_p - s)`; writing
`n - |M|_p + s` directly in Lean would truncate the intermediate
subtraction and is not equivalent in general.

This is only the scalar coefficient calculation.  No subset reindexing,
operator identity, interchange of sums and integrals, or recurrence theorem
is asserted.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-- Under the paper's range hypotheses, the natural complement
`n - (m - s)` is exactly the integer expression `n - m + s` printed in
equations (5.37)--(5.39).  Stating the equality after coercion avoids any
intermediate natural-number truncation. -/
theorem definition537_nonrootComplement_cast_eq_paperExpression
    {n m s : ℕ} (s_le_m : s ≤ m) (nonroot_le_n : m - s ≤ n) :
    ((n - (m - s) : ℕ) : ℤ) = (n : ℤ) - (m : ℤ) + (s : ℤ) := by
  push_cast [Nat.cast_sub s_le_m, Nat.cast_sub nonroot_le_n]
  ring

/-- Multiplying `1 / n!` by the number of `k`-element subsets gives exactly
`1 / (k! (n-k)!)`. -/
theorem definition537_choose_mul_inverseFactorialReal
    {n k : ℕ} (k_le_n : k ≤ n) :
    (n.choose k : ℝ) * definition48InverseFactorialReal n =
      definition48InverseFactorialReal k *
        definition48InverseFactorialReal (n - k) := by
  simp only [definition48InverseFactorialReal_eq]
  have kFactorialNonzero : (k.factorial : ℝ) ≠ 0 := by
    positivity
  have complementFactorialNonzero : ((n - k).factorial : ℝ) ≠ 0 := by
    positivity
  have nFactorialNonzero : (n.factorial : ℝ) ≠ 0 := by
    positivity
  field_simp
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial k_le_n

/-- The same identity with the `1 / n!` coefficient written first, matching
the order of the grand-canonical summand in equation (5.35). -/
theorem definition537_inverseFactorialReal_mul_choose
    {n k : ℕ} (k_le_n : k ≤ n) :
    definition48InverseFactorialReal n * (n.choose k : ℝ) =
      definition48InverseFactorialReal k *
        definition48InverseFactorialReal (n - k) := by
  rw [mul_comm, definition537_choose_mul_inverseFactorialReal k_le_n]

/-- Equation (5.37) in the paper variables.  If `m` is the retained
particle number and `s` is the root number, then choosing the `m-s` retained
non-root labels converts the ambient `1 / n!` coefficient into
`1 / ((m-s)! (n-(m-s))!)`. -/
theorem definition537_choose_nonroot_mul_inverseFactorialReal
    {n m s : ℕ} (_s_le_m : s ≤ m) (nonroot_le_n : m - s ≤ n) :
    (n.choose (m - s) : ℝ) * definition48InverseFactorialReal n =
      definition48InverseFactorialReal (m - s) *
        definition48InverseFactorialReal (n - (m - s)) :=
  definition537_choose_mul_inverseFactorialReal nonroot_le_n

/-- The paper-ordered version of the preceding non-root coefficient. -/
theorem definition537_inverseFactorialReal_mul_choose_nonroot
    {n m s : ℕ} (_s_le_m : s ≤ m) (nonroot_le_n : m - s ≤ n) :
    definition48InverseFactorialReal n * (n.choose (m - s) : ℝ) =
      definition48InverseFactorialReal (m - s) *
        definition48InverseFactorialReal (n - (m - s)) :=
  definition537_inverseFactorialReal_mul_choose nonroot_le_n

end

end Boltzmann.HardSphere
