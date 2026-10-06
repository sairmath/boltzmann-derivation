module

public import Boltzmann.Molecule.Proposition325ParameterConstruction

/-!
# Exact integer-log specializations of the existing source scales

For epsilon = exp(-N), the printed terminal value |log epsilon| is the
integer N itself. The existing terminal range specification therefore
identifies its natural cap with N exactly. Casting the existing cap
recurrences then gives the literal real equalities in (1.32).

The construction below reuses Proposition325Parameters.ofFixedScales with
all other scalar choices fixed before N. On this specialization its floor
terminal value is already the exact real terminal value: no noninteger
terminal value is rounded before a power is taken. No new cap is defined.
The qualitative source hierarchies and analytic dependency packages remain
outside this numerical statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Proposition325Parameters

/-- At an integer logarithmic scale, the existing terminal-range semantics
force equality of natural caps, not merely one bound on their casts. -/
theorem toy_A_terminal_eq_nat_of_epsilon_exp_neg
    (parameters : Proposition325Parameters) {N : ℕ}
    (hepsilon : parameters.epsilon = Real.exp (-(N : ℝ))) :
    parameters.A parameters.L = N := by
  have hlog : |Real.log parameters.epsilon| = (N : ℝ) := by
    rw [hepsilon, Real.log_exp, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]
  apply Nat.le_antisymm
  · have hbound := parameters.A_terminal_cast_le_log
    rw [hlog] at hbound
    exact_mod_cast hbound
  · exact (parameters.A_terminal_spec N).mpr hlog.ge

/-- The natural terminal cap's real cast is the literal |log epsilon| in
(1.32) on the integer-log specialization. -/
theorem toy_A_terminal_cast_eq_log_of_epsilon_exp_neg
    (parameters : Proposition325Parameters) {N : ℕ}
    (hepsilon : parameters.epsilon = Real.exp (-(N : ℝ))) :
    (parameters.A parameters.L : ℝ) = |Real.log parameters.epsilon| := by
  rw [parameters.toy_A_terminal_eq_nat_of_epsilon_exp_neg hepsilon,
    hepsilon, Real.log_exp, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]

/-- Real coercion preserves the existing Lambda recurrence literally; no
new floor operation is inserted in the base or exponent. -/
theorem toy_Lambda_cast_eq (parameters : Proposition325Parameters)
    (ell : ℕ) (hell : ell ≤ parameters.L) :
    (parameters.Lambda ell : ℝ) =
      (parameters.A ell : ℝ) ^ (10 * parameters.scaleDimension) := by
  exact_mod_cast parameters.Lambda_eq ell hell

/-- Real coercion preserves the existing previous-layer recurrence
literally, including its exponent and predecessor index. -/
theorem toy_A_previous_cast_eq (parameters : Proposition325Parameters)
    (ell : ℕ) (hone : 1 ≤ ell) (hell : ell ≤ parameters.L) :
    (parameters.A (ell - 1) : ℝ) =
      (parameters.Lambda ell : ℝ) ^ (10 * parameters.scaleDimension) := by
  exact_mod_cast parameters.A_previous_eq ell hone hell

/-- Fix all other source scalars first. Every N ≥ 1 is then realized by
the existing ofFixedScales construction with epsilon = exp(-N), preserving
those fixed scalar values and giving the exact terminal cap N.
The recurrence cast theorems above apply to this actual parameter object. -/
theorem toy_exists_ofFixedScales_exp_neg
    (d L : ℕ) (tau : PositiveLayerWidth) (hL : 1 ≤ L)
    (Gamma : ℕ) (hGamma : 1 ≤ Gamma) (Cstar : ℝ) (hCstar : 0 < Cstar)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ parameters : Proposition325Parameters,
      parameters.scaleDimension = d ∧ parameters.L = L ∧ parameters.tau = tau ∧
      parameters.Gamma = Gamma ∧ parameters.Cstar = Cstar ∧
      parameters.epsilon = Real.exp (-(N : ℝ)) ∧ parameters.A parameters.L = N := by
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hepsilon_lt_one : Real.exp (-(N : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos hNpos)
  have hlog : 1 ≤ |Real.log (Real.exp (-(N : ℝ)))| := by
    rw [Real.log_exp, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]
    exact_mod_cast hN
  let parameters := Proposition325Parameters.ofFixedScales d L tau
    (Real.exp (-(N : ℝ))) hL (Real.exp_pos _) hepsilon_lt_one hlog
    Gamma hGamma Cstar hCstar
  exact ⟨parameters, rfl, rfl, rfl, rfl, rfl, rfl,
    parameters.toy_A_terminal_eq_nat_of_epsilon_exp_neg rfl⟩

end Boltzmann.Molecule.Proposition325Parameters
