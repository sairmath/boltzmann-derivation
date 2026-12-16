module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# The explicit scalar loss in projected clock volume

Locked arXiv:2408.07818v3, printed92--93, the last inequality in(9.97).
The factorial ratio is the descending factorial, bounded by N^k. Moving
the missing k powers of the positive layer width to the loss gives the
exact factor (N/tau)^k. A bound N <= L^K and tau^(-1) <= L then gives the
real-power loss L^((K+1)*k), without rounding K to an integer.

These are numerical inequalities only. There is no assumed clock-volume
estimate, source law, cut geometry or molecule-count bound. The quantities
N, k, tau, L and real K remain explicit, including k=0 and N=0.
Substitution of the paper's logarithm and actual structural bounds is a
separate consumer.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ProjectedClockLogLoss

/-- The exact factorial loss is at most one factor N/tau per omitted
coordinate, for an arbitrary positive layer width. -/
theorem width_factorial_ratio_le_width_pow_count_loss
    (N k : ℕ) (bounded : k ≤ N) (tau : ℝ) (tauPositive : 0 < tau) :
    tau ^ (N - k) * (N.factorial : ℝ) / ((N - k).factorial : ℝ) ≤
      tau ^ N * ((N : ℝ) / tau) ^ k := by
  have factorialNonzero : ((N - k).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (N - k)
  have ratio : (N.factorial : ℝ) / ((N - k).factorial : ℝ) =
      (N.descFactorial k : ℝ) := by
    apply (div_eq_iff factorialNonzero).mpr
    have identity := Nat.factorial_mul_descFactorial bounded
    exact_mod_cast (identity.symm.trans (Nat.mul_comm _ _))
  have descendingBound : (N.descFactorial k : ℝ) ≤ (N : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow N k
  have split : tau ^ N = tau ^ (N - k) * tau ^ k := by
    rw [← pow_add, Nat.sub_add_cancel bounded]
  have cancel : tau ^ k * ((N : ℝ) ^ k / tau ^ k) = (N : ℝ) ^ k := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero k tauPositive.ne')]
  calc
    _ = tau ^ (N - k) * (N.descFactorial k : ℝ) := by
      rw [mul_div_assoc, ratio]
    _ ≤ tau ^ (N - k) * (N : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left descendingBound (pow_nonneg tauPositive.le _)
    _ = _ := by rw [split, div_pow, mul_assoc, cancel]

/-- The paper's polynomial count bound and inverse-width bound produce
the explicit logarithmic-type loss with the full real exponent K. -/
theorem width_factorial_ratio_le_real_power_loss
    (N k : ℕ) (bounded : k ≤ N) (tau L K : ℝ)
    (tauPositive : 0 < tau) (oneLeL : 1 ≤ L) (exponentNonnegative : 0 ≤ K)
    (countBound : (N : ℝ) ≤ L ^ K) (inverseWidthBound : tau⁻¹ ≤ L) :
    tau ^ (N - k) * (N.factorial : ℝ) / ((N - k).factorial : ℝ) ≤
      tau ^ N * L ^ ((K + 1) * (k : ℝ)) := by
  have lPositive : 0 < L := lt_of_lt_of_le zero_lt_one oneLeL
  have powerNonnegative : 0 ≤ L ^ K :=
    zero_le_one.trans (Real.one_le_rpow oneLeL exponentNonnegative)
  have quotientNonnegative : 0 ≤ (N : ℝ) / tau :=
    div_nonneg (Nat.cast_nonneg N) tauPositive.le
  have quotientBound : (N : ℝ) / tau ≤ L ^ (K + 1) := by
    calc
      _ = (N : ℝ) * tau⁻¹ := div_eq_mul_inv _ _
      _ ≤ L ^ K * L := mul_le_mul countBound inverseWidthBound
        (inv_nonneg.mpr tauPositive.le) powerNonnegative
      _ = L ^ (K + 1) := (Real.rpow_add_one lPositive.ne' K).symm
  have powerIdentity : (L ^ (K + 1)) ^ k = L ^ ((K + 1) * (k : ℝ)) := by
    calc
      _ = (L ^ (K + 1)) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ = _ := (Real.rpow_mul lPositive.le (K + 1) (k : ℝ)).symm
  calc
    _ ≤ tau ^ N * ((N : ℝ) / tau) ^ k :=
      width_factorial_ratio_le_width_pow_count_loss N k bounded tau tauPositive
    _ ≤ tau ^ N * (L ^ (K + 1)) ^ k :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ quotientNonnegative quotientBound k) (pow_nonneg tauPositive.le N)
    _ = _ := by rw [powerIdentity]

end Boltzmann.Molecule.ProjectedClockLogLoss
