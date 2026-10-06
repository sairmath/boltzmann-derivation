module

public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# A scalar count for the actual previous-residual orbit

The count is a pure natural-number inequality.  Its recollision cap is fixed
before epsilon is chosen, so its base and exponent are fixed multiples of the
actual particle budget.  No analytic or molecular estimate is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualResidualOrbitScalar

/-- The finite code count at particle budget `P`, including the factor two
from the actual signed `E − T` source.  This is the scalar inequality used
before logarithmic absorption; it is valid for every positive `P`. -/
theorem residualOrbit_count_le_power (Gamma P : ℕ) (positiveP : 1 ≤ P) :
    let B := 5 * (Gamma + 2) * (P + 1)
    2 * (P + 1) * (B + 1) ^ (8 * B + 4) ≤
      (20 * (Gamma + 2) * P) ^ (100 * (Gamma + 2) * P) := by
  let C := Gamma + 2
  let B := 5 * C * (P + 1)
  have positiveC : 2 ≤ C := by omega
  have cap : C ≤ C * P := by simpa using Nat.mul_le_mul_left C positiveP
  have particles : P ≤ C * P := by
    simpa using Nat.mul_le_mul_right P (by omega : 1 ≤ C)
  have prefactor : 2 * (P + 1) ≤ 20 * C * P := by nlinarith
  have base : B + 1 ≤ 20 * C * P := by dsimp [B]; nlinarith
  have exponent : 8 * B + 4 + 1 ≤ 100 * C * P := by dsimp [B]; nlinarith
  have positiveBase : 0 < 20 * C * P := by nlinarith
  change 2 * (P + 1) * (B + 1) ^ (8 * B + 4) ≤
    (20 * C * P) ^ (100 * C * P)
  calc
    _ ≤ (20 * C * P) * (20 * C * P) ^ (8 * B + 4) :=
      Nat.mul_le_mul prefactor (Nat.pow_le_pow_left base _)
    _ = (20 * C * P) ^ (8 * B + 4 + 1) := (pow_succ' _ _).symm
    _ ≤ (20 * C * P) ^ (100 * C * P) :=
      Nat.pow_le_pow_right positiveBase exponent

end Boltzmann.Estimates.Section6ActualResidualOrbitScalar
