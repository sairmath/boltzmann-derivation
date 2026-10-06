module

public import Boltzmann.HardSphere.Proposition72TCompleteCode
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Whole finite T code logarithmic-power bound

The entire bounded singleton incidence-code sum and every root mark are
counted. The original source has rho=1+R, so its exact extra-edge index is
rho-1. The zero-atom case is included without replacing 0^0 or assuming
an atom exists. The universal forest constant is unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

/-- The entire finite T code carrier has the original exponential atom
factor and an explicit logarithmic exponent proportional to original rho. -/
theorem proposition72TCompleteCode_card_le_power
    (totalAtoms rho P : ℕ) (q : ℝ) (large : 2 ≤ q) (e : ℕ)
    (atoms : (totalAtoms : ℝ) ≤ q ^ e) (lines : (P : ℝ) ≤ q ^ e)
    (positive : 1 ≤ rho) :
    (Nat.card (Proposition72TCompleteCode totalAtoms rho P) : ℝ) ≤
      (3125 * 2 ^ 33 : ℝ) ^ totalAtoms * q ^ ((3 * e + 5) * rho) := by
  have one : 1 ≤ q := by linarith
  have nonnegative : 0 ≤ q := by linarith
  have four : (4 : ℝ) ≤ q ^ 2 := by nlinarith
  have extra : (4 * (totalAtoms : ℝ)) ^ (2 * (rho - 1)) ≤ q ^ (2 * (e + 2) * rho) := by
    have base : 4 * (totalAtoms : ℝ) ≤ q ^ (e + 2) := by
      calc
        _ ≤ q ^ 2 * q ^ e := mul_le_mul four atoms (by positivity) (by positivity)
        _ = _ := by rw [← pow_add, Nat.add_comm]
    calc
      _ ≤ (q ^ (e + 2)) ^ (2 * (rho - 1)) := pow_le_pow_left₀ (by positivity) base _
      _ = q ^ (2 * (e + 2) * (rho - 1)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_right₀ one (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have roots : (2 : ℝ) * P ≤ q ^ ((e + 1) * rho) := by
    calc
      _ ≤ q * q ^ e := mul_le_mul large lines (by positivity) nonnegative
      _ = q ^ (e + 1) := by rw [pow_succ, mul_comm]
      _ ≤ _ := pow_le_pow_right₀ one (Nat.le_mul_of_pos_right _ positive)
  have count :
      (Nat.card (Proposition72TCompleteCode totalAtoms rho P) : ℝ) ≤
        ((3125 * 2 ^ 33 : ℝ) ^ totalAtoms * (4 * (totalAtoms : ℝ)) ^ (2 * (rho - 1)) * 2) * P := by
    exact_mod_cast proposition72TCompleteCode_card_le totalAtoms rho P
  calc
    _ ≤ _ := count
    _ = (3125 * 2 ^ 33 : ℝ) ^ totalAtoms *
        ((4 * (totalAtoms : ℝ)) ^ (2 * (rho - 1)) * (2 * P)) := by ring
    _ ≤ (3125 * 2 ^ 33 : ℝ) ^ totalAtoms *
        (q ^ (2 * (e + 2) * rho) * q ^ ((e + 1) * rho)) := by gcongr
    _ = _ := by rw [← pow_add]; congr 2; ring

end Boltzmann.HardSphere
