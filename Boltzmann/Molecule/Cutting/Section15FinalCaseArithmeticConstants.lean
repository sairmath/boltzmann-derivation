module

public import Boltzmann.Molecule.InitialLinkFactor
public import Mathlib.Tactic.Linarith

/-!
# Exact numerical constants in the last cases of Proposition 15.1

Source: arXiv:2408.07818v3, page186. These are pure scalar estimates for
T=(30d)^(30d), D=(60d)^(60d), and the existing Definition1.6 exponent
upsilon=3^(-d-1). No molecule, physical history, classification, or count
bound is an input or output. This file does not close Proposition15.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

def section15FinalT (d : ℕ) : ℕ := (30 * d) ^ (30 * d)

def section15FinalD (d : ℕ) : ℕ := (60 * d) ^ (60 * d)

/-- A deliberately modest lower bound on the paper's unchanged T. -/
theorem section15FinalT_large (d : ℕ) (dimension : 2 ≤ d) :
    100001 + 20 * d * 3 ^ (d + 1) ≤ section15FinalT d := by
  have base : 60 ≤ 30 * d := by omega
  have square : 3600 ≤ (30 * d) ^ 2 := by
    simpa using Nat.pow_le_pow_left base 2
  have cube : 100001 + 20 * d ≤ (30 * d) ^ 3 := by
    calc
      100001 + 20 * d ≤ 3600 * (30 * d) := by omega
      _ ≤ (30 * d) ^ 2 * (30 * d) := Nat.mul_le_mul_right _ square
      _ = (30 * d) ^ 3 := (pow_succ (30 * d) 2).symm
  have power : 3 ^ (d + 1) ≤ (30 * d) ^ (d + 1) :=
    Nat.pow_le_pow_left (by omega) _
  have one : 1 ≤ 3 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  calc
    100001 + 20 * d * 3 ^ (d + 1) ≤ (100001 + 20 * d) * 3 ^ (d + 1) := by nlinarith
    _ ≤ (30 * d) ^ 3 * (30 * d) ^ (d + 1) := Nat.mul_le_mul cube power
    _ = (30 * d) ^ (3 + (d + 1)) := (pow_add _ _ _).symm
    _ ≤ section15FinalT d := Nat.pow_le_pow_right (by omega) (by omega)

/-- Literal factorization; neither threshold is replaced by a larger one. -/
theorem section15FinalD_eq (d : ℕ) :
    section15FinalD d = 2 ^ (60 * d) * section15FinalT d ^ 2 := by
  have base : 60 * d = 2 * (30 * d) := by omega
  calc
    section15FinalD d = (2 * (30 * d)) ^ (60 * d) := congrArg (fun b => b ^ (60 * d)) base
    _ = 2 ^ (60 * d) * (30 * d) ^ (60 * d) := mul_pow _ _ _
    _ = 2 ^ (60 * d) * section15FinalT d ^ 2 := by
      unfold section15FinalT
      rw [← pow_mul]
      congr 2
      omega

theorem section15FinalD_ge_four_sq (d : ℕ) (dimension : 2 ≤ d) :
    4 * section15FinalT d ^ 2 ≤ section15FinalD d := by
  have factor : 4 ≤ 2 ^ (60 * d) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < (2 : ℕ)) (by omega : 2 ≤ 60 * d)
  rw [section15FinalD_eq]
  exact Nat.mul_le_mul_right _ factor

theorem section15FinalT_large_real (d : ℕ) (dimension : 2 ≤ d) :
    (100001 : ℝ) + 20 * (d : ℝ) * (3 : ℝ) ^ (d + 1) ≤ section15FinalT d := by
  exact_mod_cast section15FinalT_large d dimension

theorem section15FinalD_eq_real (d : ℕ) :
    (section15FinalD d : ℝ) = (2 : ℝ) ^ (60 * d) * (section15FinalT d : ℝ) ^ 2 := by
  exact_mod_cast section15FinalD_eq d

theorem section15FinalD_ge_four_sq_real (d : ℕ) (dimension : 2 ≤ d) :
    4 * (section15FinalT d : ℝ) ^ 2 ≤ section15FinalD d := by
  exact_mod_cast section15FinalD_ge_four_sq d dimension

/-- Exact coercion bridge for the existing source exponent, not a new u. -/
theorem section15Final_upsilon_eq_inv (d : ℕ) :
    initialLinkUpsilon d = ((3 : ℝ) ^ (d + 1))⁻¹ := by
  have exponent : -(d : ℤ) - 1 = -((d + 1 : ℕ) : ℤ) := by omega
  unfold initialLinkUpsilon
  rw [exponent, zpow_neg, zpow_natCast]

theorem section15Final_upsilon_mul_power (d : ℕ) :
    initialLinkUpsilon d * (3 : ℝ) ^ (d + 1) = 1 := by
  rw [section15Final_upsilon_eq_inv]
  exact inv_mul_cancel₀ (by positivity)

end Boltzmann.Molecule
