module

public import Boltzmann.Molecule.Cutting.Good

/-!
# The discrete interpolation from (9.51) to (9.82)

The printed half-good exponent lies on the upsilon/2 integer lattice.
An integer error payment D preserves that lattice. A positive corrected
rho and (9.51) then give a full lattice step; four fifths of that step
and one fifth of the rho bound give the original 2*upsilon/5 gain.
The half-good power reserved for logarithmic absorption is not spent here.

This is the numerical consumer of the proved P9.7 count inequality. It
asserts no source integral, logarithmic absorption or uniform time rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92DiscreteInterpolation

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The exact half-good/root/bad exponent of (9.51). The subtraction of
bad roots is real subtraction, so a negative exponent remains visible. -/
noncomputable def halfGainExponent (d good roots bad : ℕ) : ℝ :=
  (upsilon d / 2) * (good : ℝ) + ((d : ℝ) - 1) * ((roots : ℝ) - (bad : ℝ))

/-- A positive half-good exponent with an integer error payment is at least
one upsilon/2 lattice step, even when good and bad components overlap. -/
theorem halfGainExponent_integer_step (d good roots bad D : ℕ)
    (positive : 0 < halfGainExponent d good roots bad + (D : ℝ) * (roots : ℝ)) :
    upsilon d / 2 ≤ halfGainExponent d good roots bad + (D : ℝ) * (roots : ℝ) := by
  let N : ℕ := 3 ^ (d + 1)
  have nPositive : 0 < (N : ℝ) := by
    dsimp only [N]
    exact_mod_cast pow_pos (by norm_num : 0 < (3 : ℕ)) (d + 1)
  have reciprocal : upsilon d = (N : ℝ)⁻¹ := by
    rw [upsilon_eq]
    simp only [N, Nat.cast_pow, Nat.cast_ofNat]
  let z : ℤ := (good : ℤ) + 2 * (N : ℤ) * ((d : ℤ) - 1) *
    ((roots : ℤ) - (bad : ℤ)) + 2 * (N : ℤ) * (D : ℤ) * (roots : ℤ)
  have identity : (z : ℝ) = 2 * (N : ℝ) *
      (halfGainExponent d good roots bad + (D : ℝ) * (roots : ℝ)) := by
    dsimp only [z, halfGainExponent]
    push_cast
    rw [reciprocal]
    field_simp [nPositive.ne']
  have zPositive : (0 : ℤ) < z := by
    have realPositive : (0 : ℝ) < z := by rw [identity]; positivity
    exact_mod_cast realPositive
  have zOne : (1 : ℝ) ≤ z := by
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  rw [reciprocal]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (inv_le_iff_one_le_mul₀ nPositive).mpr
  rw [identity] at zOne
  nlinarith

/-- The original regular or error P9.7 inequality yields the printed
interpolated exponent. D is chosen as an integer before the source counts. -/
theorem proposition97_exponent_interpolation
    (d good roots bad rho D : ℕ) (rhoPositive : 0 < rho)
    (Cthirteen Cerr : ℝ) (constantPositive : 0 < Cthirteen)
    (integerPayment : Cerr ≤ (D : ℝ))
    (nineFiftyOne : (rho : ℝ) / Cthirteen - Cerr * (roots : ℝ) ≤
      halfGainExponent d good roots bad) :
    2 * upsilon d / 5 + (rho : ℝ) / (5 * Cthirteen) ≤
      halfGainExponent d good roots bad + (D : ℝ) * (roots : ℝ) := by
  have rhoRealPositive : 0 < (rho : ℝ) := Nat.cast_pos.mpr rhoPositive
  have payment := mul_le_mul_of_nonneg_right integerPayment (Nat.cast_nonneg roots)
  have rhoBound : (rho : ℝ) / Cthirteen ≤
      halfGainExponent d good roots bad + (D : ℝ) * (roots : ℝ) := by linarith
  have positive : 0 < halfGainExponent d good roots bad + (D : ℝ) * (roots : ℝ) :=
    (div_pos rhoRealPositive constantPositive).trans_le rhoBound
  have step := halfGainExponent_integer_step d good roots bad D positive
  have fraction : (rho : ℝ) / (5 * Cthirteen) = ((rho : ℝ) / Cthirteen) / 5 := by
    field_simp
  rw [fraction]
  linarith

/-- Choose one integer error payment before dimension, source counts and
rho. The choice depends only on the fixed P9.7 error coefficient. -/
theorem exists_integer_error_payment_interpolation (Cerr : ℝ) :
    ∃ D : ℕ, ∀ (d good roots bad rho : ℕ), 0 < rho →
      ∀ Cthirteen : ℝ, 0 < Cthirteen →
        (rho : ℝ) / Cthirteen - Cerr * (roots : ℝ) ≤
          halfGainExponent d good roots bad →
        2 * upsilon d / 5 + (rho : ℝ) / (5 * Cthirteen) ≤
          halfGainExponent d good roots bad + (D : ℝ) * (roots : ℝ) := by
  obtain ⟨D, payment⟩ := exists_nat_ge Cerr
  refine ⟨D, ?_⟩
  intro d good roots bad rho rhoPositive Cthirteen constantPositive nineFiftyOne
  exact proposition97_exponent_interpolation d good roots bad rho D rhoPositive
    Cthirteen Cerr constantPositive payment nineFiftyOne

end Boltzmann.Estimates.Section92DiscreteInterpolation
