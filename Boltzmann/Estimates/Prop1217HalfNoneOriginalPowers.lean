module

public import Boltzmann.Estimates.Prop1217OptionTwoOriginalPowerConstants

/-!
# Original constant powers pay the joint near/far count

The actual endpoint and good-piece fibers leave the coefficient upsilon/128.
The already-used original cTwo threshold and exact hundredth powers pay
the full printed 100*d/C5 Four cost and still leave 1/C4. No modified
constants or assumed net-gain inequality are needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The original sufficiently-large cTwo condition pays the exact
coefficient obtained from the source's joint good/far density. -/
theorem q1217_half_none_constants_original_powers
    (d : ℕ) {cTwo : ℝ}
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo) :
    let cThree := cTwo ^ 100
    let cFour := cThree ^ 100
    let cFive := cFour ^ 100
    cFour⁻¹ ≤ upsilon d / 128 - 100 * (d : ℝ) * cFive⁻¹ := by
  intro cThree cFour cFive
  have prior := q1217_option2_constants_original_powers d large
  have baseLarge : 2 ≤ cTwo := (le_max_left _ _).trans large
  have positive : 0 < cTwo := by linarith
  have uPositive := upsilon_pos d
  have uSmall := upsilon_lt_one d
  have square : upsilon d ^ 2 ≤ 1 := by nlinarith
  have cube : upsilon d ^ 3 ≤ 1 := by
    have weighted := mul_le_mul_of_nonneg_left square uPositive.le
    nlinarith
  have coefficient : 2 + 11 * (d : ℝ) ≤ cTwo * (upsilon d ^ 3 / 512) :=
    (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans large)
  have weighted := mul_le_mul_of_nonneg_left cube positive.le
  have enough : (32 : ℝ) ≤ cTwo := by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
  have inverse : cTwo⁻¹ ≤ (32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) enough
  have gain := mul_le_mul_of_nonneg_left inverse (show 0 ≤ upsilon d / 4 by positivity)
  have threePositive : 0 < cThree := pow_pos positive _
  have discarded : 0 ≤ (d : ℝ) * cThree⁻¹ := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr threePositive.le)
  dsimp only at prior
  change cFour⁻¹ ≤ upsilon d / 4 * cTwo⁻¹ - (d : ℝ) * (cThree⁻¹ + 100 * cFive⁻¹) at prior
  norm_num at gain
  nlinarith

end Boltzmann.HardSphere
