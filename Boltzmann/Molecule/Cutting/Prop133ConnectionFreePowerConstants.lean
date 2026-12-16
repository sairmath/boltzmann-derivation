module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionPowerConstants

/-!
# The same original constants pay the connection-free half of 13.3

Use exactly the already established sufficient size for cThree and the
printed hundredth powers. Since 0 < upsilon < 1, the component DOWN gain
coefficient upsilon/4 exceeds the connection-containing coefficient,
and its upper Four cost is smaller. No stronger source threshold is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The very same original power hierarchy and source size used for the
connection-containing half also imply the free-half scalar inequality. -/
theorem p133_connection_free_constants_original_powers
    (d : ℕ) {cThree : ℝ}
    (large : max 2 ((1 + 10 * ((d : ℝ) + 1)) / (upsilon d ^ 3 / 1024)) ≤ cThree) :
    let cFour := cThree ^ 100
    let cFive := cFour ^ 100
    cFour⁻¹ ≤ upsilon d / 4 * cThree⁻¹ - 10 * (d : ℝ) * cFive⁻¹ := by
  intro cFour cFive
  have previous := p133_connection_half_constants_original_powers d large
  have baseLarge : 2 ≤ cThree := (le_max_left _ _).trans large
  have basePositive : 0 < cThree := by linarith
  have inverseThree : 0 ≤ cThree⁻¹ := inv_nonneg.mpr basePositive.le
  have inverseFive : 0 ≤ cFive⁻¹ := by dsimp [cFive, cFour]; positivity
  have positive := upsilon_pos d
  have small := upsilon_lt_one d
  have square : upsilon d ^ 2 ≤ 1 := by nlinarith
  have cube := mul_le_mul_of_nonneg_left square positive.le
  have coefficient : upsilon d ^ 3 / 1024 ≤ upsilon d / 4 := by nlinarith
  have gain := mul_le_mul_of_nonneg_right coefficient inverseThree
  dsimp only at previous
  change cFour⁻¹ ≤ upsilon d ^ 3 / 1024 * cThree⁻¹ -
    10 * ((d : ℝ) + 1) * cFive⁻¹ at previous
  nlinarith

end Boltzmann.Molecule.RawIncidence
