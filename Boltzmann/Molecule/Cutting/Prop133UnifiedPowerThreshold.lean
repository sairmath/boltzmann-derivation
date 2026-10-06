module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionPowerConstants
public import Boltzmann.Molecule.Cutting.Prop133UpperConnectionPowerConstants

/-!
# One original cTwo threshold pays both parts of Proposition 13.3

The sufficient dimension-dependent cTwo size already used by Part 2
implies Part 1's cThree size after the printed cThree = cTwo^100.
Thus combining the two source cases requires no extra constant choice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The printed first hundredth power turns the existing original Part 2
threshold into the same Part 1 threshold used by both component halves. -/
theorem p133_original_cTwo_threshold_implies_cThree
    (d : ℕ) {cTwo : ℝ}
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo) :
    max 2 ((1 + 10 * ((d : ℝ) + 1)) / (upsilon d ^ 3 / 1024)) ≤ cTwo ^ 100 := by
  have base : 2 ≤ cTwo := (le_max_left _ _).trans large
  have positive : 0 < cTwo := by linarith
  have one : 1 ≤ cTwo := by linarith
  have square : 4 ≤ cTwo ^ 2 := by nlinarith
  have fourth : 16 ≤ cTwo ^ 4 := by nlinarith [sq_nonneg (cTwo ^ 2 - 4)]
  have fifth := mul_le_mul_of_nonneg_right fourth positive.le
  have order : cTwo ^ 5 ≤ cTwo ^ 100 := pow_le_pow_right₀ one (by norm_num)
  have growth : 16 * cTwo ≤ cTwo ^ 100 := by nlinarith
  have uPositive := upsilon_pos d
  have gainPositive : 0 < upsilon d ^ 3 / 512 := by positivity
  have halfPositive : 0 < upsilon d ^ 3 / 1024 := by positivity
  have coefficient : 2 + 11 * (d : ℝ) ≤ cTwo * (upsilon d ^ 3 / 512) :=
    (div_le_iff₀ gainPositive).mp ((le_max_right _ _).trans large)
  apply max_le
  · exact base.trans (le_self_pow₀ one (by norm_num))
  · apply (div_le_iff₀ halfPositive).mpr
    have weighted := mul_le_mul_of_nonneg_right growth halfPositive.le
    nlinarith

end Boltzmann.Molecule.RawIncidence
