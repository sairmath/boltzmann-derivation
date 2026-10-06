module

public import Boltzmann.Molecule.Cutting.Prop132GainArithmetic

/-!
# Original hundredth powers pay Proposition 13.3 Part 2

The original hierarchy cThree=cTwo^100, cFour=cThree^100 and
cFive=cFour^100 absorbs both the actual lower-component dual cost and
the detached upper preprocessing cost. The hypothesis fixes only a
sufficient dimension-dependent size of the source constant cTwo.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The printed hundredth powers imply the scalar source hierarchy for
the actual preprocessed general C/O 2CONNDN branch. -/
theorem p133_upper_connection_constants_original_powers
    (d : ℕ) {cTwo : ℝ}
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo) :
    let cThree := cTwo ^ 100
    let cFour := cThree ^ 100
    let cFive := cFour ^ 100
    cFour⁻¹ ≤ upsilon d ^ 3 / 512 * cTwo⁻¹ -
      ((d : ℝ) + 1) * cThree⁻¹ - 10 * (d : ℝ) * cFive⁻¹ := by
  intro cThree cFour cFive
  have baseLarge : 2 ≤ cTwo := (le_max_left _ _).trans large
  have positive : 0 < cTwo := by linarith
  have one : 1 ≤ cTwo := by linarith
  have squareOrder : cTwo ^ 2 ≤ cThree := pow_le_pow_right₀ one (by norm_num)
  have threeOne : 1 ≤ cThree := one_le_pow₀ one
  have fourOrder : cThree ≤ cFour := le_self_pow₀ threeOne (by norm_num)
  have fourOne : 1 ≤ cFour := threeOne.trans fourOrder
  have fiveOrder : cFour ≤ cFive := le_self_pow₀ fourOne (by norm_num)
  have inverseThree := inv_anti₀ (sq_pos_of_pos positive) squareOrder
  have inverseFour := inv_anti₀ (sq_pos_of_pos positive) (squareOrder.trans fourOrder)
  have inverseFive := inv_anti₀ (sq_pos_of_pos positive) (squareOrder.trans (fourOrder.trans fiveOrder))
  have uPositive := upsilon_pos d
  have gainPositive : 0 < upsilon d ^ 3 / 512 := by positivity
  have coefficient : 2 + 11 * (d : ℝ) ≤ cTwo * (upsilon d ^ 3 / 512) :=
    (div_le_iff₀ gainPositive).mp ((le_max_right _ _).trans large)
  have scaled := mul_le_mul_of_nonneg_right coefficient (inv_nonneg.mpr (sq_nonneg cTwo))
  have identity : cTwo * (upsilon d ^ 3 / 512) * (cTwo ^ 2)⁻¹ =
      upsilon d ^ 3 / 512 * cTwo⁻¹ := by
    field_simp [positive.ne']
  rw [identity] at scaled
  have lowerCost := mul_le_mul_of_nonneg_left inverseThree (show 0 ≤ (d : ℝ) + 1 by positivity)
  have upperCost := mul_le_mul_of_nonneg_left inverseFive (show 0 ≤ 10 * (d : ℝ) by positivity)
  nlinarith

end Boltzmann.Molecule.RawIncidence
