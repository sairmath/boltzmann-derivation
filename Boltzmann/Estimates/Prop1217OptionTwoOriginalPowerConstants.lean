module

public import Boltzmann.Molecule.Cutting.Prop133UpperConnectionPowerConstants

/-!
# The original powers pay the full actual Option 2 weak gain

Use the same sufficiently-large original cTwo threshold already used
for the actual upper-connection branch. Its much smaller cubic upsilon
coefficient implies the linear upsilon coefficient available from the
proved weak count / 2 gain. Keep all printed hundredth-power choices and
the full 100*cFive inverse Four cost; no net-gain premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The existing original source threshold and exact hundredth powers
pay the actual Option 2 costs and leave cFour inverse of rhoThird. -/
theorem q1217_option2_constants_original_powers
    (d : ℕ) {cTwo : ℝ}
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo) :
    let cThree := cTwo ^ 100
    let cFour := cThree ^ 100
    let cFive := cFour ^ 100
    cFour⁻¹ ≤ upsilon d / 4 * cTwo⁻¹ -
      (d : ℝ) * (cThree⁻¹ + 100 * cFive⁻¹) := by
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
  have uSmall := upsilon_lt_one d
  have square : upsilon d ^ 2 ≤ 1 := by nlinarith
  have cube := mul_le_mul_of_nonneg_left square uPositive.le
  have compare : 128 * (upsilon d ^ 3 / 512) ≤ upsilon d / 4 := by nlinarith
  have weighted := mul_le_mul_of_nonneg_left compare positive.le
  have gainPositive : 0 < upsilon d ^ 3 / 512 := by positivity
  have baseCoefficient : 2 + 11 * (d : ℝ) ≤ cTwo * (upsilon d ^ 3 / 512) :=
    (div_le_iff₀ gainPositive).mp ((le_max_right _ _).trans large)
  have dimension : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have coefficient : 1 + 101 * (d : ℝ) ≤ cTwo * (upsilon d / 4) := by nlinarith
  have scaled := mul_le_mul_of_nonneg_right coefficient (inv_nonneg.mpr (sq_nonneg cTwo))
  have identity : cTwo * (upsilon d / 4) * (cTwo ^ 2)⁻¹ = upsilon d / 4 * cTwo⁻¹ := by
    field_simp [positive.ne']
  rw [identity] at scaled
  have lowerCost := mul_le_mul_of_nonneg_left inverseThree dimension
  have upperCost := mul_le_mul_of_nonneg_left inverseFive (show 0 ≤ 100 * (d : ℝ) by positivity)
  nlinarith

end Boltzmann.HardSphere
