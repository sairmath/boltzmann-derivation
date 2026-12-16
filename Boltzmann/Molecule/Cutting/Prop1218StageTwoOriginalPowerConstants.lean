module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourOriginalEquation

/-!
# The same original powers pay the Stage 2 large branch

For the original hundredth powers, the lower and upper full costs sum to
at most cTwo inverse. The printed X1-free Stage 2 gain coefficient dominates
the dimension cost using d*upsilon(d) <= 1. No branch count is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The original powers also imply both scalar conditions of the actual
Stage 2 large-branch completion, at the same cTwo and rho3. -/
theorem p1218_stageTwo_constants_of_original_powers
    (d : ℕ) {cTwo rho3 : ℝ} (rhoNonneg : 0 ≤ rho3) (large : 12 ≤ cTwo) :
    let cThree := cTwo ^ 100
    let cFour := cThree ^ 100
    let cFive := cFour ^ 100
    cThree⁻¹ * rho3 + 10 * cFive⁻¹ * rho3 ≤ cTwo⁻¹ * rho3 ∧
      cFour⁻¹ ≤ upsilon d / 20 * ((10 / upsilon d) ^ 4 * cTwo⁻¹) -
        (d : ℝ) * (2 * cTwo⁻¹ + 0) := by
  intro cThree cFour cFive
  have twoPositive : 0 < cTwo := lt_of_lt_of_le (by norm_num) large
  have twoOne : 1 ≤ cTwo := le_trans (by norm_num) large
  have threeOrder : cTwo ≤ cThree := le_self_pow₀ twoOne (by norm_num)
  have fourOrder : cThree ≤ cFour := le_self_pow₀ (twoOne.trans threeOrder) (by norm_num)
  have fiveOrder : cFour ≤ cFive := le_self_pow₀ ((twoOne.trans threeOrder).trans fourOrder) (by norm_num)
  have threePositive : 0 < cThree := twoPositive.trans_le threeOrder
  have square : cTwo ^ 2 ≤ cThree := pow_le_pow_right₀ twoOne (by norm_num)
  have eleven : 11 * cTwo ≤ cThree := by nlinarith
  have inverseBudget := inv_anti₀ (by positivity : (0 : ℝ) < 11 * cTwo) eleven
  have inverseFive := inv_anti₀ threePositive (fourOrder.trans fiveOrder)
  have inverseFour := inv_anti₀ twoPositive (threeOrder.trans fourOrder)
  rw [mul_inv_rev] at inverseBudget
  norm_num at inverseBudget
  have cost : cThree⁻¹ + 10 * cFive⁻¹ ≤ cTwo⁻¹ := by linarith
  have uPositive := upsilon_pos d
  have uSmall := (upsilon_lt_one d).le
  have invPositive := (inv_pos.mpr uPositive).le
  have dimension := mul_le_mul_of_nonneg_right (p1218_dimension_mul_upsilon_le_one d) invPositive
  have one := mul_le_mul_of_nonneg_right uSmall invPositive
  simp only [mul_assoc, mul_inv_cancel₀ uPositive.ne', mul_one, one_mul] at dimension one
  have cube : (upsilon d)⁻¹ ≤ ((upsilon d)⁻¹) ^ 3 := le_self_pow₀ one (by norm_num)
  have coefficient : 1 + 2 * (d : ℝ) ≤ 500 * ((upsilon d)⁻¹) ^ 3 := by linarith
  have scaled := mul_le_mul_of_nonneg_right coefficient (inv_pos.mpr twoPositive).le
  have identity : upsilon d / 20 * (10 / upsilon d) ^ 4 = 500 * ((upsilon d)⁻¹) ^ 3 := by
    field_simp [uPositive.ne']
    ring
  constructor
  · have scaledCost := mul_le_mul_of_nonneg_right cost rhoNonneg
    nlinarith
  · rw [← mul_assoc (upsilon d / 20), identity]
    nlinarith

end Boltzmann.Molecule.RawIncidence
