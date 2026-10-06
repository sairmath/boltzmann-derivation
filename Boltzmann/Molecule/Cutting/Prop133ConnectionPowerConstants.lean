module

public import Boltzmann.Molecule.Cutting.Prop132GainArithmetic

/-!
# Original hundredth powers pay the connection-containing half of 13.3

The exact original choices cFour = cThree^100 and cFive = cFour^100
absorb the Reduction 2 upper full cost. The explicit lower threshold on
cThree is only a sufficient size for the original dimension-dependent
constant; no final output or gain inequality is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The original hundredth powers imply the scalar condition of the
actual connection-containing component branch in Proposition 13.3. -/
theorem p133_connection_half_constants_original_powers
    (d : ℕ) {cThree : ℝ}
    (large : max 2 ((1 + 10 * ((d : ℝ) + 1)) / (upsilon d ^ 3 / 1024)) ≤ cThree) :
    let cFour := cThree ^ 100
    let cFive := cFour ^ 100
    cFour⁻¹ ≤ upsilon d ^ 3 / 1024 * cThree⁻¹ - 10 * ((d : ℝ) + 1) * cFive⁻¹ := by
  intro cFour cFive
  have baseLarge : 2 ≤ cThree := (le_max_left _ _).trans large
  have positive : 0 < cThree := by linarith
  have one : 1 ≤ cThree := by linarith
  have squareOrder : cThree ^ 2 ≤ cFour := pow_le_pow_right₀ one (by norm_num)
  have fourOne : 1 ≤ cFour := one_le_pow₀ one
  have fiveOrder : cFour ≤ cFive := le_self_pow₀ fourOne (by norm_num)
  have inverseFour := inv_anti₀ (sq_pos_of_pos positive) squareOrder
  have inverseFive := inv_anti₀ (sq_pos_of_pos positive) (squareOrder.trans fiveOrder)
  have uPositive := upsilon_pos d
  have gainPositive : 0 < upsilon d ^ 3 / 1024 := by positivity
  have coefficient : 1 + 10 * ((d : ℝ) + 1) ≤ cThree * (upsilon d ^ 3 / 1024) :=
    (div_le_iff₀ gainPositive).mp ((le_max_right _ _).trans large)
  have scaled := mul_le_mul_of_nonneg_right coefficient (inv_nonneg.mpr (sq_nonneg cThree))
  have identity : cThree * (upsilon d ^ 3 / 1024) * (cThree ^ 2)⁻¹ =
      upsilon d ^ 3 / 1024 * cThree⁻¹ := by
    field_simp [positive.ne']
  rw [identity] at scaled
  have weighted := mul_le_mul_of_nonneg_left inverseFive (show 0 ≤ 10 * ((d : ℝ) + 1) by positivity)
  linarith

end Boltzmann.Molecule.RawIncidence
