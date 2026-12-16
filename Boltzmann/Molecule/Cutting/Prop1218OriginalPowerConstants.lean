module

public import Boltzmann.Molecule.Cutting.Good
public import Mathlib.Tactic

/-!
# Original power choices supply the Stage 4 scalar constants

Definition 1.6(2), equation (1.31), and Footnote 4 permit
`cFour = cThree ^ 100`, `cFive = cFour ^ 100`. The exceptional faster
growths in that footnote concern the transitions 5 -> 6 and 7 -> 8,
not these two transitions. The dimension-dependent threshold below is
an explicit sufficient meaning of "cThree sufficiently large" for this
local use. It adds no external assumption and does not purport to supply
the entire hierarchy or the molecule/source hypotheses of Proposition 12.18.

The square in the gain is `(upsilon d) ^ 2`, with the same positive
`upsilon` already used by the actual Stage 4/5 consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

private theorem stageFour_scalar_of_ordered_constants
    (d : ℕ) {cThree cFour cFive : ℝ}
    (large : max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * ((upsilon d) ^ 2 / 10000000))) ≤ cThree)
    (fourOrder : cThree ≤ cFour) (fiveOrder : cThree ≤ cFive) :
    cFour⁻¹ ≤ upsilon d / 2 * ((upsilon d) ^ 2 / 10000000) -
      (d : ℝ) * (3 * cThree⁻¹ + 20 * cFive⁻¹) ∧
      20 * cFive⁻¹ ≤ 1 / 42 := by
  let gain := upsilon d / 2 * ((upsilon d) ^ 2 / 10000000)
  have gainPositive : 0 < gain := by
    dsimp [gain]
    have positive := upsilon_pos d
    positivity
  have baseLarge : 840 ≤ cThree := (le_max_left _ _).trans large
  have basePositive : 0 < cThree := lt_of_lt_of_le (by norm_num) baseLarge
  have inverseFour : cFour⁻¹ ≤ cThree⁻¹ := inv_anti₀ basePositive fourOrder
  have inverseFive : cFive⁻¹ ≤ cThree⁻¹ := inv_anti₀ basePositive fiveOrder
  have inverseNonnegative : 0 ≤ cThree⁻¹ := (inv_pos.mpr basePositive).le
  have budget : (1 + 23 * (d : ℝ)) * cThree⁻¹ ≤ gain := by
    have threshold : (1 + 23 * (d : ℝ)) / gain ≤ cThree :=
      (le_max_right _ _).trans large
    have multiplied := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ gainPositive).mp threshold) inverseNonnegative
    calc
      _ ≤ cThree * gain * cThree⁻¹ := multiplied
      _ = gain := by
        rw [mul_comm cThree gain, mul_assoc, mul_inv_cancel₀ basePositive.ne', mul_one]
  have aggregate : cFour⁻¹ + (d : ℝ) * (3 * cThree⁻¹ + 20 * cFive⁻¹) ≤ gain := by
    calc
      _ ≤ cThree⁻¹ + (d : ℝ) * (3 * cThree⁻¹ + 20 * cThree⁻¹) := by
        gcongr
      _ = (1 + 23 * (d : ℝ)) * cThree⁻¹ := by ring
      _ ≤ gain := budget
  have inverseSmall : cFive⁻¹ ≤ (840 : ℝ)⁻¹ :=
    inverseFive.trans (inv_anti₀ (by norm_num) baseLarge)
  constructor
  · change cFour⁻¹ ≤ gain - (d : ℝ) * (3 * cThree⁻¹ + 20 * cFive⁻¹)
    linarith
  · norm_num at inverseSmall ⊢
    linarith

/-- The paper's exact hundredth-power choices supply the strengthened
Stage 4 hierarchy and the scalar `20 / cFive ≤ 1 / 42`. Positivity and
both original parameter orders are consequences of the displayed threshold.
No degree, execution or output-budget certificate is an input. -/
theorem p1218_stageFour_constants_of_original_powers
    (d : ℕ) {cThree : ℝ}
    (large : max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * ((upsilon d) ^ 2 / 10000000))) ≤ cThree) :
    let cFour := cThree ^ 100
    let cFive := cFour ^ 100
    0 < cThree ∧ 0 < cFour ∧ 0 < cFive ∧
      cThree ≤ cFour ∧ cFour ≤ cFive ∧
      cFour⁻¹ ≤ upsilon d / 2 * ((upsilon d) ^ 2 / 10000000) -
        (d : ℝ) * (3 * cThree⁻¹ + 20 * cFive⁻¹) ∧
      20 * cFive⁻¹ ≤ 1 / 42 := by
  intro cFour cFive
  have baseLarge : 840 ≤ cThree := (le_max_left _ _).trans large
  have baseOne : 1 ≤ cThree := le_trans (by norm_num) baseLarge
  have basePositive : 0 < cThree := lt_of_lt_of_le (by norm_num) baseOne
  have fourOrder : cThree ≤ cFour := le_self_pow₀ baseOne (by norm_num)
  have fiveOrder : cFour ≤ cFive := le_self_pow₀ (baseOne.trans fourOrder) (by norm_num)
  exact ⟨basePositive, basePositive.trans_le fourOrder,
    basePositive.trans_le (fourOrder.trans fiveOrder), fourOrder, fiveOrder,
    stageFour_scalar_of_ordered_constants d large fourOrder (fourOrder.trans fiveOrder)⟩

/-- Multiplying the derived Stage 4 scalar estimate by the SAME original
nonnegative `rho` gives the actual consumer's bound, including `rho = 0`.
There is no additional small-constant premise. -/
theorem p1218_stageFour_rho_constants_of_original_powers
    (d : ℕ) {cThree rho : ℝ} (rhoNonnegative : 0 ≤ rho)
    (large : max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * ((upsilon d) ^ 2 / 10000000))) ≤ cThree) :
    20 * ((cThree ^ 100) ^ 100)⁻¹ * rho ≤ rho / 42 := by
  have scalar := (p1218_stageFour_constants_of_original_powers d large).2.2.2.2.2.2
  calc
    _ ≤ (1 / 42 : ℝ) * rho := mul_le_mul_of_nonneg_right scalar rhoNonnegative
    _ = rho / 42 := by ring

end Boltzmann.Molecule.RawIncidence
