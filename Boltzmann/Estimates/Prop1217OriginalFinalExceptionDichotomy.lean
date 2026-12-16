module

public import Boltzmann.Estimates.Prop1217OriginalLargeExceptionAbsorption

/-!
# The internal C11 split retains the original final-exception gain

Below the internal C11 threshold the original C4/C8 density pays the
half-upsilon loss of the actual final bad count. Above that threshold
the full Choice1/Choice3 coefficient pays the external 2*d*H loss.
The original C2, C3, C4, C5 and C8 conditions produce all constant orders.

These are scalar consumers of the original density and root readings.
They construct no physical estimate, cutting, final family or cell.
The original C12 large/small classification is unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem original_four_eight_order
    (d gamma L : ℕ) (layerPositive : 0 < L)
    (cTwo cThree cFour cFive cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (scale : cFive ^ (L * (gamma + 2)) ≤ cEight) :
    1 ≤ cFour ∧ cFour ≤ cEight ∧ 2 ≤ cEight := by
  have two : 2 ≤ cTwo := (le_max_left _ _).trans large
  have twoOne : 1 ≤ cTwo := by linarith
  have threeOne : 1 ≤ cThree := by rw [threePower]; exact one_le_pow₀ twoOne
  have fourOne : 1 ≤ cFour := by rw [fourPower]; exact one_le_pow₀ threeOne
  have fiveOne : 1 ≤ cFive := by rw [fivePower]; exact one_le_pow₀ fourOne
  have twoThree : cTwo ≤ cThree := by
    rw [threePower]
    exact le_self_pow₀ twoOne (by norm_num : (100 : ℕ) ≠ 0)
  have threeFour : cThree ≤ cFour := by
    rw [fourPower]
    exact le_self_pow₀ threeOne (by norm_num : (100 : ℕ) ≠ 0)
  have fourFive : cFour ≤ cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num : (100 : ℕ) ≠ 0)
  have exponent : 1 ≤ L * (gamma + 2) := by
    calc
      1 = 1 * 1 := by norm_num
      _ ≤ L * (gamma + 2) := Nat.mul_le_mul layerPositive (by omega)
  have fiveEight : cFive ≤ cEight :=
    (le_self_pow₀ fiveOne (by omega : L * (gamma + 2) ≠ 0)).trans scale
  exact ⟨fourOne, fourFive.trans fiveEight,
    two.trans (twoThree.trans (threeFour.trans (fourFive.trans fiveEight)))⟩

private theorem intermediate_constants
    (d : ℕ) (cFour cEight : ℝ)
    (fourOne : 1 ≤ cFour) (fourEight : cFour ≤ cEight) (eightTwo : 2 ≤ cEight) :
    let cEleven := ((cEight ^ 100) ^ 100) ^ 100
    let cTwelve := cEleven ^ 100
    let cThirteen := cTwelve ^ 100
    (cEleven⁻¹ + upsilon d / 2 * cEleven⁻¹ ≤ cFour⁻¹ * cEight⁻¹) ∧
      cThirteen⁻¹ ≤ cEleven⁻¹ := by
  intro cEleven cTwelve cThirteen
  have fourPositive : 0 < cFour := zero_lt_one.trans_le fourOne
  have eightPositive : 0 < cEight := by linarith
  have eightOne : 1 ≤ cEight := by linarith
  have nineOne : 1 ≤ cEight ^ 100 := one_le_pow₀ eightOne
  have tenOne : 1 ≤ (cEight ^ 100) ^ 100 := one_le_pow₀ nineOne
  have elevenOne : 1 ≤ cEleven := one_le_pow₀ tenOne
  have elevenPositive : 0 < cEleven := zero_lt_one.trans_le elevenOne
  have twelveOne : 1 ≤ cTwelve := one_le_pow₀ elevenOne
  have cube : cEight ^ 3 ≤ cEleven :=
    (pow_le_pow_right₀ eightOne (by norm_num : 3 ≤ 100)).trans
      ((le_self_pow₀ nineOne (by norm_num : (100 : ℕ) ≠ 0)).trans
        (le_self_pow₀ tenOne (by norm_num : (100 : ℕ) ≠ 0)))
  have product : 2 * (cFour * cEight) ≤ cEleven := by
    have square := mul_le_mul_of_nonneg_right fourEight eightPositive.le
    have scaled := mul_le_mul_of_nonneg_right eightTwo (sq_nonneg cEight)
    nlinarith
  have inverse := inv_anti₀ (by positivity : 0 < 2 * (cFour * cEight)) product
  have first : cEleven⁻¹ ≤ (cFour⁻¹ * cEight⁻¹) / 2 := by
    calc
      _ ≤ (2 * (cFour * cEight))⁻¹ := inverse
      _ = _ := by field_simp [fourPositive.ne', eightPositive.ne']
  have uSmall := upsilon_lt_one d
  have penalty : upsilon d / 2 * cEleven⁻¹ ≤ (1 / 2 : ℝ) * cEleven⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr elevenPositive.le)
  have elevenThirteen : cEleven ≤ cThirteen :=
    (le_self_pow₀ elevenOne (by norm_num : (100 : ℕ) ≠ 0)).trans
      (le_self_pow₀ twelveOne (by norm_num : (100 : ℕ) ≠ 0))
  refine ⟨?_, inv_anti₀ elevenPositive elevenThirteen⟩
  nlinarith [inv_nonneg.mpr elevenPositive.le]

/-- The original base density pays the actual final bad loss throughout
the intermediate portion of the original C12 large branch, up to C11.
All constant orders come from the original powers and scale. -/
theorem q1217_original_intermediate_exception_absorption
    (d gamma L : ℕ) (layerPositive : 0 < L)
    (cTwo cThree cFour cFive cEight rho rhoThird finalBad : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (scale : cFive ^ (L * (gamma + 2)) ≤ cEight)
    (rhoNonnegative : 0 ≤ rho) (density : cEight⁻¹ * rho ≤ rhoThird)
    (badSmall : finalBad ≤ (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * rho) :
    (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * rho ≤
      cFour⁻¹ * rhoThird - upsilon d / 2 * finalBad := by
  obtain ⟨fourOne, fourEight, eightTwo⟩ := original_four_eight_order
    d gamma L layerPositive cTwo cThree cFour cFive cEight
    threePower fourPower fivePower large scale
  have constants := intermediate_constants d cFour cEight fourOne fourEight eightTwo
  dsimp only at constants
  have weighted := mul_le_mul_of_nonneg_right constants.1 rhoNonnegative
  have retained := mul_le_mul_of_nonneg_left density
    (inv_nonneg.mpr (zero_le_one.trans fourOne))
  have loss := mul_le_mul_of_nonneg_left badSmall
    (show 0 ≤ upsilon d / 2 by have := upsilon_pos d; positivity)
  nlinarith only [weighted, retained, loss]

/-- The base estimate and the actual dense-family Choice1/Choice3 gain
cover both sides of the internal C11 split. The final bad count is not
bounded or constructed here, and no global physical estimate is assumed. -/
theorem q1217_original_final_exception_gain_dichotomy
    (d gamma L : ℕ) (layerPositive : 0 < L)
    (cTwo cThree cFour cFive cEight rho rhoThird finalBad H : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (fiveThin : 10 * ((L * (gamma + 2) : ℕ) : ℝ) ≤ cFive)
    (scale : cFive ^ (L * (gamma + 2)) ≤ cEight)
    (rhoNonnegative : 0 ≤ rho) (density : cEight⁻¹ * rho ≤ rhoThird)
    (rootSmall : H ≤ ((((cEight ^ 100) ^ 100) ^ 100) ^ 100)⁻¹ * rho) :
    (((((cEight ^ 100) ^ 100) ^ 100) ^ 100) ^ 100)⁻¹ * rho ≤
      max (cFour⁻¹ * rhoThird - upsilon d / 2 * finalBad)
        (upsilon d ^ 2 /
          (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) * finalBad -
            2 * (d : ℝ) * H) := by
  rcases le_total finalBad ((((cEight ^ 100) ^ 100) ^ 100)⁻¹ * rho) with small | big
  · have base := q1217_original_intermediate_exception_absorption d gamma L layerPositive
      cTwo cThree cFour cFive cEight rho rhoThird finalBad threePower fourPower fivePower
      large scale rhoNonnegative density small
    obtain ⟨fourOne, fourEight, eightTwo⟩ := original_four_eight_order
      d gamma L layerPositive cTwo cThree cFour cFive cEight
      threePower fourPower fivePower large scale
    have constants := intermediate_constants d cFour cEight fourOne fourEight eightTwo
    dsimp only at constants
    have retained := mul_le_mul_of_nonneg_right constants.2 rhoNonnegative
    exact (retained.trans base).trans (le_max_left _ _)
  · have localGain := q1217_original_large_exception_absorption d gamma L layerPositive
      cTwo cThree cFour cFive cEight rho finalBad H threePower fourPower fivePower
      large fiveThin scale rhoNonnegative big rootSmall
    exact localGain.trans (le_max_right _ _)

end Boltzmann.HardSphere
