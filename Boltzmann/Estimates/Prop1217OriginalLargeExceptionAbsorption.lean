module

public import Boltzmann.Estimates.Prop1217OriginalExceptionNumericAbsorption

/-!
# The original powers pay the large final-exception subcase

The actual dense-layer Choice1/Choice3 coefficient retains its full
upsilon, dimension, Gamma and L dependence. The original C2 threshold,
C5 thin-layer bound and C8 scale imply its lower bound. Original successive
hundredth powers then pay the external 2*d*H cost in the internal C11
subcase of the original C12 large-family branch. This is a scalar consumer;
it constructs no global Run, external cutting ledger or physical estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem hierarchy_reads
    (d gamma L : ℕ) (layerPositive : 0 < L)
    (cTwo cThree cFour cFive cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (fiveThin : 10 * ((L * (gamma + 2) : ℕ) : ℝ) ≤ cFive)
    (scale : cFive ^ (L * (gamma + 2)) ≤ cEight) :
    0 < cTwo ∧ 1 ≤ cTwo ∧ cTwo ≤ cFive ∧ cFive ^ 2 ≤ cEight ∧
      2 * (d : ℝ) + 1 ≤ cEight ∧
      8 * ((d : ℝ) + 1) ≤ upsilon d ^ 2 * cTwo ∧
      (L : ℝ) * ((gamma : ℝ) + 2) ≤ cFive := by
  have two : 2 ≤ cTwo := (le_max_left _ _).trans large
  have positive : 0 < cTwo := by linarith
  have one : 1 ≤ cTwo := by linarith
  have threeOne : 1 ≤ cThree := by rw [threePower]; exact one_le_pow₀ one
  have fourOne : 1 ≤ cFour := by rw [fourPower]; exact one_le_pow₀ threeOne
  have fiveOne : 1 ≤ cFive := by rw [fivePower]; exact one_le_pow₀ fourOne
  have twoThree : cTwo ≤ cThree := by
    rw [threePower]
    exact le_self_pow₀ one (by norm_num : (100 : ℕ) ≠ 0)
  have threeFour : cThree ≤ cFour := by
    rw [fourPower]
    exact le_self_pow₀ threeOne (by norm_num : (100 : ℕ) ≠ 0)
  have fourFive : cFour ≤ cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num : (100 : ℕ) ≠ 0)
  have twoFive : cTwo ≤ cFive := twoThree.trans (threeFour.trans fourFive)
  have exponent : 2 ≤ L * (gamma + 2) := by
    calc
      2 = 1 * 2 := by norm_num
      _ ≤ L * (gamma + 2) := Nat.mul_le_mul layerPositive (by omega)
  have squareEight : cFive ^ 2 ≤ cEight :=
    (pow_le_pow_right₀ fiveOne exponent).trans scale
  have fiveEight : cFive ≤ cEight :=
    (le_self_pow₀ fiveOne (by norm_num : (2 : ℕ) ≠ 0)).trans squareEight
  have uPositive := upsilon_pos d
  have uSmall := upsilon_lt_one d
  have square : upsilon d ^ 2 ≤ 1 := by nlinarith
  have cubeSquare : upsilon d ^ 3 ≤ upsilon d ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (upsilon d)) (show 0 ≤ 1 - upsilon d by linarith)]
  have cube : upsilon d ^ 3 ≤ 1 := cubeSquare.trans square
  have baseCoefficient : 2 + 11 * (d : ℝ) ≤ cTwo * (upsilon d ^ 3 / 512) :=
    (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans large)
  have dimensionNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have cubeBound := mul_le_mul_of_nonneg_left cube positive.le
  have squareBound := mul_le_mul_of_nonneg_left cubeSquare positive.le
  have dimension : 2 * (d : ℝ) + 1 ≤ cTwo := by
    nlinarith only [dimensionNonnegative, cubeBound, baseCoefficient]
  have squared : 8 * ((d : ℝ) + 1) ≤ upsilon d ^ 2 * cTwo := by
    nlinarith only [dimensionNonnegative, squareBound, baseCoefficient]
  have realThin : 10 * ((L : ℝ) * ((gamma : ℝ) + 2)) ≤ cFive := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using fiveThin
  have thinNonnegative : 0 ≤ (L : ℝ) * ((gamma : ℝ) + 2) := by positivity
  have thin : (L : ℝ) * ((gamma : ℝ) + 2) ≤ cFive := by linarith
  exact ⟨positive, one, twoFive, squareEight, dimension.trans (twoFive.trans fiveEight), squared, thin⟩

/-- The actual original hierarchy supplies the dense-layer coefficient
bound; the coefficient itself is never a standing success premise. -/
theorem q1217_original_choice13_theta_constant
    (d gamma L : ℕ) (layerPositive : 0 < L)
    (cTwo cThree cFour cFive cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (fiveThin : 10 * ((L * (gamma + 2) : ℕ) : ℝ) ≤ cFive)
    (scale : cFive ^ (L * (gamma + 2)) ≤ cEight) :
    cEight⁻¹ ≤ upsilon d ^ 2 /
      (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) := by
  obtain ⟨twoPositive, _twoOne, twoFive, squareEight, _dimensionEight, squared, thin⟩ :=
    hierarchy_reads d gamma L layerPositive cTwo cThree cFour cFive cEight
      threePower fourPower fivePower large fiveThin scale
  have fivePositive : 0 < cFive := twoPositive.trans_le twoFive
  have eightPositive : 0 < cEight := (sq_pos_of_pos fivePositive).trans_le squareEight
  have uPositive := upsilon_pos d
  have uSmall := upsilon_lt_one d
  have realLayerPositive : (0 : ℝ) < L := Nat.cast_pos.mpr layerPositive
  have gammaNonnegative : (0 : ℝ) ≤ gamma := Nat.cast_nonneg _
  have dimensionNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  let h := upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)
  have hPositive : 0 < h := by dsimp only [h]; positivity
  have hBound : h ≤ ((d : ℝ) + 1) * ((gamma : ℝ) + 2) := by
    have gammaBound := mul_le_mul_of_nonneg_right uSmall.le
      (show 0 ≤ (gamma : ℝ) + 1 by positivity)
    dsimp only [h]
    nlinarith [mul_nonneg dimensionNonnegative gammaNonnegative]
  have hLayer := mul_le_mul_of_nonneg_right hBound realLayerPositive.le
  have squaredLayer := mul_le_mul_of_nonneg_right squared
    (show 0 ≤ (L : ℝ) * ((gamma : ℝ) + 2) by positivity)
  have thinCost := mul_le_mul_of_nonneg_left thin
    (show 0 ≤ upsilon d ^ 2 * cTwo by positivity)
  have squareCost := mul_le_mul_of_nonneg_right twoFive
    (show 0 ≤ upsilon d ^ 2 * cFive by positivity)
  have scaleCost := mul_le_mul_of_nonneg_left squareEight (sq_nonneg (upsilon d))
  have denominatorBound : 8 * h * (L : ℝ) ≤ upsilon d ^ 2 * cEight := by
    nlinarith only [hLayer, squaredLayer, thinCost, squareCost, scaleCost]
  have denominatorPositive : 0 < 8 * h * (L : ℝ) := by positivity
  apply (le_div_iff₀ denominatorPositive).mpr
  calc
    _ ≤ cEight⁻¹ * (upsilon d ^ 2 * cEight) :=
      mul_le_mul_of_nonneg_left denominatorBound (inv_pos.mpr eightPositive).le
    _ = upsilon d ^ 2 := by field_simp [eightPositive.ne']

/-- The original C11/C12/C13 powers pay the full external 2*d*H cost
when the actual final exception count lies in the internal C11 large side. -/
theorem q1217_original_large_exception_constants
    (d gamma L : ℕ) (layerPositive : 0 < L)
    (cTwo cThree cFour cFive cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (fiveThin : 10 * ((L * (gamma + 2) : ℕ) : ℝ) ≤ cFive)
    (scale : cFive ^ (L * (gamma + 2)) ≤ cEight) :
    let theta := upsilon d ^ 2 /
      (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ))
    let cEleven := ((cEight ^ 100) ^ 100) ^ 100
    let cTwelve := cEleven ^ 100
    let cThirteen := cTwelve ^ 100
    cThirteen⁻¹ ≤ theta * cEleven⁻¹ - 2 * (d : ℝ) * cTwelve⁻¹ := by
  intro theta cEleven cTwelve cThirteen
  obtain ⟨twoPositive, twoOne, twoFive, squareEight, dimensionEight, _squared, _thin⟩ :=
    hierarchy_reads d gamma L layerPositive cTwo cThree cFour cFive cEight
      threePower fourPower fivePower large fiveThin scale
  have thetaBound := q1217_original_choice13_theta_constant d gamma L layerPositive
    cTwo cThree cFour cFive cEight threePower fourPower fivePower large fiveThin scale
  change cEight⁻¹ ≤ theta at thetaBound
  have fivePositive : 0 < cFive := twoPositive.trans_le twoFive
  have eightPositive : 0 < cEight := (sq_pos_of_pos fivePositive).trans_le squareEight
  have eightOne : 1 ≤ cEight := by
    have fiveOne := twoOne.trans twoFive
    exact fiveOne.trans ((le_self_pow₀ fiveOne (by norm_num : (2 : ℕ) ≠ 0)).trans squareEight)
  have nineOne : 1 ≤ cEight ^ 100 := one_le_pow₀ eightOne
  have tenOne : 1 ≤ (cEight ^ 100) ^ 100 := one_le_pow₀ nineOne
  have elevenOne : 1 ≤ cEleven := one_le_pow₀ tenOne
  have elevenPositive : 0 < cEleven := zero_lt_one.trans_le elevenOne
  have twelveOne : 1 ≤ cTwelve := one_le_pow₀ elevenOne
  have twelvePositive : 0 < cTwelve := zero_lt_one.trans_le twelveOne
  have squareEleven : cEight ^ 2 ≤ cEleven :=
    (pow_le_pow_right₀ eightOne (by norm_num : 2 ≤ 100)).trans
      ((le_self_pow₀ nineOne (by norm_num : (100 : ℕ) ≠ 0)).trans
        (le_self_pow₀ tenOne (by norm_num : (100 : ℕ) ≠ 0)))
  have squareTwelve : cEleven ^ 2 ≤ cTwelve :=
    pow_le_pow_right₀ elevenOne (by norm_num : 2 ≤ 100)
  have weightedEight := mul_le_mul_of_nonneg_right dimensionEight eightPositive.le
  have base : (2 * (d : ℝ) + 1) * cEight ≤ cEleven := by
    nlinarith only [weightedEight, squareEleven]
  have weightedEleven := mul_le_mul_of_nonneg_right base elevenPositive.le
  have product : ((2 * (d : ℝ) + 1) * cEight) * cEleven ≤ cTwelve := by
    nlinarith only [weightedEleven, squareTwelve]
  have dimensionNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have coefficientPositive : 0 < 2 * (d : ℝ) + 1 := by positivity
  have inverse := inv_anti₀
    (mul_pos (mul_pos coefficientPositive eightPositive) elevenPositive) product
  have payment : (2 * (d : ℝ) + 1) * cTwelve⁻¹ ≤ cEight⁻¹ * cEleven⁻¹ := by
    calc
      _ ≤ (2 * (d : ℝ) + 1) * (((2 * (d : ℝ) + 1) * cEight) * cEleven)⁻¹ :=
        mul_le_mul_of_nonneg_left inverse coefficientPositive.le
      _ = _ := by
        field_simp [coefficientPositive.ne', eightPositive.ne', elevenPositive.ne']
  have thirteenOrder : cTwelve ≤ cThirteen :=
    le_self_pow₀ twelveOne (by norm_num : (100 : ℕ) ≠ 0)
  have inverseThirteen := inv_anti₀ twelvePositive thirteenOrder
  have retained := mul_le_mul_of_nonneg_right thetaBound (inv_nonneg.mpr elevenPositive.le)
  nlinarith only [payment, inverseThirteen, retained]

/-- Scalar consumer of the real final-family and external-root readings
on the large side of the internal C11 split. It supplies no global ledger. -/
theorem q1217_original_large_exception_absorption
    (d gamma L : ℕ) (layerPositive : 0 < L)
    (cTwo cThree cFour cFive cEight rho finalBad H : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (fiveThin : 10 * ((L * (gamma + 2) : ℕ) : ℝ) ≤ cFive)
    (scale : cFive ^ (L * (gamma + 2)) ≤ cEight)
    (rhoNonnegative : 0 ≤ rho)
    (badLarge : (((cEight ^ 100) ^ 100) ^ 100)⁻¹ * rho ≤ finalBad)
    (rootSmall : H ≤ ((((cEight ^ 100) ^ 100) ^ 100) ^ 100)⁻¹ * rho) :
    (((((cEight ^ 100) ^ 100) ^ 100) ^ 100) ^ 100)⁻¹ * rho ≤
      upsilon d ^ 2 /
        (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) * finalBad -
          2 * (d : ℝ) * H := by
  have coefficient := q1217_original_large_exception_constants d gamma L layerPositive
    cTwo cThree cFour cFive cEight threePower fourPower fivePower large fiveThin scale
  dsimp only at coefficient
  have uPositive := upsilon_pos d
  have realLayerPositive : (0 : ℝ) < L := Nat.cast_pos.mpr layerPositive
  have thetaNonnegative : 0 ≤ upsilon d ^ 2 /
      (8 * (upsilon d * ((gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) := by positivity
  have density := mul_le_mul_of_nonneg_left badLarge thetaNonnegative
  have rootCost := mul_le_mul_of_nonneg_left rootSmall (show 0 ≤ 2 * (d : ℝ) by positivity)
  have weighted := mul_le_mul_of_nonneg_right coefficient rhoNonnegative
  nlinarith only [weighted, density, rootCost]

end Boltzmann.HardSphere
