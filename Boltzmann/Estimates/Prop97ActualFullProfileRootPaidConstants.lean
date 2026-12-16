module

public import Boltzmann.Estimates.Prop97ActualFullProfileHalfConstants

/-!
# The exact original-root and Gamma recollision payments

Consume one prior full-profile numerical choice, then derive the two
payments for the same root-paid remainder. No constant is selected again
and no source count, gain, or deletion budget is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The original total recollisions use the actual Ten denominator.
The two additional fields pay its Gamma coefficient and the real roots. -/
theorem half_common_full_profile_root_paid_constants
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (positiveLayers : 0 < L) :
    let theta : ℝ := upsilon d ^ 2 / (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)))
    let alpha : ℝ := theta / (160 * (L : ℝ))
    let delta : ℝ := (d : ℝ) + upsilon d / 2
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    ∃ (cTwo cThree cFour : ℝ) (K : LayerSelectionConstants) (cEight : ℝ)
        (constants : CombinationConstants),
      (
      cThree = cTwo ^ (100 : ℕ) ∧
      cFour = cThree ^ (100 : ℕ) ∧
      K.cFive = cFour ^ (100 : ℕ) ∧
      max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo ∧
      2 ≤ K.cFive ∧
      32 ≤ K.cSix ∧
      3 ≤ K.cSeven ∧
      4 ≤ K.cTen ∧
      2 ≤ cEight ∧
      10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive ∧
      10 * K.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ K.cSix ∧
      2 * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2) + 1) ≤ K.cSeven ∧
      (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix ∧
      K.cFive ≤ cEight ∧
      4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) ≤ cEight ∧
      K.cTen = (cEight ^ 100) ^ 100 ∧
      K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100 ∧
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ∧
      2560 * ((d : ℝ) - 1) ≤ upsilon d * K.cFive ∧
      1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen ∧
      2 * K.cSeven ^ L < K.cTwelve ∧
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (Gamma + 2)) ∧
      8 * delta ≤ alpha * K.cFive ∧
      4 * delta * cEight ≤ alpha * K.cTen ∧
      constants.caseBase = (268435456 : ℝ) ∧
      9 * K.cTwelve ≤ constants.cTwelve ∧
      1440 * cEight ≤ constants.cTwelve ∧
      5760 * cEight ≤ upsilon d * constants.cThirteen ∧
      9 / upsilon d ≤ constants.cThirteen ∧
      34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen ∧
      2 * ((B : ℝ) + 1) / constants.cTwelve + (7 * (B : ℝ) + 1) / 160 ≤
        constants.cStar ∧
      18 * cEight ≤ alpha * constants.cThirteen ∧
      4 * delta * cEight * (2 * (Gamma : ℝ) + 5) ≤ alpha * K.cTen ∧
      72 * delta * cEight ≤ alpha * constants.cTwelve := by
  intro theta alpha delta B
  have produced := half_common_full_profile_layer_and_combination_constants
    d L Gamma dimension positiveLayers
  dsimp only at produced
  obtain ⟨cTwo, cThree, cFour, K, cEight, constants, fields, fiveDebt, tenDebt,
    caseBase, rootPayment, residualPayment, halfGain, directGain, largeRootGain,
    casePayment, fullGain⟩ := produced
  have originalFields := fields
  obtain ⟨_threeEq, _fourEq, _fiveEq, _large, _fiveTwo, sixThirtyTwo,
    sevenThree, _tenFour, eightTwo, _fiveThin, _sixGrowth, _sevenGrowth,
    hierarchy, fiveEight, scale, tenEq, twelveEq, _weakThin,
    _fivePayment, _tenPayment, _top, _strongThin⟩ := fields
  have alphaPositive : 0 < alpha := by
    dsimp only [alpha, theta]
    have dPositive : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega : 0 < d)
    have layerPositive : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr positiveLayers
    have uPositive := upsilon_pos d
    positivity
  have deltaNonnegative : 0 ≤ delta := by
    dsimp only [delta]
    exact add_nonneg (Nat.cast_nonneg d)
      (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
  have gammaNonnegative : 0 ≤ (Gamma : ℝ) := Nat.cast_nonneg _
  have sixOne : 1 ≤ K.cSix := by linarith
  have sevenOne : 1 ≤ K.cSeven := by linarith
  have fiveOne : 1 ≤ K.cFive := K.one_le_cFive
  have eightOne : 1 ≤ cEight := by linarith
  have eightNonnegative : 0 ≤ cEight := by linarith
  have sixPower : K.cSix ≤ K.cSix ^ (Gamma + 1) :=
    le_self_pow₀ sixOne (by omega : Gamma + 1 ≠ 0)
  have sevenPower : 1 ≤ K.cSeven ^ L := one_le_pow₀ sevenOne
  have fivePower : 1 ≤ K.cFive ^ (L * (Gamma + 2)) := one_le_pow₀ fiveOne
  have multiplier : 1 ≤ 4 * K.cSeven ^ L * K.cFive ^ (L * (Gamma + 2)) := by
    nlinarith [mul_le_mul_of_nonneg_right sevenPower
      (show 0 ≤ K.cFive ^ (L * (Gamma + 2)) by positivity)]
  have sixEight : K.cSix ≤ cEight := by
    calc
      K.cSix ≤ K.cSix ^ (Gamma + 1) := sixPower
      _ ≤ (4 * K.cSeven ^ L * K.cFive ^ (L * (Gamma + 2))) *
          K.cSix ^ (Gamma + 1) :=
        le_mul_of_one_le_left (by positivity) multiplier
      _ = 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) *
          K.cFive ^ (L * (Gamma + 2)) := by ring
      _ ≤ cEight := scale
  have gammaEight : (3 * (Gamma : ℝ) + 14) * K.cFive ≤ cEight :=
    hierarchy.trans sixEight
  have gammaCoefficient : 0 ≤ 3 * (Gamma : ℝ) + 14 := by positivity
  have weightedFive : 8 * delta * (3 * (Gamma : ℝ) + 14) ≤ alpha * cEight := by
    calc
      _ ≤ (alpha * K.cFive) * (3 * (Gamma : ℝ) + 14) :=
        mul_le_mul_of_nonneg_right fiveDebt gammaCoefficient
      _ = alpha * ((3 * (Gamma : ℝ) + 14) * K.cFive) := by ring
      _ ≤ alpha * cEight := mul_le_mul_of_nonneg_left gammaEight alphaPositive.le
  have gammaRate : 4 * delta * (2 * (Gamma : ℝ) + 5) ≤ alpha * cEight := by
    have compare : 4 * delta * (2 * (Gamma : ℝ) + 5) ≤
        8 * delta * (3 * (Gamma : ℝ) + 14) := by
      have coefficient : (4 : ℝ) * (2 * (Gamma : ℝ) + 5) ≤
          8 * (3 * (Gamma : ℝ) + 14) := by
        nlinarith only [gammaNonnegative]
      calc
        _ = delta * (4 * (2 * (Gamma : ℝ) + 5)) := by ring
        _ ≤ delta * (8 * (3 * (Gamma : ℝ) + 14)) :=
          mul_le_mul_of_nonneg_left coefficient deltaNonnegative
        _ = 8 * delta * (3 * (Gamma : ℝ) + 14) := by ring
    exact compare.trans weightedFive
  have squareTen : cEight ^ 2 ≤ K.cTen := by
    rw [tenEq]
    exact (pow_le_pow_right₀ eightOne (by norm_num : 2 ≤ 100)).trans
      (le_self_pow₀ (one_le_pow₀ eightOne) (by norm_num : (100 : ℕ) ≠ 0))
  have squareTwelve : cEight ^ 2 ≤ K.cTwelve := by
    rw [twelveEq]
    calc
      cEight ^ 2 ≤ cEight ^ 100 := pow_le_pow_right₀ eightOne (by norm_num : 2 ≤ 100)
      _ ≤ (cEight ^ 100) ^ 100 :=
        le_self_pow₀ (one_le_pow₀ eightOne) (by norm_num : (100 : ℕ) ≠ 0)
      _ ≤ ((cEight ^ 100) ^ 100) ^ 100 :=
        le_self_pow₀ (one_le_pow₀ (one_le_pow₀ eightOne)) (by norm_num : (100 : ℕ) ≠ 0)
      _ ≤ (((cEight ^ 100) ^ 100) ^ 100) ^ 100 :=
        le_self_pow₀ (one_le_pow₀ (one_le_pow₀ (one_le_pow₀ eightOne)))
          (by norm_num : (100 : ℕ) ≠ 0)
  have gammaPayment : 4 * delta * cEight * (2 * (Gamma : ℝ) + 5) ≤ alpha * K.cTen := by
    calc
      _ = (4 * delta * (2 * (Gamma : ℝ) + 5)) * cEight := by ring
      _ ≤ (alpha * cEight) * cEight :=
        mul_le_mul_of_nonneg_right gammaRate eightNonnegative
      _ = alpha * cEight ^ 2 := by ring
      _ ≤ alpha * K.cTen := mul_le_mul_of_nonneg_left squareTen alphaPositive.le
  have eightDebt : 8 * delta ≤ alpha * cEight :=
    fiveDebt.trans (mul_le_mul_of_nonneg_left fiveEight alphaPositive.le)
  have rootPayment' : 72 * delta * cEight ≤ alpha * constants.cTwelve := by
    calc
      _ = (8 * delta) * (9 * cEight) := by ring
      _ ≤ (alpha * cEight) * (9 * cEight) :=
        mul_le_mul_of_nonneg_right eightDebt (by positivity)
      _ = alpha * (9 * cEight ^ 2) := by ring
      _ ≤ alpha * (9 * K.cTwelve) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left squareTwelve (by norm_num)) alphaPositive.le
      _ ≤ alpha * constants.cTwelve := mul_le_mul_of_nonneg_left rootPayment alphaPositive.le
  exact ⟨cTwo, cThree, cFour, K, cEight, constants, originalFields, fiveDebt, tenDebt,
    caseBase, rootPayment, residualPayment, halfGain, directGain, largeRootGain,
    casePayment, fullGain, gammaPayment, rootPayment'⟩

end Boltzmann.HardSphere.Proposition97Qualified
