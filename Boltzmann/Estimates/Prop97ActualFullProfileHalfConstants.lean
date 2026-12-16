module

public import Boltzmann.Estimates.Prop97ActualHalfStrongThinSelectionConstants
public import Boltzmann.Estimates.Prop97ActualHalfNoneCombinationConstants

/-!
# Full-profile half constants at the true Gamma/layer gain rate

Select five before the existing six/seven/eight kernel, strengthen the
same thin boundary once, and only then enlarge the combination gain
constant. This retains the actual SOME powers and original E threshold
and pays the explicit Four/sigma coefficients at theta/(160 L).
It does not assert a bound for the remainder executor's regional costs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- All choices precede epsilon. The actual layer count is positive here;
the old numerical entries remain valid also at L=0 in their exact wrappers. -/
theorem half_common_full_profile_layer_and_combination_constants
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
      18 * cEight ≤ alpha * constants.cThirteen := by
  intro theta alpha delta B
  let u := upsilon d
  let A := L * (Gamma + 2)
  let debt : ℝ := (d : ℝ) + 1
  have uPositive : 0 < u := upsilon_pos d
  have dimensionReal : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr dimension
  have dPositive : (0 : ℝ) < (d : ℝ) := by linarith
  have layerPositive : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr positiveLayers
  have thetaPositive : 0 < theta := by
    dsimp only [theta]
    positivity
  have alphaPositive : 0 < alpha := by
    dsimp only [alpha]
    positivity
  have deltaNonnegative : 0 ≤ delta := by
    dsimp only [delta]
    positivity
  have debtUpper : delta ≤ debt := by
    have small := upsilon_lt_one d
    dsimp only [delta, debt]
    linarith
  let large : ℝ := max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d))
  let originalBase : ℝ := max 2 (max (10 * (A : ℝ))
    (max (2560 * ((d : ℝ) - 1) / u) large))
  let cTwo : ℝ := max originalBase (8 * debt / alpha)
  let cThree : ℝ := cTwo ^ (100 : ℕ)
  let cFour : ℝ := cThree ^ (100 : ℕ)
  let five : ℝ := cFour ^ (100 : ℕ)
  have baseTwo : 2 ≤ originalBase := le_max_left _ _
  have baseThin : 10 * (A : ℝ) ≤ originalBase :=
    (le_max_left _ _).trans (le_max_right _ _)
  have baseRate : 2560 * ((d : ℝ) - 1) / u ≤ originalBase :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have baseLarge : large ≤ originalBase :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have originalBound : originalBase ≤ cTwo := le_max_left _ _
  have rateBound : 8 * debt / alpha ≤ cTwo := le_max_right _ _
  have twoTwo : 2 ≤ cTwo := baseTwo.trans originalBound
  have twoOne : 1 ≤ cTwo := by linarith
  have threeOne : 1 ≤ cThree := one_le_pow₀ twoOne
  have fourOne : 1 ≤ cFour := one_le_pow₀ threeOne
  have twoThree : cTwo ≤ cThree :=
    le_self_pow₀ twoOne (by norm_num : (100 : ℕ) ≠ 0)
  have threeFour : cThree ≤ cFour :=
    le_self_pow₀ threeOne (by norm_num : (100 : ℕ) ≠ 0)
  have fourFive : cFour ≤ five :=
    le_self_pow₀ fourOne (by norm_num : (100 : ℕ) ≠ 0)
  have twoFive : cTwo ≤ five := twoThree.trans (threeFour.trans fourFive)
  obtain ⟨oldK, oldEight, oldFiveEq, oldFacts⟩ :=
    half_layer_selection_constants_from_five d L Gamma dimension five
      (twoTwo.trans twoFive) ((baseThin.trans originalBound).trans twoFive)
      ((baseRate.trans originalBound).trans twoFive)
  obtain ⟨K, cEight, fields, keptFive⟩ :=
    half_common_layer_selection_constants_strong_thin_of_numeric_base
      d L Gamma dimension cTwo cThree cFour oldK oldEight
      ⟨rfl, rfl, oldFiveEq, baseLarge.trans originalBound, oldFacts⟩
  have fiveDebt : 8 * delta ≤ alpha * K.cFive := by
    have paid := (div_le_iff₀ alphaPositive).mp (rateBound.trans twoFive)
    have same : K.cFive = five := keptFive.trans oldFiveEq
    rw [same]
    have weighted : 8 * delta ≤ 8 * debt :=
      mul_le_mul_of_nonneg_left debtUpper (by norm_num)
    exact weighted.trans (by simpa only [mul_comm] using paid)
  have allFields := fields
  obtain ⟨_threeEq, _fourEq, _fiveEq, _large, _fiveTwo, _sixThirtyTwo,
    _sevenThree, _tenFour, eightTwo, _fiveThin, _sixGrowth, _sevenGrowth,
    _hierarchy, fiveEight, _scale, tenEq, _twelveEq, _weakThin,
    _fivePayment, _tenPayment, _top, _strongThin⟩ := fields
  have eightOne : 1 ≤ cEight := by linarith
  have eightNonnegative : 0 ≤ cEight := by linarith
  have squareTen : cEight ^ 2 ≤ K.cTen := by
    rw [tenEq]
    exact (pow_le_pow_right₀ eightOne (by norm_num : 2 ≤ 100)).trans
      (le_self_pow₀ (one_le_pow₀ eightOne) (by norm_num : (100 : ℕ) ≠ 0))
  have eightDebt : 8 * delta ≤ alpha * cEight :=
    fiveDebt.trans (mul_le_mul_of_nonneg_left fiveEight alphaPositive.le)
  have weightedDebt := mul_le_mul_of_nonneg_right eightDebt eightNonnegative
  have squarePayment := mul_le_mul_of_nonneg_left squareTen alphaPositive.le
  have deltaEightNonnegative : 0 ≤ delta * cEight :=
    mul_nonneg deltaNonnegative eightNonnegative
  have tenDebt : 4 * delta * cEight ≤ alpha * K.cTen := by
    nlinarith only [weightedDebt, squarePayment, deltaEightNonnegative]
  obtain ⟨oldConstants, caseBase, rootPayment, residualPayment, halfGain,
    directGain, largeRootGain, casePayment⟩ :=
    half_none_combination_constants_of_selection_constants d L K cEight
  let thirteen : ℝ := max oldConstants.cThirteen (18 * cEight / alpha)
  have oldThirteen : oldConstants.cThirteen ≤ thirteen := le_max_left _ _
  have thirteenPositive : 0 < thirteen := oldConstants.cThirteen_pos.trans_le oldThirteen
  let constants : CombinationConstants :=
    { oldConstants with cThirteen := thirteen, cThirteen_pos := thirteenPositive }
  have halfGain' : 5760 * cEight ≤ upsilon d * constants.cThirteen :=
    halfGain.trans (mul_le_mul_of_nonneg_left oldThirteen (upsilon_pos d).le)
  have fullGain : 18 * cEight ≤ alpha * constants.cThirteen := by
    have paid := (div_le_iff₀ alphaPositive).mp (le_max_right oldConstants.cThirteen
      (18 * cEight / alpha))
    simpa only [constants, thirteen, mul_comm] using paid
  exact ⟨cTwo, cThree, cFour, K, cEight, constants, allFields, fiveDebt, tenDebt,
    caseBase, rootPayment, residualPayment, halfGain', directGain.trans oldThirteen,
    largeRootGain.trans oldThirteen, casePayment, fullGain⟩

end Boltzmann.HardSphere.Proposition97Qualified
