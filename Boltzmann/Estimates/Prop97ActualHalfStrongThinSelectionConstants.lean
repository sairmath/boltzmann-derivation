module

public import Boltzmann.Estimates.Prop97ActualHalfSelectionConstants

/-!
# Strong thin-boundary successor of the common half constants

One existing common selection fixes the actual SOME power chain and the
five/six base. Enlarge seven, then the source scale and ten/twelve, to
supply the original half-source's stronger boundary condition and top bound.
This successor changes no epsilon, source, tally or completed execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Strengthen this genuine numerical base without reselecting its five/six.
The existing seven/eight/ten/twelve construction is the sole proof body. -/
theorem half_common_layer_selection_constants_strong_thin_of_numeric_base
    (d L Gamma : ℕ) (dimension : 2 ≤ d)
    (cTwo cThree cFour : ℝ) (oldK : LayerSelectionConstants) (oldEight : ℝ)
    (base :
      cThree = cTwo ^ (100 : ℕ) ∧
      cFour = cThree ^ (100 : ℕ) ∧
      oldK.cFive = cFour ^ (100 : ℕ) ∧
      max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo ∧
      2 ≤ oldK.cFive ∧
      32 ≤ oldK.cSix ∧
      3 ≤ oldK.cSeven ∧
      4 ≤ oldK.cTen ∧
      2 ≤ oldEight ∧
      10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ oldK.cFive ∧
      10 * oldK.cFive ^ (L * (Gamma + 2) + 1) + 1 ≤ oldK.cSix ∧
      2 * oldK.cSix ^ (Gamma + 1) * oldK.cFive ^ (L * (Gamma + 2) + 1) ≤ oldK.cSeven ∧
      (3 * (Gamma : ℝ) + 14) * oldK.cFive ≤ oldK.cSix ∧
      oldK.cFive ≤ oldEight ∧
      4 * oldK.cSeven ^ L * oldK.cSix ^ (Gamma + 1) * oldK.cFive ^ (L * (Gamma + 2)) ≤ oldEight ∧
      oldK.cTen = (oldEight ^ 100) ^ 100 ∧
      oldK.cTwelve = (((oldEight ^ 100) ^ 100) ^ 100) ^ 100 ∧
      oldK.cSeven⁻¹ + 4 * oldK.cTen⁻¹ * oldK.cSeven ^ L ≤ oldK.cSix⁻¹ ∧
      2560 * ((d : ℝ) - 1) ≤ upsilon d * oldK.cFive ∧
      1280 * ((d : ℝ) - 1) * oldEight ≤ upsilon d * oldK.cTen) :
    ∃ (K : LayerSelectionConstants) (cEight : ℝ),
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
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (Gamma + 2)) ∧ K.cFive = oldK.cFive := by
  obtain ⟨threeEq, fourEq, fiveEq, large, fiveTwo, sixThirtyTwo, sevenThree,
    _oldTenFour, oldEightTwo, fiveThin, sixGrowth, sevenGrowth, hierarchy,
    eightOrder, _oldScale, _oldTen, _oldTwelve, _oldThin,
    fivePayment, _oldTenPayment⟩ := base
  let seven : ℝ := max oldK.cSeven (2 * oldK.cSix ^ (Gamma + 2))
  have oldSeven : oldK.cSeven ≤ seven := le_max_left _ _
  have strongSeven : 2 * oldK.cSix ^ (Gamma + 2) ≤ seven := le_max_right _ _
  have sevenAtLeastThree : 3 ≤ seven := sevenThree.trans oldSeven
  have sevenOne : 1 ≤ seven := by linarith
  have sevenPositive : 0 < seven := zero_lt_one.trans_le sevenOne
  have sixPositive : 0 < oldK.cSix := zero_lt_one.trans_le oldK.one_le_cSix
  let scale : ℝ := 4 * seven ^ L * oldK.cSix ^ (Gamma + 1) *
    oldK.cFive ^ (L * (Gamma + 2))
  let eight : ℝ := max oldEight (max scale (8 * seven ^ L * oldK.cSix ^ (Gamma + 2)))
  have oldEightBound : oldEight ≤ eight := le_max_left _ _
  have eightScale : scale ≤ eight := (le_max_left _ _).trans (le_max_right _ _)
  have eightThin : 8 * seven ^ L * oldK.cSix ^ (Gamma + 2) ≤ eight :=
    (le_max_right _ _).trans (le_max_right _ _)
  have fiveEight : oldK.cFive ≤ eight := eightOrder.trans oldEightBound
  have eightTwo : 2 ≤ eight := oldEightTwo.trans oldEightBound
  have eightOne : 1 ≤ eight := by linarith
  have eightPositive : 0 < eight := zero_lt_one.trans_le eightOne
  let ten : ℝ := (eight ^ 100) ^ 100
  let twelve : ℝ := (((eight ^ 100) ^ 100) ^ 100) ^ 100
  have tenOne : 1 ≤ ten := one_le_pow₀ (one_le_pow₀ eightOne)
  have twelveOne : 1 ≤ twelve :=
    one_le_pow₀ (one_le_pow₀ (one_le_pow₀ (one_le_pow₀ eightOne)))
  have eightTen : eight ≤ ten :=
    (le_self_pow₀ eightOne (by norm_num : (100 : ℕ) ≠ 0)).trans
      (le_self_pow₀ (one_le_pow₀ eightOne) (by norm_num : (100 : ℕ) ≠ 0))
  have tenTwelve : ten ≤ twelve :=
    (le_self_pow₀ tenOne (by norm_num : (100 : ℕ) ≠ 0)).trans
      (le_self_pow₀ (one_le_pow₀ tenOne) (by norm_num : (100 : ℕ) ≠ 0))
  have squareTen : eight ^ 2 ≤ ten :=
    (pow_le_pow_right₀ eightOne (by norm_num : 2 ≤ 100)).trans
      (le_self_pow₀ (one_le_pow₀ eightOne) (by norm_num : (100 : ℕ) ≠ 0))
  have tenFour : 4 ≤ ten := by
    have squareFour : (4 : ℝ) ≤ eight ^ 2 := by
      nlinarith only [eightTwo, sq_nonneg (eight - 2)]
    exact squareFour.trans squareTen
  have tenThin : 8 * seven ^ L * oldK.cSix ^ (Gamma + 2) ≤ ten :=
    eightThin.trans eightTen
  have firstThin : seven⁻¹ ≤ oldK.cSix⁻¹ ^ (Gamma + 2) / 2 := by
    calc
      seven⁻¹ ≤ (2 * oldK.cSix ^ (Gamma + 2))⁻¹ :=
        inv_anti₀ (by positivity) strongSeven
      _ = oldK.cSix⁻¹ ^ (Gamma + 2) / 2 := by
        simp only [mul_inv_rev, ← inv_pow, div_eq_mul_inv]
  have secondThin : 4 * ten⁻¹ * seven ^ L ≤ oldK.cSix⁻¹ ^ (Gamma + 2) / 2 := by
    have reciprocal : ten⁻¹ ≤ (8 * seven ^ L * oldK.cSix ^ (Gamma + 2))⁻¹ :=
      inv_anti₀ (by positivity) tenThin
    calc
      4 * ten⁻¹ * seven ^ L = ten⁻¹ * (4 * seven ^ L) := by ring
      _ ≤ (8 * seven ^ L * oldK.cSix ^ (Gamma + 2))⁻¹ * (4 * seven ^ L) :=
        mul_le_mul_of_nonneg_right reciprocal (by positivity)
      _ = oldK.cSix⁻¹ ^ (Gamma + 2) / 2 := by
        rw [inv_pow]
        field_simp [sixPositive.ne', sevenPositive.ne']
        ring
  have strongThin : seven⁻¹ + 4 * ten⁻¹ * seven ^ L ≤ oldK.cSix⁻¹ ^ (Gamma + 2) := by
    linarith only [firstThin, secondThin]
  have inversePower : oldK.cSix⁻¹ ^ (Gamma + 2) ≤ oldK.cSix⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ sixPositive
      (le_self_pow₀ oldK.one_le_cSix (by omega : Gamma + 2 ≠ 0))
  have weakThin : seven⁻¹ + 4 * ten⁻¹ * seven ^ L ≤ oldK.cSix⁻¹ :=
    strongThin.trans inversePower
  have sevenPowerPositive : 0 < seven ^ L := pow_pos sevenPositive _
  have sevenTop : 8 * seven ^ L ≤ eight := by
    calc
      8 * seven ^ L ≤ 8 * seven ^ L * oldK.cSix ^ (Gamma + 2) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ oldK.one_le_cSix)
      _ ≤ eight := eightThin
  have top : 2 * seven ^ L < twelve := by
    have strict : 2 * seven ^ L < eight := by
      linarith only [sevenTop, sevenPowerPositive]
    exact strict.trans_le (eightTen.trans tenTwelve)
  have deltaNonnegative : 0 ≤ (d : ℝ) - 1 := by
    have dimensionReal : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr dimension
    linarith
  have eightPayment : 2560 * ((d : ℝ) - 1) ≤ upsilon d * eight :=
    fivePayment.trans (mul_le_mul_of_nonneg_left fiveEight (upsilon_pos d).le)
  have weightedPayment := mul_le_mul_of_nonneg_right eightPayment eightPositive.le
  have squarePayment := mul_le_mul_of_nonneg_left squareTen (upsilon_pos d).le
  have deltaEightNonnegative : 0 ≤ ((d : ℝ) - 1) * eight :=
    mul_nonneg deltaNonnegative eightPositive.le
  have tenPayment : 1280 * ((d : ℝ) - 1) * eight ≤ upsilon d * ten := by
    nlinarith only [weightedPayment, squarePayment, deltaEightNonnegative]
  let K : LayerSelectionConstants :=
    { cFive := oldK.cFive
      cSix := oldK.cSix
      cSeven := seven
      cTen := ten
      cTwelve := twelve
      one_le_cFive := oldK.one_le_cFive
      one_le_cSix := oldK.one_le_cSix
      one_le_cSeven := sevenOne
      one_le_cTen := tenOne
      one_le_cTwelve := twelveOne }
  exact ⟨K, eight, ⟨threeEq, fourEq, fiveEq, large,
    fiveTwo, sixThirtyTwo, sevenAtLeastThree, tenFour, eightTwo, fiveThin, sixGrowth,
    sevenGrowth.trans oldSeven, hierarchy, fiveEight, eightScale, rfl, rfl, weakThin,
    fivePayment, tenPayment, top, strongThin⟩, rfl⟩


theorem half_common_layer_selection_constants_with_some_powers_strong_thin
    (d L Gamma : ℕ) (dimension : 2 ≤ d) :
    ∃ (cTwo cThree cFour : ℝ) (K : LayerSelectionConstants) (cEight : ℝ),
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
      K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (Gamma + 2) := by
  obtain ⟨cTwo, cThree, cFour, oldK, oldEight, base⟩ :=
    half_common_layer_selection_constants_with_some_powers d L Gamma dimension
  obtain ⟨K, cEight, facts, _fiveEq⟩ :=
    half_common_layer_selection_constants_strong_thin_of_numeric_base
      d L Gamma dimension cTwo cThree cFour oldK oldEight base
  exact ⟨cTwo, cThree, cFour, K, cEight, facts⟩

end Boltzmann.HardSphere.Proposition97Qualified
