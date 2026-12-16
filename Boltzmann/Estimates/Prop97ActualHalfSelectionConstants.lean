module

public import Boltzmann.Molecule.Cutting.LayerSelection
public import Boltzmann.Molecule.Cutting.Good
public import Boltzmann.Molecule.Cutting.Prop1218StageBounds

/-!
# Common half numerical constants including the SOME power chain

One six/seven/eight/ten/twelve kernel consumes an already selected five.
The original NONE entry retains its exact type and original max-five choice.
The common entry chooses the actual SOME powers and large bound before any
epsilon, parameter record, source, selector, state, count or gain.
This is a numerical prerequisite, not an all-branch execution producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

theorem half_layer_selection_constants_from_five
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (five : ℝ)
    (fiveTwo : 2 ≤ five)
    (fiveThin : 10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ five)
    (fiveRate : 2560 * ((d : ℝ) - 1) / upsilon d ≤ five) :
    ∃ (K : LayerSelectionConstants) (cEight : ℝ), K.cFive = five ∧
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
      1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen := by
  let A := L * (Gamma + 2)
  let u := upsilon d
  let delta : ℝ := (d : ℝ) - 1
  have uPositive : 0 < u := upsilon_pos d
  have deltaNonnegative : 0 ≤ delta := by
    have dimensionReal : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr dimension
    dsimp only [delta]
    linarith
  have fiveOne : 1 ≤ five := by linarith
  have fivePositive : 0 < five := zero_lt_one.trans_le fiveOne
  let six : ℝ := max 32 (max (10 * five ^ (A + 1) + 1)
    ((3 * (Gamma : ℝ) + 14) * five))
  have sixThirtyTwo : 32 ≤ six := le_max_left _ _
  have sixOne : 1 ≤ six := by linarith
  have sixPositive : 0 < six := zero_lt_one.trans_le sixOne
  have sixGrowth : 10 * five ^ (A + 1) + 1 ≤ six :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hierarchy : (3 * (Gamma : ℝ) + 14) * five ≤ six :=
    (le_max_right _ _).trans (le_max_right _ _)
  let seven : ℝ := max 3 (2 * six ^ (Gamma + 1) * five ^ (A + 1))
  have sevenThree : 3 ≤ seven := le_max_left _ _
  have sevenOne : 1 ≤ seven := by linarith
  have sevenPositive : 0 < seven := zero_lt_one.trans_le sevenOne
  have sevenGrowth : 2 * six ^ (Gamma + 1) * five ^ (A + 1) ≤ seven :=
    le_max_right _ _
  let eight : ℝ := max five (4 * seven ^ L * six ^ (Gamma + 1) * five ^ A)
  have eightOrder : five ≤ eight := le_max_left _ _
  have eightScale : 4 * seven ^ L * six ^ (Gamma + 1) * five ^ A ≤ eight :=
    le_max_right _ _
  have eightTwo : 2 ≤ eight := fiveTwo.trans eightOrder
  have eightOne : 1 ≤ eight := fiveOne.trans eightOrder
  have eightPositive : 0 < eight := fivePositive.trans_le eightOrder
  let ten : ℝ := (eight ^ 100) ^ 100
  let twelve : ℝ := (((eight ^ 100) ^ 100) ^ 100) ^ 100
  have tenOne : 1 ≤ ten := one_le_pow₀ (one_le_pow₀ eightOne)
  have twelveOne : 1 ≤ twelve :=
    one_le_pow₀ (one_le_pow₀ (one_le_pow₀ (one_le_pow₀ eightOne)))
  have squareTen : eight ^ 2 ≤ ten :=
    (pow_le_pow_right₀ eightOne (by norm_num : 2 ≤ 100)).trans
      (le_self_pow₀ (one_le_pow₀ eightOne) (by norm_num : 100 ≠ 0))
  have tenFour : 4 ≤ ten := by
    have squareFour : (4 : ℝ) ≤ eight ^ 2 := by nlinarith only [eightTwo, sq_nonneg (eight - 2)]
    exact squareFour.trans squareTen
  have twiceEight : 2 * eight ≤ ten := by
    have twiceSquare : 2 * eight ≤ eight ^ 2 := by
      have product := mul_nonneg eightPositive.le (sub_nonneg.mpr eightTwo)
      nlinarith only [product]
    exact twiceSquare.trans squareTen
  have fivePowerOne : 1 ≤ five ^ (A + 1) := one_le_pow₀ fiveOne
  have fivePowerZeroOne : 1 ≤ five ^ A := one_le_pow₀ fiveOne
  have sixPower : six ≤ six ^ (Gamma + 1) := le_self_pow₀ sixOne (by omega)
  have twiceSix : 2 * six ≤ seven := by
    calc
      2 * six ≤ 2 * six ^ (Gamma + 1) :=
        mul_le_mul_of_nonneg_left sixPower (by norm_num)
      _ ≤ 2 * six ^ (Gamma + 1) * five ^ (A + 1) :=
        le_mul_of_one_le_right (by positivity) fivePowerOne
      _ ≤ seven := sevenGrowth
  have eightThin : 4 * seven ^ L * six ≤ eight := by
    calc
      4 * seven ^ L * six ≤ 4 * seven ^ L * six ^ (Gamma + 1) :=
        mul_le_mul_of_nonneg_left sixPower (by positivity)
      _ ≤ 4 * seven ^ L * six ^ (Gamma + 1) * five ^ A :=
        le_mul_of_one_le_right (by positivity) fivePowerZeroOne
      _ ≤ eight := eightScale
  have tenThin : 8 * seven ^ L * six ≤ ten := by
    nlinarith only [eightThin, twiceEight]
  have firstThin : seven⁻¹ ≤ six⁻¹ / 2 := by
    calc
      seven⁻¹ ≤ (2 * six)⁻¹ := inv_anti₀ (by positivity) twiceSix
      _ = six⁻¹ / 2 := by simp only [mul_inv_rev, div_eq_mul_inv]
  have secondThin : 4 * ten⁻¹ * seven ^ L ≤ six⁻¹ / 2 := by
    have reciprocal : ten⁻¹ ≤ (8 * seven ^ L * six)⁻¹ :=
      inv_anti₀ (by positivity) tenThin
    calc
      4 * ten⁻¹ * seven ^ L = ten⁻¹ * (4 * seven ^ L) := by ring
      _ ≤ (8 * seven ^ L * six)⁻¹ * (4 * seven ^ L) :=
        mul_le_mul_of_nonneg_right reciprocal (by positivity)
      _ = six⁻¹ / 2 := by
        field_simp [sixPositive.ne', sevenPositive.ne']
        ring
  have thin : seven⁻¹ + 4 * ten⁻¹ * seven ^ L ≤ six⁻¹ := by
    linarith only [firstThin, secondThin]
  have fivePayment : 2560 * delta ≤ u * five := by
    have paid := (div_le_iff₀ uPositive).mp fiveRate
    simpa only [mul_comm] using paid
  have eightPayment : 2560 * delta ≤ u * eight :=
    fivePayment.trans (mul_le_mul_of_nonneg_left eightOrder uPositive.le)
  have weightedPayment := mul_le_mul_of_nonneg_right eightPayment eightPositive.le
  have squarePayment := mul_le_mul_of_nonneg_left squareTen uPositive.le
  have deltaEightNonnegative : 0 ≤ delta * eight :=
    mul_nonneg deltaNonnegative eightPositive.le
  have tenPayment : 1280 * delta * eight ≤ u * ten := by
    nlinarith only [weightedPayment, squarePayment, deltaEightNonnegative]
  let K : LayerSelectionConstants :=
    { cFive := five
      cSix := six
      cSeven := seven
      cTen := ten
      cTwelve := twelve
      one_le_cFive := fiveOne
      one_le_cSix := sixOne
      one_le_cSeven := sevenOne
      one_le_cTen := tenOne
      one_le_cTwelve := twelveOne }
  exact ⟨K, eight, rfl, fiveTwo, sixThirtyTwo, sevenThree, tenFour, eightTwo,
    fiveThin, sixGrowth, sevenGrowth, hierarchy, eightOrder, eightScale,
    rfl, rfl, thin, fivePayment, tenPayment⟩


/-- The original NONE numerical entry retains its complete typed head and
its original maximum five, and projects the single common kernel once. -/
theorem half_none_layer_selection_constants
    (d L Gamma : ℕ) (dimension : 2 ≤ d) :
    ∃ (K : LayerSelectionConstants) (cEight : ℝ),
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
      1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen := by
  let A := L * (Gamma + 2)
  let u := upsilon d
  let delta : ℝ := (d : ℝ) - 1
  let five : ℝ := max 2 (max (10 * (A : ℝ)) (2560 * delta / u))
  have fiveTwo : 2 ≤ five := le_max_left _ _
  have fiveThin : 10 * (A : ℝ) ≤ five :=
    (le_max_left _ _).trans (le_max_right _ _)
  have fiveRate : 2560 * delta / u ≤ five :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K, cEight, _fiveEq, certificate⟩ :=
    half_layer_selection_constants_from_five d L Gamma dimension five fiveTwo fiveThin fiveRate
  exact ⟨K, cEight, certificate⟩

/-- Choose the SAME half hierarchy with the original SOME hundredth-power
chain and large C2 bound. All choices precede epsilon and source parameters. -/
theorem half_common_layer_selection_constants_with_some_powers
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
      1280 * ((d : ℝ) - 1) * cEight ≤ upsilon d * K.cTen := by
  let A := L * (Gamma + 2)
  let u := upsilon d
  let delta : ℝ := (d : ℝ) - 1
  let large : ℝ := max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d))
  let cTwo : ℝ := max 2 (max (10 * (A : ℝ)) (max (2560 * delta / u) large))
  let cThree : ℝ := cTwo ^ (100 : ℕ)
  let cFour : ℝ := cThree ^ (100 : ℕ)
  let five : ℝ := cFour ^ (100 : ℕ)
  have twoLarge : large ≤ cTwo :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have twoTwo : 2 ≤ cTwo := le_max_left _ _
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
  have twoThin : 10 * (A : ℝ) ≤ cTwo :=
    (le_max_left _ _).trans (le_max_right _ _)
  have twoRate : 2560 * delta / u ≤ cTwo :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨K, cEight, fiveEq, certificate⟩ :=
    half_layer_selection_constants_from_five d L Gamma dimension five
      (twoTwo.trans twoFive) (twoThin.trans twoFive) (twoRate.trans twoFive)
  exact ⟨cTwo, cThree, cFour, K, cEight, rfl, rfl, fiveEq, twoLarge, certificate⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
