module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Molecule.Cutting.LayerSelection
public import Boltzmann.Molecule.Cutting.Prop1218StageFourOriginalEquation

/-!
The actual SOME sparse owner producer has the coefficient
`beta = cFour⁻¹ - 20 * d * cFive⁻¹`.  These scalar consequences of its
already selected common powers pay that coefficient and the same
chosen-layer owner completion.  No physical point, new constants,
execution, classification or final gain is supplied as a public premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem some_power_order
    {cTwo cThree cFour cFive cEight : ℝ}
    (two : 2 ≤ cTwo) (threePower : cThree = cTwo ^ 100)
    (fourPower : cFour = cThree ^ 100) (fivePower : cFive = cFour ^ 100)
    (fiveEight : cFive ≤ cEight) :
    2 ≤ cFour ∧ cTwo ≤ cThree ∧ cThree ≤ cFour ∧ cFour ≤ cFive ∧ cFour ≤ cEight := by
  have twoOne : 1 ≤ cTwo := by linarith only [two]
  have threeOne : 1 ≤ cThree := by
    rw [threePower]
    exact one_le_pow₀ twoOne
  have fourOne : 1 ≤ cFour := by
    rw [fourPower]
    exact one_le_pow₀ threeOne
  have twoThree : cTwo ≤ cThree := by
    rw [threePower]
    exact le_self_pow₀ twoOne (by norm_num)
  have threeFour : cThree ≤ cFour := by
    rw [fourPower]
    exact le_self_pow₀ threeOne (by norm_num)
  have fourFive : cFour ≤ cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num)
  exact ⟨two.trans (twoThree.trans threeFour), twoThree, threeFour, fourFive,
    fourFive.trans fiveEight⟩

private theorem some_dimension_and_inverse
    (d : ℕ) {cTwo : ℝ}
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo) :
    (d : ℝ) ≤ cTwo ∧ (upsilon d)⁻¹ ≤ cTwo := by
  have two : 2 ≤ cTwo := (le_max_left _ _).trans large
  have positive : 0 < cTwo := by linarith only [two]
  have uPositive := upsilon_pos d
  have uSmall := upsilon_lt_one d
  have square : upsilon d ^ 2 ≤ 1 := by nlinarith only [uPositive, uSmall]
  have cubic := mul_le_mul_of_nonneg_left square uPositive.le
  have cube : upsilon d ^ 3 ≤ upsilon d := by nlinarith only [cubic]
  have denominator : 0 < upsilon d ^ 3 / 512 := by positivity
  have base := (div_le_iff₀ denominator).mp ((le_max_right _ _).trans large)
  have denominatorSmall : upsilon d ^ 3 / 512 ≤ 1 := by
    nlinarith only [cube, uSmall]
  have upper := mul_le_mul_of_nonneg_left denominatorSmall positive.le
  have dimensionNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have dimension : (d : ℝ) ≤ cTwo := by
    nlinarith only [base, upper, dimensionNonnegative]
  have cubeWeighted := mul_le_mul_of_nonneg_left cube positive.le
  have product : 1 ≤ cTwo * upsilon d := by
    nlinarith only [base, cubeWeighted, dimensionNonnegative]
  refine ⟨dimension, ?_⟩
  rw [inv_eq_one_div]
  exact (div_le_iff₀ uPositive).mpr product

private theorem some_nonweak_inverse_rate
    (d : ℕ) {cTwo : ℝ}
    (positive : 0 < cTwo)
    (large : 2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) ≤ cTwo) :
    cTwo⁻¹ ≤ upsilon d / 640 ∧ 46 * (d : ℝ) * cTwo⁻¹ ≤ upsilon d / 1280 := by
  have uPositive := upsilon_pos d
  have uSmall := upsilon_lt_one d
  have square : upsilon d ^ 2 ≤ 1 := by nlinarith only [uPositive, uSmall]
  have cube := mul_le_mul_of_nonneg_left square uPositive.le
  have denominator : 0 < upsilon d / 2 * (upsilon d ^ 2 / 10000000) := by positivity
  have fraction : (1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000)) ≤ cTwo / 2 := by
    have selected := mul_le_mul_of_nonneg_left
      (le_max_right (840 : ℝ) ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
      (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [selected, large]
  have base := (div_le_iff₀ denominator).mp fraction
  have weighted := mul_le_mul_of_nonneg_left cube positive.le
  have dimensionNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have product : 40000000 * (1 + 23 * (d : ℝ)) ≤ cTwo * upsilon d := by
    nlinarith only [base, weighted]
  constructor
  · have enough : (640 : ℝ) ≤ cTwo * upsilon d := by
      nlinarith only [product, dimensionNonnegative]
    have inverse : (1 : ℝ) / cTwo ≤ upsilon d / 640 := by
      apply (div_le_div_iff₀ positive (by norm_num : (0 : ℝ) < 640)).mpr
      nlinarith only [enough]
    simpa only [one_div] using inverse
  · have enough : 1280 * (46 * (d : ℝ)) ≤ cTwo * upsilon d := by
      nlinarith only [product, dimensionNonnegative]
    have inverse : (46 * (d : ℝ)) / cTwo ≤ upsilon d / 1280 := by
      apply (div_le_div_iff₀ positive (by norm_num : (0 : ℝ) < 1280)).mpr
      nlinarith only [enough]
    simpa only [div_eq_mul_inv, mul_assoc] using inverse

private theorem some_five_power_margin
    {cFour cFive : ℝ} (two : 2 ≤ cFour) (fivePower : cFive = cFour ^ 100) :
    512 * cFour ^ 2 ≤ cFive := by
  have one : 1 ≤ cFour := by linarith only [two]
  have ninth : (512 : ℝ) ≤ cFour ^ 9 := by
    calc
      (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
      _ ≤ cFour ^ 9 := pow_le_pow_left₀ (by norm_num) two _
  have weighted := mul_le_mul_of_nonneg_right ninth (sq_nonneg cFour)
  calc
    512 * cFour ^ 2 ≤ cFour ^ 9 * cFour ^ 2 := weighted
    _ = cFour ^ 11 := by rw [← pow_add]
    _ ≤ cFour ^ 100 := pow_le_pow_right₀ one (by norm_num)
    _ = cFive := fivePower.symm

private theorem some_beta_rates
    (d : ℕ) {cTwo cThree cFour cFive : ℝ}
    (two : 2 ≤ cTwo) (fourTwo : 2 ≤ cFour)
    (twoThree : cTwo ≤ cThree) (threeFour : cThree ≤ cFour)
    (fourFive : cFour ≤ cFive) (fivePower : cFive = cFour ^ 100)
    (dimension : (d : ℝ) ≤ cTwo) (inverseRate : cTwo⁻¹ ≤ upsilon d / 640) :
    let beta := cFour⁻¹ - (d : ℝ) * (20 * cFive⁻¹)
    cFour⁻¹ / 2 ≤ beta ∧ 0 < beta ∧ beta ≤ upsilon d / 640 ∧
      ((d : ℝ) - 1) * (20 * cFive⁻¹) ≤ beta / 8 := by
  intro beta
  have twoPositive : 0 < cTwo := by linarith only [two]
  have fourPositive : 0 < cFour := by linarith only [fourTwo]
  have fivePositive : 0 < cFive := fourPositive.trans_le fourFive
  have dimensionFour := dimension.trans (twoThree.trans threeFour)
  have growth := some_five_power_margin fourTwo fivePower
  have weighted := mul_le_mul_of_nonneg_right dimensionFour fourPositive.le
  have first : (20 * (d : ℝ)) / cFive ≤ 1 / (2 * cFour) := by
    apply (div_le_div_iff₀ fivePositive (by positivity : 0 < 2 * cFour)).mpr
    nlinarith only [growth, weighted, sq_nonneg cFour]
  have first' : (d : ℝ) * (20 * cFive⁻¹) ≤ cFour⁻¹ / 2 := by
    calc
      (d : ℝ) * (20 * cFive⁻¹) = (20 * (d : ℝ)) / cFive := by ring
      _ ≤ 1 / (2 * cFour) := first
      _ = cFour⁻¹ / 2 := by simp only [mul_inv_rev, div_eq_mul_inv, one_mul]
  have lower : cFour⁻¹ / 2 ≤ beta := by
    dsimp only [beta]
    linarith only [first']
  have betaPositive : 0 < beta := (div_pos (inv_pos.mpr fourPositive) (by norm_num)).trans_le lower
  have upper : beta ≤ upsilon d / 640 := by
    have feeNonnegative : 0 ≤ (d : ℝ) * (20 * cFive⁻¹) := by positivity
    have inverseFour : cFour⁻¹ ≤ cTwo⁻¹ :=
      inv_anti₀ twoPositive (twoThree.trans threeFour)
    dsimp only [beta]
    linarith only [feeNonnegative, inverseFour, inverseRate]
  have second : (20 * ((d : ℝ) - 1)) / cFive ≤ 1 / (16 * cFour) := by
    apply (div_le_div_iff₀ fivePositive (by positivity : 0 < 16 * cFour)).mpr
    nlinarith only [growth, weighted, fourPositive, sq_nonneg cFour]
  have second' : ((d : ℝ) - 1) * (20 * cFive⁻¹) ≤ (cFour⁻¹ / 2) / 8 := by
    calc
      ((d : ℝ) - 1) * (20 * cFive⁻¹) = (20 * ((d : ℝ) - 1)) / cFive := by ring
      _ ≤ 1 / (16 * cFour) := second
      _ = (cFour⁻¹ / 2) / 8 := by
        rw [one_div, mul_inv_rev]
        ring
  exact ⟨lower, betaPositive, upper, second'.trans (div_le_div_of_nonneg_right lower (by norm_num))⟩

private theorem some_filled_four_rate
    (d : ℕ) {cTwo cThree cFive : ℝ}
    (twoPositive : 0 < cTwo) (twoThree : cTwo ≤ cThree) (twoFive : cTwo ≤ cFive)
    (inverseRate : 46 * (d : ℝ) * cTwo⁻¹ ≤ upsilon d / 1280) :
    (d : ℝ) * (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * cFive⁻¹ +
      upsilon d ^ 2 / 1000000) ≤ upsilon d / 640 := by
  have dimensionNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have threeInverse : cThree⁻¹ ≤ cTwo⁻¹ := inv_anti₀ twoPositive twoThree
  have fiveInverse : cFive⁻¹ ≤ cTwo⁻¹ := inv_anti₀ twoPositive twoFive
  have inverseSum : 3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * cFive⁻¹ ≤ 46 * cTwo⁻¹ := by
    linarith only [threeInverse, fiveInverse]
  have weighted := mul_le_mul_of_nonneg_left inverseSum dimensionNonnegative
  have du := p1218_dimension_mul_upsilon_le_one d
  have padding := mul_le_mul_of_nonneg_right du (upsilon_pos d).le
  have paddingRate : (d : ℝ) * (upsilon d ^ 2 / 1000000) ≤ upsilon d / 1280 := by
    nlinarith only [padding, (upsilon_pos d).le]
  nlinarith only [weighted, inverseRate, paddingRate]

private theorem some_layer_bounds
    (L Gamma : ℕ) (K : LayerSelectionConstants) {cEight : ℝ}
    (sixTwo : 2 ≤ K.cSix) (sevenTwo : 2 ≤ K.cSeven)
    (fiveEight : K.cFive ≤ cEight)
    (fiveThin : 10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive)
    (hierarchy : (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) *
      K.cFive ^ (L * (Gamma + 2)) ≤ cEight) :
    (L : ℝ) ≤ cEight ∧ (Gamma : ℝ) + 1 ≤ cEight := by
  have gammaNonnegative : (0 : ℝ) ≤ Gamma := Nat.cast_nonneg _
  have layerNonnegative : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have sixOne : 1 ≤ K.cSix := by linarith only [sixTwo]
  have sevenOne : 1 ≤ K.cSeven := by linarith only [sevenTwo]
  have sevenPower : 1 ≤ K.cSeven ^ L := one_le_pow₀ sevenOne
  have fivePower : 1 ≤ K.cFive ^ (L * (Gamma + 2)) := one_le_pow₀ K.one_le_cFive
  have sixPower : K.cSix ≤ K.cSix ^ (Gamma + 1) :=
    le_self_pow₀ sixOne (by omega)
  have multiplier : 1 ≤ 4 * K.cSeven ^ L * K.cFive ^ (L * (Gamma + 2)) := by
    have both := mul_le_mul sevenPower fivePower (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : 0 ≤ K.cSeven ^ L)
    nlinarith only [both]
  have sixEight : K.cSix ≤ cEight := by
    calc
      K.cSix ≤ K.cSix ^ (Gamma + 1) := sixPower
      _ ≤ (4 * K.cSeven ^ L * K.cFive ^ (L * (Gamma + 2))) * K.cSix ^ (Gamma + 1) :=
        le_mul_of_one_le_left (by positivity) multiplier
      _ = 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) * K.cFive ^ (L * (Gamma + 2)) := by ring
      _ ≤ cEight := scale
  have gammaBase : (Gamma : ℝ) + 1 ≤ (3 * (Gamma : ℝ) + 14) * K.cFive := by
    have enlarged := mul_le_mul_of_nonneg_left K.one_le_cFive
      (by positivity : 0 ≤ 3 * (Gamma : ℝ) + 14)
    nlinarith only [enlarged, gammaNonnegative]
  have layerBase : (L : ℝ) ≤ 10 * ((L * (Gamma + 2) : ℕ) : ℝ) := by
    have enlarged := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ (Gamma : ℝ) + 2 by linarith only [gammaNonnegative]) layerNonnegative
    push_cast
    nlinarith only [enlarged, layerNonnegative]
  exact ⟨layerBase.trans (fiveThin.trans fiveEight), gammaBase.trans (hierarchy.trans sixEight)⟩

private theorem some_owner_reserve
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (positiveLayers : 0 < L)
    {beta cEight : ℝ} (eightTwo : 2 ≤ cEight)
    (dimensionEight : (d : ℝ) ≤ cEight) (inverseEight : (upsilon d)⁻¹ ≤ cEight)
    (layerEight : (L : ℝ) ≤ cEight) (gammaEight : (Gamma : ℝ) + 1 ≤ cEight)
    (betaPositive : 0 < beta) (betaEight : cEight⁻¹ / 2 ≤ beta) :
    let theta := upsilon d ^ 2 /
      (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ))
    let alpha := theta * beta / (4 * upsilon d)
    0 < alpha ∧ alpha ≤ beta / 64 ∧ 1 ≤ alpha * cEight ^ 12 := by
  intro theta alpha
  have uPositive := upsilon_pos d
  have uSmall := upsilon_lt_one d
  have eightOne : 1 ≤ cEight := by linarith only [eightTwo]
  have eightPositive : 0 < cEight := by linarith only [eightTwo]
  have dimensionReal : (2 : ℝ) ≤ d := Nat.cast_le.mpr dimension
  have layerReal : (1 : ℝ) ≤ L := by exact_mod_cast positiveLayers
  have layerPositive : (0 : ℝ) < L := Nat.cast_pos.mpr positiveLayers
  have gammaNonnegative : (0 : ℝ) ≤ Gamma := Nat.cast_nonneg _
  let denominator := 8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ)
  have denominatorPositive : 0 < denominator := by
    dsimp only [denominator]
    positivity
  have thetaPositive : 0 < theta := div_pos (pow_pos uPositive _) denominatorPositive
  have alphaPositive : 0 < alpha := div_pos (mul_pos thetaPositive betaPositive) (by positivity)
  have uGamma : upsilon d * ((Gamma : ℝ) + 1) ≤ cEight := by
    have smaller := mul_le_mul_of_nonneg_right uSmall.le
      (by positivity : 0 ≤ (Gamma : ℝ) + 1)
    have reduced : upsilon d * ((Gamma : ℝ) + 1) ≤ (Gamma : ℝ) + 1 := by
      simpa only [one_mul] using smaller
    exact reduced.trans gammaEight
  have denominatorUpper : denominator ≤ 16 * cEight ^ 2 := by
    have first : 8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) ≤ 16 * cEight := by
      nlinarith only [uGamma, dimensionEight]
    have product := mul_le_mul first layerEight (Nat.cast_nonneg L)
      (by positivity : 0 ≤ 16 * cEight)
    dsimp only [denominator]
    nlinarith only [product]
  have uEight : 1 ≤ upsilon d * cEight := by
    have multiplied := mul_le_mul_of_nonneg_left inverseEight uPositive.le
    simpa only [mul_inv_cancel₀ uPositive.ne'] using multiplied
  have uEightNonnegative : 0 ≤ upsilon d * cEight := by positivity
  have square : 1 ≤ upsilon d ^ 2 * cEight ^ 2 := by
    have multiplied := mul_le_mul uEight uEight (by norm_num : (0 : ℝ) ≤ 1) uEightNonnegative
    nlinarith only [multiplied]
  have thetaWeighted : 1 ≤ theta * (16 * cEight ^ 4) := by
    have multiplied := mul_le_mul_of_nonneg_right square (by positivity : 0 ≤ 16 * cEight ^ 2)
    have numerator : denominator ≤ upsilon d ^ 2 * (16 * cEight ^ 4) := by
      nlinarith only [denominatorUpper, multiplied]
    have quotient : (1 : ℝ) ≤
        (upsilon d ^ 2 * (16 * cEight ^ 4)) / denominator :=
      (le_div_iff₀ denominatorPositive).mpr (by simpa only [one_mul] using numerator)
    calc
      (1 : ℝ) ≤ (upsilon d ^ 2 * (16 * cEight ^ 4)) / denominator := quotient
      _ = theta * (16 * cEight ^ 4) := by
        dsimp only [theta]
        ring
  have betaWeighted : 1 ≤ beta * (2 * cEight) := by
    have multiplied := mul_le_mul_of_nonneg_right betaEight (by positivity : 0 ≤ 2 * cEight)
    have inverseCancel : (cEight⁻¹ / 2) * (2 * cEight) = 1 := by
      field_simp [eightPositive.ne']
    rw [inverseCancel] at multiplied
    exact multiplied
  have alphaLower : theta * beta / 4 ≤ alpha := by
    have denominatorSmall : 4 * upsilon d ≤ 4 := by linarith only [uSmall]
    exact div_le_div_of_nonneg_left (mul_pos thetaPositive betaPositive).le
      (by positivity : 0 < 4 * upsilon d) denominatorSmall
  have reserveWeighted : 1 ≤ alpha * (128 * cEight ^ 5) := by
    have multiplied := mul_le_mul thetaWeighted betaWeighted
      (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ theta * (16 * cEight ^ 4))
    have enlarged := mul_le_mul_of_nonneg_right alphaLower (by positivity : 0 ≤ 128 * cEight ^ 5)
    nlinarith only [multiplied, enlarged]
  have seventh : (128 : ℝ) ≤ cEight ^ 7 := by
    calc
      (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
      _ ≤ cEight ^ 7 := pow_le_pow_left₀ (by norm_num) eightTwo _
  have scaleGrowth : 128 * cEight ^ 5 ≤ cEight ^ 12 := by
    have multiplied := mul_le_mul_of_nonneg_left seventh (by positivity : 0 ≤ cEight ^ 5)
    calc
      128 * cEight ^ 5 = cEight ^ 5 * 128 := by ring
      _ ≤ cEight ^ 5 * cEight ^ 7 := multiplied
      _ = cEight ^ 12 := by rw [← pow_add]
  have lower := reserveWeighted.trans (mul_le_mul_of_nonneg_left scaleGrowth alphaPositive.le)
  have denominatorLower : 16 * upsilon d ≤ denominator := by
    have inner : (2 : ℝ) ≤ upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ) := by
      have nonnegative : 0 ≤ upsilon d * ((Gamma : ℝ) + 1) := by positivity
      linarith only [dimensionReal, nonnegative]
    have first := mul_le_mul_of_nonneg_left inner (by norm_num : (0 : ℝ) ≤ 8)
    have multiplied := mul_le_mul first layerReal (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : 0 ≤ 8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)))
    dsimp only [denominator]
    nlinarith only [multiplied, uSmall]
  have thetaRate : theta / upsilon d ≤ 1 / 16 := by
    have actual : upsilon d / denominator ≤ (1 : ℝ) / 16 := by
      apply (div_le_div_iff₀ denominatorPositive (by norm_num : (0 : ℝ) < 16)).mpr
      nlinarith only [denominatorLower]
    have equal : theta / upsilon d = upsilon d / denominator := by
      dsimp only [theta, denominator]
      field_simp [uPositive.ne', denominatorPositive.ne']
    rw [equal]
    exact actual
  have upper : alpha ≤ beta / 64 := by
    have multiplied := mul_le_mul_of_nonneg_right thetaRate
      (div_pos betaPositive (by norm_num : (0 : ℝ) < 4)).le
    calc
      alpha = (theta / upsilon d) * (beta / 4) := by
        dsimp only [alpha]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ (1 / 16) * (beta / 4) := multiplied
      _ = beta / 64 := by ring
  exact ⟨alphaPositive, upper, lower⟩

private theorem some_common_reserve_payments
    (d Gamma : ℕ) (K : LayerSelectionConstants) (constants : CombinationConstants)
    {alpha cEight : ℝ} (alphaPositive : 0 < alpha) (eightTwo : 2 ≤ cEight)
    (dimensionEight : (d : ℝ) ≤ cEight) (gammaEight : (Gamma : ℝ) + 1 ≤ cEight)
    (reserve : 1 ≤ alpha * cEight ^ 12)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen) :
    4 * ((d : ℝ) - 1) * cEight * (2 * (Gamma : ℝ) + 5) ≤ alpha * K.cTen ∧
      36 * ((d : ℝ) - 1) * cEight ≤ alpha * constants.cTwelve ∧
      18 * cEight ≤ alpha * constants.cThirteen := by
  have eightOne : 1 ≤ cEight := by linarith only [eightTwo]
  have eightPositive : 0 < cEight := by linarith only [eightTwo]
  have tenGrowth : cEight ^ 24 ≤ K.cTen := by
    rw [tenPower, ← pow_mul]
    exact pow_le_pow_right₀ eightOne (by norm_num)
  have tenReserve : cEight ^ 12 ≤ alpha * K.cTen := by
    have multiplied := mul_le_mul_of_nonneg_right reserve (by positivity : 0 ≤ cEight ^ 12)
    calc
      cEight ^ 12 = 1 * cEight ^ 12 := by ring
      _ ≤ (alpha * cEight ^ 12) * cEight ^ 12 := multiplied
      _ = alpha * cEight ^ 24 := by rw [mul_assoc, ← pow_add]
      _ ≤ alpha * K.cTen := mul_le_mul_of_nonneg_left tenGrowth alphaPositive.le
  have tenTwelve : K.cTen ≤ K.cTwelve := by
    rw [tenPower, twelvePower]
    simp only [← pow_mul]
    exact pow_le_pow_right₀ eightOne (by norm_num)
  have twelvePositive : 0 < K.cTwelve := zero_lt_one.trans_le K.one_le_cTwelve
  have twelveConstants : K.cTen ≤ constants.cTwelve := by
    have enlarged : K.cTwelve ≤ 9 * K.cTwelve := by nlinarith only [twelvePositive]
    exact tenTwelve.trans (enlarged.trans rootConstants)
  have constantsThirteen : constants.cTwelve ≤ constants.cThirteen := by
    have powerOne : (1 : ℝ) ≤ (3 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
    have coefficient : (1 : ℝ) ≤ 34 * (3 : ℝ) ^ (d + 1) := by linarith only [powerOne]
    have enlarged := mul_le_mul_of_nonneg_right coefficient constants.cTwelve_pos.le
    have first : constants.cTwelve ≤ 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve := by
      simpa only [one_mul] using enlarged
    exact first.trans thirteen
  have rootReserve := tenReserve.trans (mul_le_mul_of_nonneg_left twelveConstants alphaPositive.le)
  have gainReserve := rootReserve.trans (mul_le_mul_of_nonneg_left constantsThirteen alphaPositive.le)
  have gammaBound : 2 * (Gamma : ℝ) + 5 ≤ 4 * cEight := by
    nlinarith only [gammaEight, eightTwo]
  have dimensionBound : (d : ℝ) - 1 ≤ cEight := by linarith only [dimensionEight]
  have gammaDebt : 4 * ((d : ℝ) - 1) * cEight * (2 * (Gamma : ℝ) + 5) ≤ cEight ^ 12 := by
    have first := mul_le_mul_of_nonneg_right dimensionBound eightPositive.le
    have second := mul_le_mul first gammaBound
      (by positivity : 0 ≤ 2 * (Gamma : ℝ) + 5) (by positivity : 0 ≤ cEight * cEight)
    have fourth : (16 : ℝ) ≤ cEight ^ 4 := by
      calc
        (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ cEight ^ 4 := pow_le_pow_left₀ (by norm_num) eightTwo _
    have multiplied := mul_le_mul_of_nonneg_right fourth (by positivity : 0 ≤ cEight ^ 3)
    have seventh : 16 * cEight ^ 3 ≤ cEight ^ 7 := by nlinarith only [multiplied]
    have polynomial : 4 * ((d : ℝ) - 1) * cEight * (2 * (Gamma : ℝ) + 5) ≤ 16 * cEight ^ 3 := by
      nlinarith only [second]
    exact polynomial.trans (seventh.trans (pow_le_pow_right₀ eightOne (by norm_num)))
  have rootDebt : 36 * ((d : ℝ) - 1) * cEight ≤ cEight ^ 12 := by
    have first := mul_le_mul_of_nonneg_right dimensionBound eightPositive.le
    have sixth : (36 : ℝ) ≤ cEight ^ 6 := by
      exact (by norm_num : (36 : ℝ) ≤ (2 : ℝ) ^ 6).trans
        (pow_le_pow_left₀ (by norm_num) eightTwo _)
    have multiplied := mul_le_mul_of_nonneg_right sixth (sq_nonneg cEight)
    have eighth : 36 * cEight ^ 2 ≤ cEight ^ 8 := by nlinarith only [multiplied]
    have polynomial : 36 * ((d : ℝ) - 1) * cEight ≤ 36 * cEight ^ 2 := by nlinarith only [first]
    exact polynomial.trans (eighth.trans (pow_le_pow_right₀ eightOne (by norm_num)))
  have gainDebt : 18 * cEight ≤ cEight ^ 12 := by
    have fifth : (18 : ℝ) ≤ cEight ^ 5 := by
      exact (by norm_num : (18 : ℝ) ≤ (2 : ℝ) ^ 5).trans
        (pow_le_pow_left₀ (by norm_num) eightTwo _)
    have multiplied := mul_le_mul_of_nonneg_right fifth eightPositive.le
    have sixth : 18 * cEight ≤ cEight ^ 6 := by nlinarith only [multiplied]
    exact sixth.trans (pow_le_pow_right₀ eightOne (by norm_num))
  exact ⟨gammaDebt.trans tenReserve, rootDebt.trans rootReserve, gainDebt.trans gainReserve⟩

private theorem some_source_scalar_payments
    {alpha cEight delta Gamma s rho bare H sigma rec ten twelve thirteen : ℝ}
    (sNonnegative : 0 ≤ s) (sigmaNonnegative : 0 ≤ sigma) (recNonnegative : 0 ≤ rec)
    (gammaNonnegative : 0 ≤ Gamma) (deltaNonnegative : 0 ≤ delta)
    (tenPositive : 0 < ten) (twelvePositive : 0 < twelve) (thirteenPositive : 0 < thirteen)
    (rhoNine : rho ≤ 9 * bare) (bareUpper : bare ≤ cEight * s)
    (rootSmall : H ≤ twelve⁻¹ * rho)
    (sigmaSmall : sigma ≤ ten⁻¹ * bare) (recSmall : rec ≤ ten⁻¹ * bare)
    (tailRate : 4 * delta * cEight * (2 * Gamma + 5) ≤ alpha * ten)
    (rootRate : 36 * delta * cEight ≤ alpha * twelve)
    (gainRate : 18 * cEight ≤ alpha * thirteen) :
    delta * (2 * H + 3 * sigma + 2 * (Gamma + 1) * rec) ≤ 3 * alpha * s / 4 ∧
      delta * (H + sigma) ≤ alpha * s / 2 ∧ rho / thirteen ≤ alpha * s / 2 := by
  have rhoUpper : rho ≤ 9 * cEight * s := by nlinarith only [rhoNine, bareUpper]
  have rootFraction : H ≤ rho / twelve := by
    simpa only [div_eq_mul_inv, mul_comm] using rootSmall
  have sigmaFraction : sigma ≤ bare / ten := by
    simpa only [div_eq_mul_inv, mul_comm] using sigmaSmall
  have recFraction : rec ≤ bare / ten := by
    simpa only [div_eq_mul_inv, mul_comm] using recSmall
  have rootProduct := (le_div_iff₀ twelvePositive).mp rootFraction
  have sigmaProduct := (le_div_iff₀ tenPositive).mp sigmaFraction
  have recProduct := (le_div_iff₀ tenPositive).mp recFraction
  have rootWeighted := mul_le_mul_of_nonneg_left rootProduct deltaNonnegative
  have rhoWeighted := mul_le_mul_of_nonneg_left rhoUpper deltaNonnegative
  have rootSelected := mul_le_mul_of_nonneg_right rootRate sNonnegative
  have rootPaid : delta * H ≤ alpha * s / 4 := by
    apply (mul_le_mul_iff_of_pos_right twelvePositive).mp
    nlinarith only [rootWeighted, rhoWeighted, rootSelected]
  have recWeighted := mul_le_mul_of_nonneg_left recProduct
    (by positivity : 0 ≤ 2 * (Gamma + 1))
  have tailProduct : (3 * sigma + 2 * (Gamma + 1) * rec) * ten ≤
      (2 * Gamma + 5) * bare := by
    nlinarith only [sigmaProduct, recWeighted]
  have tailUpper := mul_le_mul_of_nonneg_left bareUpper
    (by positivity : 0 ≤ 2 * Gamma + 5)
  have tailWeighted := mul_le_mul_of_nonneg_left tailProduct deltaNonnegative
  have tailUpperWeighted := mul_le_mul_of_nonneg_left tailUpper deltaNonnegative
  have tailSelected := mul_le_mul_of_nonneg_right tailRate sNonnegative
  have tailPaid : delta * (3 * sigma + 2 * (Gamma + 1) * rec) ≤ alpha * s / 4 := by
    apply (mul_le_mul_iff_of_pos_right tenPositive).mp
    nlinarith only [tailWeighted, tailUpperWeighted, tailSelected]
  have costPaid : delta * (2 * H + 3 * sigma + 2 * (Gamma + 1) * rec) ≤ 3 * alpha * s / 4 := by
    nlinarith only [rootPaid, tailPaid]
  have omittedNonnegative : 0 ≤ delta * (2 * sigma + 2 * (Gamma + 1) * rec) := by positivity
  have originalPaid : delta * (H + sigma) ≤ alpha * s / 2 := by
    nlinarith only [rootPaid, tailPaid, omittedNonnegative]
  have rewardPaid : rho / thirteen ≤ alpha * s / 2 := by
    apply (div_le_iff₀ thirteenPositive).mpr
    have selected := mul_le_mul_of_nonneg_right gainRate sNonnegative
    nlinarith only [rhoUpper, selected]
  exact ⟨costPaid, originalPaid, rewardPaid⟩

private theorem some_filled_gain
    {u beta dimension coefficient s G four : ℝ}
    (dimensionNonnegative : 0 ≤ dimension) (uNonnegative : 0 ≤ u) (sNonnegative : 0 ≤ s)
    (betaRate : beta ≤ u / 640) (fourRate : dimension * coefficient ≤ u / 640)
    (filled : s / 160 ≤ G) (fourBound : four ≤ coefficient * s) :
    beta * s ≤ u / 2 * G - dimension * four := by
  have goodWeighted := mul_le_mul_of_nonneg_left filled (by positivity : 0 ≤ u / 2)
  have fourWeighted := mul_le_mul_of_nonneg_left fourBound dimensionNonnegative
  have fourSelected := mul_le_mul_of_nonneg_right fourRate sNonnegative
  have betaSelected := mul_le_mul_of_nonneg_right betaRate sNonnegative
  nlinarith only [goodWeighted, fourWeighted, fourSelected, betaSelected]

private theorem some_old_score_of_gain
    {u beta alpha delta dimension s G four fixed H sigma fee : ℝ}
    (betaNonnegative : 0 ≤ beta) (sNonnegative : 0 ≤ s)
    (fourNonnegative : 0 ≤ four) (rootNonnegative : 0 ≤ H)
    (dimensionRead : delta = dimension - 1) (alphaRate : alpha ≤ beta / 64)
    (gain : beta * s ≤ u / 2 * G - dimension * four)
    (fixedPaid : delta * fixed ≤ beta * s / 8)
    (otherPaid : delta * (H + sigma) ≤ alpha * s / 2)
    (rewardPaid : fee ≤ alpha * s / 2) :
    fee ≤ u / 2 * G - delta * (four + fixed + H + sigma) + H := by
  have selected := mul_le_mul_of_nonneg_right alphaRate sNonnegative
  have scaleNonnegative := mul_nonneg betaNonnegative sNonnegative
  rw [dimensionRead] at fixedPaid otherPaid ⊢
  nlinarith only [gain, fixedPaid, otherPaid, rewardPaid, selected, scaleNonnegative,
    fourNonnegative, rootNonnegative]

private theorem some_owner_score_alternative
    {u beta theta alpha delta dimension s G J four fixed H sigma rec Gamma fee : ℝ}
    (uPositive : 0 < u) (betaPositive : 0 < beta)
    (thetaPositive : 0 < theta) (alphaPositive : 0 < alpha)
    (sNonnegative : 0 ≤ s) (fourNonnegative : 0 ≤ four) (rootNonnegative : 0 ≤ H)
    (dimensionRead : delta = dimension - 1)
    (alphaRead : alpha = theta * beta / (4 * u)) (alphaRate : alpha ≤ beta / 64)
    (gain : beta * s ≤ u / 2 * (G + J) - dimension * four)
    (fixedPaid : delta * fixed ≤ beta * s / 8)
    (otherPaid : delta * (H + sigma) ≤ alpha * s / 2)
    (replacementPaid : delta * (2 * H + 3 * sigma + 2 * (Gamma + 1) * rec) ≤ 3 * alpha * s / 4)
    (rewardPaid : fee ≤ alpha * s / 2) :
    fee ≤ u / 2 * G - delta * (four + fixed + H + sigma) + H ∨
      fee ≤ theta * J - delta * (2 * H + 3 * sigma + 2 * (Gamma + 1) * rec) := by
  by_cases small : J ≤ beta * s / u
  · left
    have smallProduct : J * u ≤ beta * s := (le_div_iff₀ uPositive).mp small
    have selected := mul_le_mul_of_nonneg_right alphaRate sNonnegative
    have scaleNonnegative := mul_nonneg betaPositive.le sNonnegative
    rw [dimensionRead] at fixedPaid otherPaid ⊢
    nlinarith only [gain, smallProduct, fixedPaid, otherPaid, rewardPaid, selected,
      scaleNonnegative, fourNonnegative, rootNonnegative]
  · right
    have large : beta * s / u < J := lt_of_not_ge small
    have selected := mul_lt_mul_of_pos_left large thetaPositive
    have coefficient : theta * (beta * s / u) = 4 * alpha * s := by
      rw [alphaRead]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [coefficient] at selected
    have scaleNonnegative : 0 ≤ alpha * s := mul_nonneg alphaPositive.le sNonnegative
    nlinarith only [selected, replacementPaid, rewardPaid, scaleNonnegative]

/-- The original selected powers pay the actual SOME coefficient and the
entire-owner replacement. This numerical certificate precedes epsilon and
uses no successful program, classifier, bad-count or gain conclusion. -/
theorem q97_actual_some_common_power_payments
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (positiveLayers : 0 < L)
    (K : LayerSelectionConstants) (constants : CombinationConstants)
    (cTwo cThree cFour cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (nonweakLarge : 2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) ≤ cTwo)
    (sixTwo : 2 ≤ K.cSix) (sevenTwo : 2 ≤ K.cSeven)
    (fiveEight : K.cFive ≤ cEight)
    (fiveThin : 10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive)
    (hierarchy : (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) *
      K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen) :
    let beta := cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)
    let theta := upsilon d ^ 2 /
      (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ))
    let alpha := theta * beta / (4 * upsilon d)
    0 < beta ∧ cFour⁻¹ / 2 ≤ beta ∧ beta ≤ upsilon d / 640 ∧
      0 < theta ∧ 0 < alpha ∧ alpha ≤ beta / 64 ∧
      (d : ℝ) * (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
        upsilon d ^ 2 / 1000000) ≤ upsilon d / 640 ∧
      ((d : ℝ) - 1) * (20 * K.cFive⁻¹) ≤ beta / 8 ∧
      4 * ((d : ℝ) - 1) * cEight * (2 * (Gamma : ℝ) + 5) ≤ alpha * K.cTen ∧
      36 * ((d : ℝ) - 1) * cEight ≤ alpha * constants.cTwelve ∧
      18 * cEight ≤ alpha * constants.cThirteen := by
  intro beta theta alpha
  have two : 2 ≤ cTwo := (le_max_left _ _).trans large
  have twoPositive : 0 < cTwo := by linarith only [two]
  obtain ⟨fourTwo, twoThree, threeFour, fourFive, fourEight⟩ :=
    some_power_order two threePower fourPower fivePower fiveEight
  have fourPositive : 0 < cFour := by linarith only [fourTwo]
  have eightTwo : 2 ≤ cEight := fourTwo.trans fourEight
  have twoEight : cTwo ≤ cEight := twoThree.trans (threeFour.trans fourEight)
  obtain ⟨dimensionTwo, inverseTwo⟩ := some_dimension_and_inverse d large
  have inverseRates := some_nonweak_inverse_rate d twoPositive nonweakLarge
  have betaRates : cFour⁻¹ / 2 ≤ beta ∧ 0 < beta ∧ beta ≤ upsilon d / 640 ∧
      ((d : ℝ) - 1) * (20 * K.cFive⁻¹) ≤ beta / 8 :=
    some_beta_rates d two fourTwo twoThree threeFour fourFive fivePower
      dimensionTwo inverseRates.1
  obtain ⟨layerEight, gammaEight⟩ := some_layer_bounds L Gamma K sixTwo sevenTwo
    fiveEight fiveThin hierarchy scale
  have betaEight : cEight⁻¹ / 2 ≤ beta :=
    (div_le_div_of_nonneg_right (inv_anti₀ fourPositive fourEight) (by norm_num)).trans betaRates.1
  have reserve : 0 < alpha ∧ alpha ≤ beta / 64 ∧ 1 ≤ alpha * cEight ^ 12 :=
    some_owner_reserve d L Gamma dimension positiveLayers eightTwo
      (dimensionTwo.trans twoEight) (inverseTwo.trans twoEight) layerEight gammaEight
      betaRates.2.1 betaEight
  have payments := some_common_reserve_payments d Gamma K constants reserve.1 eightTwo
    (dimensionTwo.trans twoEight) gammaEight reserve.2.2 tenPower twelvePower rootConstants thirteen
  have thetaPositive : 0 < theta := by
    have dimensionPositive : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have layerPositive : (0 : ℝ) < L := Nat.cast_pos.mpr positiveLayers
    have uPositive := upsilon_pos d
    dsimp only [theta]
    positivity
  have filledRate := some_filled_four_rate d twoPositive twoThree
    (twoThree.trans (threeFour.trans fourFive)) inverseRates.2
  exact ⟨betaRates.2.1, betaRates.1, betaRates.2.2.1, thetaPositive, reserve.1,
    reserve.2.1, filledRate, betaRates.2.2.2, payments.1, payments.2.1, payments.2.2⟩

private theorem some_actual_scalar_payment_data
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (positiveLayers : 0 < L)
    (K : LayerSelectionConstants) (constants : CombinationConstants)
    (cTwo cThree cFour cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (nonweakLarge : 2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) ≤ cTwo)
    (sixTwo : 2 ≤ K.cSix) (sevenTwo : 2 ≤ K.cSeven)
    (fiveEight : K.cFive ≤ cEight)
    (fiveThin : 10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive)
    (hierarchy : (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) *
      K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (s fixed H sigma rec rho bare : ℕ)
    (rhoNine : (rho : ℝ) ≤ 9 * (bare : ℝ))
    (bareUpper : (bare : ℝ) ≤ cEight * (s : ℝ))
    (rootSmall : (H : ℝ) ≤ constants.cTwelve⁻¹ * (rho : ℝ))
    (sigmaSmall : (sigma : ℝ) ≤ K.cTen⁻¹ * (bare : ℝ))
    (recSmall : (rec : ℝ) ≤ K.cTen⁻¹ * (bare : ℝ))
    (fixedBound : (fixed : ℝ) ≤ 20 * K.cFive⁻¹ * (s : ℝ)) :
    let beta := cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)
    let theta := upsilon d ^ 2 /
      (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ))
    let delta := (d : ℝ) - 1
    let alpha := theta * beta / (4 * upsilon d)
    0 < beta ∧ beta ≤ upsilon d / 640 ∧ 0 < theta ∧ 0 < alpha ∧
      alpha ≤ beta / 64 ∧
      (d : ℝ) * (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
        upsilon d ^ 2 / 1000000) ≤ upsilon d / 640 ∧
      delta * (fixed : ℝ) ≤ beta * (s : ℝ) / 8 ∧
      delta * ((H : ℝ) + (sigma : ℝ)) ≤ alpha * (s : ℝ) / 2 ∧
      delta * (2 * (H : ℝ) + 3 * (sigma : ℝ) +
        2 * ((Gamma : ℝ) + 1) * (rec : ℝ)) ≤ 3 * alpha * (s : ℝ) / 4 ∧
      constants.cThirteen⁻¹ * (rho : ℝ) ≤ alpha * (s : ℝ) / 2 := by
  intro beta theta delta alpha
  obtain ⟨betaPositive, _betaLower, betaRate, thetaPositive, alphaPositive, alphaRate,
    fourRate, fixedRate, tailRate, rootRate, gainRate⟩ :=
    q97_actual_some_common_power_payments d L Gamma dimension positiveLayers K constants
      cTwo cThree cFour cEight threePower fourPower fivePower large nonweakLarge
      sixTwo sevenTwo fiveEight fiveThin hierarchy scale tenPower twelvePower rootConstants thirteen
  have deltaNonnegative : 0 ≤ delta := by
    have dimensionReal : (2 : ℝ) ≤ d := Nat.cast_le.mpr dimension
    dsimp only [delta]
    linarith only [dimensionReal]
  have costs : delta * (2 * (H : ℝ) + 3 * (sigma : ℝ) +
        2 * ((Gamma : ℝ) + 1) * (rec : ℝ)) ≤ 3 * alpha * (s : ℝ) / 4 ∧
      delta * ((H : ℝ) + (sigma : ℝ)) ≤ alpha * (s : ℝ) / 2 ∧
      (rho : ℝ) / constants.cThirteen ≤ alpha * (s : ℝ) / 2 :=
    some_source_scalar_payments (Nat.cast_nonneg s) (Nat.cast_nonneg sigma)
    (Nat.cast_nonneg rec) (Nat.cast_nonneg Gamma) deltaNonnegative
    (zero_lt_one.trans_le K.one_le_cTen) constants.cTwelve_pos constants.cThirteen_pos
    rhoNine bareUpper rootSmall sigmaSmall recSmall tailRate rootRate gainRate
  have rewardPaid : constants.cThirteen⁻¹ * (rho : ℝ) ≤ alpha * (s : ℝ) / 2 := by
    simpa only [div_eq_mul_inv, mul_comm] using costs.2.2
  have fixedWeighted := mul_le_mul_of_nonneg_left fixedBound deltaNonnegative
  have fixedSelected := mul_le_mul_of_nonneg_right fixedRate (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have fixedPaid : delta * (fixed : ℝ) ≤ beta * (s : ℝ) / 8 := by
    nlinarith only [fixedWeighted, fixedSelected]
  exact ⟨betaPositive, betaRate, thetaPositive, alphaPositive, alphaRate, fourRate,
    fixedPaid, costs.2.1, costs.1, rewardPaid⟩

/-- Absorb the genuine SOME inventory alternatives with the same selected
constants. The conclusion is numerical: a subsequent actual bad-count
reader or chosen-owner completion applies the corresponding scalar score.
No classification, final bad-count estimate or desired Nine bound is an input. -/
theorem q97_actual_some_sparse_owner_scalar_payment
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (positiveLayers : 0 < L)
    (K : LayerSelectionConstants) (constants : CombinationConstants)
    (cTwo cThree cFour cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (nonweakLarge : 2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) ≤ cTwo)
    (sixTwo : 2 ≤ K.cSix) (sevenTwo : 2 ≤ K.cSeven)
    (fiveEight : K.cFive ≤ cEight)
    (fiveThin : 10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive)
    (hierarchy : (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) *
      K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (s G J four fixed H sigma rec rho bare : ℕ)
    (rhoNine : (rho : ℝ) ≤ 9 * (bare : ℝ))
    (bareUpper : (bare : ℝ) ≤ cEight * (s : ℝ))
    (rootSmall : (H : ℝ) ≤ constants.cTwelve⁻¹ * (rho : ℝ))
    (sigmaSmall : (sigma : ℝ) ≤ K.cTen⁻¹ * (bare : ℝ))
    (recSmall : (rec : ℝ) ≤ K.cTen⁻¹ * (bare : ℝ))
    (fixedBound : (fixed : ℝ) ≤ 20 * K.cFive⁻¹ * (s : ℝ)) :
    let beta := cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)
    let theta := upsilon d ^ 2 /
      (8 * (upsilon d * ((Gamma : ℝ) + 1) + (d : ℝ)) * (L : ℝ))
    let delta := (d : ℝ) - 1
    (beta * (s : ℝ) ≤ proposition1217Gain d G four ∨
      beta * (s : ℝ) ≤ proposition1217Gain d (G + J) four ∨
      ((s : ℝ) / 160 ≤ (G : ℝ) ∧
        (four : ℝ) ≤ (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
          upsilon d ^ 2 / 1000000) * (s : ℝ))) →
    constants.cThirteen⁻¹ * (rho : ℝ) ≤
        upsilon d / 2 * (G : ℝ) -
          delta * ((four : ℝ) + (fixed : ℝ) + (H : ℝ) + (sigma : ℝ)) + (H : ℝ) ∨
      constants.cThirteen⁻¹ * (rho : ℝ) ≤ theta * (J : ℝ) -
        delta * (2 * (H : ℝ) + 3 * (sigma : ℝ) +
          2 * ((Gamma : ℝ) + 1) * (rec : ℝ)) := by
  intro beta theta delta available
  obtain ⟨betaPositive, betaRate, thetaPositive, alphaPositive, alphaRate, fourRate,
    fixedPaid, otherPaid, replacementPaid, rewardPaid⟩ :=
    some_actual_scalar_payment_data d L Gamma dimension positiveLayers K constants
      cTwo cThree cFour cEight threePower fourPower fivePower large nonweakLarge
      sixTwo sevenTwo fiveEight fiveThin hierarchy scale tenPower twelvePower rootConstants thirteen
      s fixed H sigma rec rho bare rhoNine bareUpper rootSmall sigmaSmall recSmall fixedBound
  rcases available with direct | union | ⟨filled, bounded⟩
  · left
    have actual : beta * (s : ℝ) ≤ upsilon d / 2 * (G : ℝ) - (d : ℝ) * (four : ℝ) := direct
    exact some_old_score_of_gain betaPositive.le (Nat.cast_nonneg s) (Nat.cast_nonneg four)
      (Nat.cast_nonneg H) rfl alphaRate actual fixedPaid otherPaid rewardPaid
  · have actual : beta * (s : ℝ) ≤
        upsilon d / 2 * ((G : ℝ) + (J : ℝ)) - (d : ℝ) * (four : ℝ) := by
      simpa only [proposition1217Gain, Nat.cast_add] using union
    exact some_owner_score_alternative (upsilon_pos d) betaPositive thetaPositive alphaPositive
      (Nat.cast_nonneg s) (Nat.cast_nonneg four) (Nat.cast_nonneg H) rfl rfl alphaRate
      actual fixedPaid otherPaid replacementPaid rewardPaid
  · left
    have actual := some_filled_gain (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      (upsilon_pos d).le (Nat.cast_nonneg s) betaRate fourRate filled bounded
    exact some_old_score_of_gain betaPositive.le (Nat.cast_nonneg s) (Nat.cast_nonneg four)
      (Nat.cast_nonneg H) rfl alphaRate actual fixedPaid otherPaid rewardPaid

/-- A blank actual fine cell supplies the genuine beta-G inventory.
Its retained score follows directly, without taking an owner alternative. -/
theorem q97_actual_some_direct_retained_scalar_payment
    (d L Gamma : ℕ) (dimension : 2 ≤ d) (positiveLayers : 0 < L)
    (K : LayerSelectionConstants) (constants : CombinationConstants)
    (cTwo cThree cFour cEight : ℝ)
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : K.cFive = cFour ^ 100)
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (nonweakLarge : 2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) ≤ cTwo)
    (sixTwo : 2 ≤ K.cSix) (sevenTwo : 2 ≤ K.cSeven)
    (fiveEight : K.cFive ≤ cEight)
    (fiveThin : 10 * ((L * (Gamma + 2) : ℕ) : ℝ) ≤ K.cFive)
    (hierarchy : (3 * (Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (Gamma + 1) *
      K.cFive ^ (L * (Gamma + 2)) ≤ cEight)
    (tenPower : K.cTen = (cEight ^ 100) ^ 100)
    (twelvePower : K.cTwelve = (((cEight ^ 100) ^ 100) ^ 100) ^ 100)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (thirteen : 34 * (3 : ℝ) ^ (d + 1) * constants.cTwelve ≤ constants.cThirteen)
    (s G four fixed H sigma rec rho bare : ℕ)
    (rhoNine : (rho : ℝ) ≤ 9 * (bare : ℝ))
    (bareUpper : (bare : ℝ) ≤ cEight * (s : ℝ))
    (rootSmall : (H : ℝ) ≤ constants.cTwelve⁻¹ * (rho : ℝ))
    (sigmaSmall : (sigma : ℝ) ≤ K.cTen⁻¹ * (bare : ℝ))
    (recSmall : (rec : ℝ) ≤ K.cTen⁻¹ * (bare : ℝ))
    (fixedBound : (fixed : ℝ) ≤ 20 * K.cFive⁻¹ * (s : ℝ)) :
    let beta := cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)
    let delta := (d : ℝ) - 1
    beta * (s : ℝ) ≤ proposition1217Gain d G four →
    constants.cThirteen⁻¹ * (rho : ℝ) ≤
      upsilon d / 2 * (G : ℝ) -
        delta * ((four : ℝ) + (fixed : ℝ) + (H : ℝ) + (sigma : ℝ)) + (H : ℝ) := by
  intro beta delta direct
  obtain ⟨betaPositive, _betaRate, _thetaPositive, _alphaPositive, alphaRate, _fourRate,
    fixedPaid, otherPaid, _replacementPaid, rewardPaid⟩ :=
    some_actual_scalar_payment_data d L Gamma dimension positiveLayers K constants
      cTwo cThree cFour cEight threePower fourPower fivePower large nonweakLarge
      sixTwo sevenTwo fiveEight fiveThin hierarchy scale tenPower twelvePower rootConstants thirteen
      s fixed H sigma rec rho bare rhoNine bareUpper rootSmall sigmaSmall recSmall fixedBound
  have actual : beta * (s : ℝ) ≤
      upsilon d / 2 * (G : ℝ) - (d : ℝ) * (four : ℝ) := direct
  exact some_old_score_of_gain betaPositive.le (Nat.cast_nonneg s) (Nat.cast_nonneg four)
    (Nat.cast_nonneg H) rfl alphaRate actual fixedPaid otherPaid rewardPaid

end Boltzmann.HardSphere.Proposition97Qualified
