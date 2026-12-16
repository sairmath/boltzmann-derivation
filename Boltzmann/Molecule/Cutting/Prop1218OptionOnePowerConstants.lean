module

public import Boltzmann.Molecule.Cutting.Prop1218StagesOneSixPowerConstants

/-!
# Original powers pay the earlier Option 1 cost in (12.11)

Keep cThree, cFour and cFive as the original hundredth powers. The already
used sufficiently-large cTwo condition pays the 100*cFive inverse prefix
cost while leaving at least half of cFour inverse. Beyond the exceptional
layer-selection growth, only cFive <= cEight is needed here. The original
hundredth powers cNine, cTen and cEleven then give the printed final gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- The same original power choices imply the two scalar conditions
that transfer (12.26) through the actual Option 1 Four cost to (12.11). -/
theorem p1218_optionOne_constants_of_original_powers
    (d : ℕ) {cTwo rho : ℝ} (rhoNonnegative : 0 ≤ rho)
    (large : max (2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
      (30 * proposition1218SelectLossCoefficient d) ≤ cTwo) :
    let cThree := cTwo ^ 100
    let cFour := cThree ^ 100
    let cFive := cFour ^ 100
    ∀ cEight : ℝ, cFive ≤ cEight →
    let cNine := cEight ^ 100
    let cTen := cNine ^ 100
    let cEleven := cTen ^ 100
    0 ≤ cFour⁻¹ - (d : ℝ) * (100 * cFive⁻¹) ∧
      cEleven⁻¹ * rho ≤ (cFour⁻¹ - (d : ℝ) * (100 * cFive⁻¹)) * (cEight⁻¹ * rho) := by
  intro cThree cFour cFive cEight eightOrder cNine cTen cEleven
  let a := upsilon d / 2 * (upsilon d ^ 2 / 10000000)
  have positive := upsilon_pos d
  have smallU := (upsilon_lt_one d).le
  have square : upsilon d ^ 2 ≤ 1 := by nlinarith
  have cube : upsilon d * upsilon d ^ 2 ≤ 1 := by nlinarith
  have aPositive : 0 < a := by dsimp [a]; positivity
  have aSmall : a ≤ 1 / 10 := by dsimp [a]; nlinarith
  have baseLarge : 2 * max 840 ((1 + 23 * (d : ℝ)) / a) ≤ cTwo :=
    (le_max_left _ _).trans large
  have floor : (840 : ℝ) ≤ max 840 ((1 + 23 * (d : ℝ)) / a) := le_max_left _ _
  have twoLarge : 2 ≤ cTwo := by linarith
  have dimensionSmall : 200 * (d : ℝ) ≤ (1 + 23 * (d : ℝ)) / a := by
    apply (le_div_iff₀ aPositive).mpr
    have weighted := mul_le_mul_of_nonneg_left aSmall (show 0 ≤ 200 * (d : ℝ) by positivity)
    nlinarith
  have quotient : (1 + 23 * (d : ℝ)) / a ≤ max 840 ((1 + 23 * (d : ℝ)) / a) := le_max_right _ _
  have dimension : 200 * (d : ℝ) ≤ cTwo := by linarith
  have twoOne : 1 ≤ cTwo := by linarith
  have twoPositive : 0 < cTwo := by linarith
  have threeOrder : cTwo ≤ cThree := le_self_pow₀ twoOne (by norm_num)
  have fourOrder : cThree ≤ cFour := le_self_pow₀ (twoOne.trans threeOrder) (by norm_num)
  have fourOne : 1 ≤ cFour := (twoOne.trans threeOrder).trans fourOrder
  have fiveOrder : cFour ≤ cFive := le_self_pow₀ fourOne (by norm_num)
  have fourPositive : 0 < cFour := (twoPositive.trans_le threeOrder).trans_le fourOrder
  have fivePositive : 0 < cFive := fourPositive.trans_le fiveOrder
  have fourSquared : cFour ^ 2 ≤ cFive := pow_le_pow_right₀ fourOne (by norm_num)
  have dimensionFour : 200 * (d : ℝ) ≤ cFour := (dimension.trans threeOrder).trans fourOrder
  have paid : 200 * (d : ℝ) * cFour ≤ cFive := by nlinarith
  have scaled := mul_le_mul_of_nonneg_right paid (inv_pos.mpr fivePositive).le
  have scaledAgain := mul_le_mul_of_nonneg_right scaled (inv_pos.mpr fourPositive).le
  have half : 100 * (d : ℝ) * cFive⁻¹ ≤ cFour⁻¹ / 2 := by
    field_simp [fourPositive.ne', fivePositive.ne'] at scaledAgain ⊢
    nlinarith
  have net : cFour⁻¹ / 2 ≤ cFour⁻¹ - (d : ℝ) * (100 * cFive⁻¹) := by nlinarith
  have eightPositive : 0 < cEight := fivePositive.trans_le eightOrder
  have eightTwo : 2 ≤ cEight := (((twoLarge.trans threeOrder).trans fourOrder).trans fiveOrder).trans eightOrder
  have eightOne : 1 ≤ cEight := by linarith
  have nineOrder : cEight ≤ cNine := le_self_pow₀ eightOne (by norm_num)
  have tenOrder : cNine ≤ cTen := le_self_pow₀ (eightOne.trans nineOrder) (by norm_num)
  have elevenOrder : cTen ≤ cEleven := le_self_pow₀ ((eightOne.trans nineOrder).trans tenOrder) (by norm_num)
  have cubeEight : cEight ^ 3 ≤ cNine := pow_le_pow_right₀ eightOne (by norm_num)
  have fourEight : cFour ≤ cEight := fiveOrder.trans eightOrder
  have product : 2 * cFour * cEight ≤ cEleven := by
    have times := mul_le_mul_of_nonneg_right fourEight eightPositive.le
    have squareTimes := mul_le_mul_of_nonneg_right eightTwo (sq_nonneg cEight)
    have next := cubeEight.trans (tenOrder.trans elevenOrder)
    nlinarith
  have reciprocal := inv_anti₀ (by positivity : (0 : ℝ) < 2 * cFour * cEight) product
  have weightedNet := mul_le_mul_of_nonneg_right net (inv_pos.mpr eightPositive).le
  have coefficient : cEleven⁻¹ ≤ (cFour⁻¹ - (d : ℝ) * (100 * cFive⁻¹)) * cEight⁻¹ := by
    have identity : (2 * cFour * cEight)⁻¹ = cFour⁻¹ / 2 * cEight⁻¹ := by
      simp only [mul_inv_rev]
      ring
    rw [identity] at reciprocal
    exact reciprocal.trans weightedNet
  refine ⟨le_trans (by positivity) net, ?_⟩
  have final := mul_le_mul_of_nonneg_right coefficient rhoNonnegative
  simpa only [mul_assoc] using final

end Boltzmann.Molecule.RawIncidence
