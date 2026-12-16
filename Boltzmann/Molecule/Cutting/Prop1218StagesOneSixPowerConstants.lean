module

public import Boltzmann.Molecule.Cutting.Prop1218OriginalPowerConstants
public import Boltzmann.Molecule.Cutting.Prop1218StageBounds

/-!
# Original power choices pay Stages 1–6 including the earlier prefix

Use exactly cThree = cTwo^100, cFour = cThree^100 and cFive = cFour^100.
Apply the existing original-power scalar lemma at half cTwo, then compare
these original powers. The threshold also pays the explicit SELECT loss.
No algorithm or numerical constant in the source execution is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- One sufficient dimension-dependent size of the original cTwo supplies
all scalar consumers for the same original hundredth-power hierarchy. -/
theorem p1218_stagesOneSix_constants_of_original_powers
    (d : ℕ) {cTwo rho3 : ℝ} (rhoNonneg : 0 ≤ rho3)
    (large : max (2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
      (30 * proposition1218SelectLossCoefficient d) ≤ cTwo) :
    let cThree := cTwo ^ 100
    let cFour := cThree ^ 100
    let cFive := cFour ^ 100
    0 < cTwo ∧ 0 < cThree ∧ 0 < cFour ∧ 0 < cFive ∧
      2 * cTwo⁻¹ * rho3 ≤ rho3 / 20 ∧
      proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 ≤ rho3 / 30 ∧
      20 * cFive⁻¹ * rho3 ≤ rho3 / 42 ∧
      cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
        (d : ℝ) * (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹) := by
  intro cThree cFour cFive
  have baseLarge : 2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) ≤ cTwo := (le_max_left _ _).trans large
  have halfLarge : max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) ≤ cTwo / 2 := by linarith
  obtain ⟨halfPositive, halfFourPositive, halfFivePositive, _halfFourOrder, _halfFiveOrder,
      halfHierarchy, halfSmall⟩ := p1218_stageFour_constants_of_original_powers d halfLarge
  have base840 : (840 : ℝ) ≤ cTwo / 2 := (le_max_left _ _).trans halfLarge
  have twoPositive : 0 < cTwo := by linarith
  have twoOne : 1 ≤ cTwo := by linarith
  have threeOrder : cTwo ≤ cThree := le_self_pow₀ twoOne (by norm_num)
  have fourOrder : cThree ≤ cFour := le_self_pow₀ (twoOne.trans threeOrder) (by norm_num)
  have fiveOrder : cFour ≤ cFive := le_self_pow₀ ((twoOne.trans threeOrder).trans fourOrder) (by norm_num)
  have threePositive : 0 < cThree := twoPositive.trans_le threeOrder
  have fourPositive : 0 < cFour := threePositive.trans_le fourOrder
  have fivePositive : 0 < cFive := fourPositive.trans_le fiveOrder
  have halfLe : cTwo / 2 ≤ cTwo := by linarith
  have halfPowerLe : (cTwo / 2) ^ 100 ≤ cThree := pow_le_pow_left₀ halfPositive.le halfLe 100
  have halfFourLe : (cTwo / 2) ^ 100 ≤ cFour := halfPowerLe.trans fourOrder
  have halfFiveLe : ((cTwo / 2) ^ 100) ^ 100 ≤ cFive :=
    (pow_le_pow_left₀ halfFourPositive.le halfPowerLe 100).trans fiveOrder
  have inverseFour := inv_anti₀ halfFourPositive halfFourLe
  have inverseFive := inv_anti₀ halfFivePositive halfFiveLe
  have inverseThree := inv_anti₀ twoPositive threeOrder
  have halfInverse : (cTwo / 2)⁻¹ = 2 * cTwo⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have budget : 3 * cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹ ≤
      3 * (cTwo / 2)⁻¹ + 20 * (((cTwo / 2) ^ 100) ^ 100)⁻¹ := by
    rw [halfInverse]
    linarith
  have weighted := mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hierarchy : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
      (d : ℝ) * (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹) := by linarith
  have inverseSmall : cTwo⁻¹ ≤ (40 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have oneScalar : 2 * cTwo⁻¹ ≤ (1 : ℝ) / 20 := by norm_num at inverseSmall ⊢; linarith
  have lossLarge : 30 * proposition1218SelectLossCoefficient d ≤ cTwo := (le_max_right _ _).trans large
  have threeScalar : proposition1218SelectLossCoefficient d * cTwo⁻¹ ≤ (1 : ℝ) / 30 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ twoPositive).mpr
    linarith
  have fourScalar : 20 * cFive⁻¹ ≤ (1 : ℝ) / 42 := by linarith
  refine ⟨twoPositive, threePositive, fourPositive, fivePositive, ?_, ?_, ?_, hierarchy⟩
  · have scaled := mul_le_mul_of_nonneg_right oneScalar rhoNonneg
    nlinarith
  · have scaled := mul_le_mul_of_nonneg_right threeScalar rhoNonneg
    nlinarith
  · have scaled := mul_le_mul_of_nonneg_right fourScalar rhoNonneg
    nlinarith

end Boltzmann.Molecule.RawIncidence
