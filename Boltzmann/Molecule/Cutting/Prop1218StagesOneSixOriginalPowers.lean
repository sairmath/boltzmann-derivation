module

public import Boltzmann.Molecule.Cutting.Prop1218StagesOneSixSource
public import Boltzmann.Molecule.Cutting.Prop1218StagesOneSixPowerConstants
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOriginalPowerConstants

/-!
# Both Stage 2 branches with the same original hundredth-power constants

Fix the original cThree, cFour and cFive as the successive hundredth
powers of cTwo. A single explicit size requirement implies all scalar
conditions in both branches of the same original Stage 1 source execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- In the small initial source regime, one actual complete original-D
cutting satisfies (12.26), using the paper's same power choices in both
Stage 2 branches. Every scalar budget is derived from the size of cTwo. -/
theorem p1218_stagesOneSix_source_original_powers
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    {rho3 cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (red : data.incidence.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((data.incidence.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (lowerSmall : (data.incidence.bondComponentNumber U.lower : ℝ) < cThree⁻¹ * rho3)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (weakSmall : (data.incidence.definition1216WeakDegeneracyCount D U.lower : ℝ) < cTwo⁻¹ * rho3)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ B : Finset data.incidence.Atom, B ⊆ S → data.incidence.PieceIsThirtyThreeA S B →
        data.incidence.IsGoodPiece S B D)
    (rhoNonneg : 0 ≤ rho3)
    (large : max (2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
      (30 * proposition1218SelectLossCoefficient d) ≤ cTwo) :
    let M := data.incidence
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD) (T : M.proposition1217Tally),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧ T.start = U.state ∧
      T.steps.take R.steps.length = R.steps ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      M.proposition1217Prop1218Conclusion D U cFour rho3 := by
  subst cThree
  subst cFour
  subst cFive
  obtain ⟨_twoPositive, threePositive, _fourPositive, _fivePositive,
    stageOneConstants, stageThreeConstants, stageFourConstants, hierarchy⟩ :=
    p1218_stagesOneSix_constants_of_original_powers d rhoNonneg large
  have baseLarge : 2 * max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) ≤ cTwo := (le_max_left _ _).trans large
  have floor : (840 : ℝ) ≤ max 840 ((1 + 23 * (d : ℝ)) /
      (upsilon d / 2 * (upsilon d ^ 2 / 10000000))) := le_max_left _ _
  have twoLarge : 12 ≤ cTwo := by linarith
  obtain ⟨largeCost, largeGain⟩ := p1218_stageTwo_constants_of_original_powers d rhoNonneg twoLarge
  exact p1218_stagesOneSix_source_equation1226 data wf regular noTwo U red small lowerSmall D
    weakSmall reductionOne stageOneConstants stageThreeConstants stageFourConstants rhoNonneg
    (inv_pos.mpr threePositive).le hierarchy largeCost largeGain

end Boltzmann.Molecule.RawIncidence
