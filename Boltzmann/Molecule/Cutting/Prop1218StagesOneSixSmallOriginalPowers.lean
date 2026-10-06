module

public import Boltzmann.Molecule.Cutting.Prop1218StagesOneSixSmallSource
public import Boltzmann.Molecule.Cutting.Prop1218StagesOneSixPowerConstants

/-!
# Original power specialization of the same Stage 1–6 small source execution

Use the paper's same hundredth-power parameter choices and an explicit
sufficient size of cTwo. All earlier-stage scalar conditions and the final
prefix-inclusive hierarchy are consequences, not additional assumptions.
The complete original-D execution is the one already constructed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The same original power choices imply (12.26) for the source small
branch, including every chronological prefix and preprocessing Four cost. -/
theorem p1218_stagesOneSix_small_source_original_powers
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    {rho3 cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (red : data.incidence.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((data.incidence.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (lowerSmall : (data.incidence.bondComponentNumber U.lower : ℝ) ≤ cThree⁻¹ * rho3)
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
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD)
        (family : Finset (Finset M.Atom)) (n : ℕ) (cuts : List M.Atom) (P : M.proposition1217Run),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218StageThreeSelectOutput V
        (M.proposition1218StageThreeWeakSeeds V.state D V.lower) family n ∧
      let W := (V.afterFreeCut (family.biUnion id)).afterFreeCut cuts.toFinset
      P.start = U.state ∧ P.remaining = W.state ∧ P.steps.take R.steps.length = R.steps ∧
      ((M.proposition1218OvComponentNumber V.state (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ) ≤
        (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 →
        (P.fourCount : ℝ) ≤ 3 * cTwo⁻¹ * rho3 ∧
        ∃ Q T : M.proposition1217Tally,
          Q.start = W.state ∧ T.start = U.state ∧ T.steps = P.steps ++ Q.steps ∧
          T.fourCount = P.fourCount + Q.fourCount ∧ T.fortyFourCount = 0 ∧
          (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ W.lower ∧ M.IsGoodPiece sa.1 sa.2 D) ∧
          proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
          M.proposition1217Prop1218Conclusion D U cFour rho3) := by
  subst cThree
  subst cFour
  subst cFive
  obtain ⟨_twoPositive, threePositive, _fourPositive, _fivePositive,
    stageOneConstants, stageThreeConstants, stageFourConstants, hierarchy⟩ :=
    p1218_stagesOneSix_constants_of_original_powers d rhoNonneg large
  exact p1218_stagesOneSix_small_source_equation1226 data wf regular noTwo U red small lowerSmall D
    weakSmall reductionOne stageOneConstants stageThreeConstants stageFourConstants rhoNonneg
    (inv_pos.mpr threePositive).le hierarchy

end Boltzmann.Molecule.RawIncidence
