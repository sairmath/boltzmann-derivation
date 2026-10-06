module

public import Boltzmann.Molecule.Cutting.Prop1218StagesOneThreePhysicalSource
public import Boltzmann.Molecule.Cutting.Prop1218RetainedPrefixOriginalEquation

/-!
# One original source execution through the Stage 2 small branch

Generate Stage 1, SELECT and upper cleanup once. On the resulting Stage 2
small test, their same original prefix has the proved Four budget and its
actual remainder has the Stage 4 inputs. Execute one terminal branch on
that actual remainder, replay to the original D, and append to the same
prefix. The total scalar hierarchy explicitly includes all earlier costs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- The original reduced source constructs one chronological complete
cutting satisfying (12.26) when its produced Stage 2 test is small. The
small MAINUD branch uses its original source-specific rho/35 gain bound. -/
theorem p1218_stagesOneSix_small_source_equation1226
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    {rho3 cTwo cThree cFour cFive : ℝ}
    (red : data.incidence.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((data.incidence.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (lowerSmall : (data.incidence.bondComponentNumber U.lower : ℝ) ≤ cThree⁻¹ * rho3)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (weakSmall : (data.incidence.definition1216WeakDegeneracyCount D U.lower : ℝ) < cTwo⁻¹ * rho3)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ B : Finset data.incidence.Atom, B ⊆ S → data.incidence.PieceIsThirtyThreeA S B →
        data.incidence.IsGoodPiece S B D)
    (stageOneConstants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20)
    (stageThreeConstants : proposition1218SelectLossCoefficient d * cTwo⁻¹ * rho3 ≤ rho3 / 30)
    (stageFourConstants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42)
    (rhoNonneg : 0 ≤ rho3) (cThreeNonneg : 0 ≤ cThree⁻¹)
    (hierarchy : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
      (d : ℝ) * (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹)) :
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
  intro M
  obtain ⟨R, V, rStart, rEnd, vInside, _vUpper, _vLower, canonical, _vNone, _rFour,
    family, n, cuts, Q, K, P, f, parts, output, pStart, pEnd, pSteps, _pFour, _pBound,
    pShapes, wInside, _wUpper, _wLower, outside, ud, noTop, proper, none, full,
    lowerFull, _laterGood, budget, _nativeExecutions⟩ :=
    p1218_stagesOneThree_actual_source data wf regular noTwo U red small stageOneConstants D
  let W := (V.afterFreeCut (family.biUnion id)).afterFreeCut cuts.toFinset
  refine ⟨R, V, family, n, cuts, P, rStart, rEnd, vInside, canonical, output, pStart, pEnd, ?_, ?_⟩
  · rw [pSteps]
    exact List.take_left
  · intro smallZ
    obtain ⟨prefixCost, good⟩ := budget weakSmall smallZ stageThreeConstants
    have lowerBudget : (Nat.card {c : M.BondComponent W.lower //
        M.r106IsFullIn W.state (M.componentOfClass W.lower c)} : ℝ) ≤ cThree⁻¹ * rho3 :=
      (Nat.cast_le.mpr lowerFull).trans lowerSmall
    refine ⟨prefixCost, ?_⟩
    exact p1218_retained_prefix_original_equation1226 data wf regular noTwo hbond U W (wInside.trans vInside)
      P pStart pEnd pShapes ud noTop proper none D V.state V.lower wInside outside reductionOne
      prefixCost good full lowerBudget stageFourConstants rhoNonneg cThreeNonneg hierarchy

end Boltzmann.Molecule.RawIncidence
