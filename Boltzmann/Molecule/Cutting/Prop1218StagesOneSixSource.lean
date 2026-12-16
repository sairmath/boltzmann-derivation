module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeAfterStageOne
public import Boltzmann.Molecule.Cutting.Prop1218RetainedPrefixOriginalEquation
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeWeakSeedSource

/-!
# Both Stage 2 branches on one original Stage 1 source

The source producer supplies one R/V and its actual complete large branch.
Test that same V. If small, continue the same R/V through actual SELECT,
Stage 4 and one terminal branch, replay under the original D and append the
same prefix. The small MAINUD branch uses its proved original rho/35
bound. No independently produced Stage 1 witnesses are identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Both Stage 2 alternatives now give a complete original cutting, with
the same Stage 1 prefix and the same original D, in the small source regime. -/
theorem p1218_stagesOneSix_source_equation1226
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} (U : data.incidence.proposition1217UD)
    {rho3 cTwo cThree cFour cFive : ℝ}
    (red : data.incidence.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((data.incidence.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (lowerSmall : (data.incidence.bondComponentNumber U.lower : ℝ) < cThree⁻¹ * rho3)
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
      (d : ℝ) * (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 20 * cFive⁻¹))
    (largeCost : cThree⁻¹ * rho3 + 10 * cFive⁻¹ * rho3 ≤ cTwo⁻¹ * rho3)
    (largeGain : cFour⁻¹ ≤ upsilon d / 20 * ((10 / upsilon d) ^ 4 * cTwo⁻¹) -
      (d : ℝ) * (2 * cTwo⁻¹ + 0)) :
    let M := data.incidence
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD) (T : M.proposition1217Tally),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧ T.start = U.state ∧
      T.steps.take R.steps.length = R.steps ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      M.proposition1217Prop1218Conclusion D U cFour rho3 := by
  intro M
  obtain ⟨R, V, largeRun, largeT, rStart, rEnd, vInside, _vUpper, vLower, canonical,
    singletons, _qStart, _qEnd, _qTrace, largeStart, largePrefix, _largeFour, _largePair,
    largeNoB, largeNo44, _largeCount, _largeRho, _largeAmbient, _largeCost, largeFinish,
    none, rFour, full, good, _weakSeeds⟩ :=
    proposition1218_stageOne_exists_source_weak_seeds wf.linePathWellFormed wf.parentAcyclic
      regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo U red small stageOneConstants
  by_cases large : (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 ≤
      (M.proposition1218OvComponentNumber V.state (M.proposition1218StageTwoZ0 V.state V.lower) : ℝ)
  · obtain ⟨equation, conclusion⟩ := largeFinish d D cThree cFour reductionOne
      (not_le_of_gt lowerSmall) largeCost largeGain large
    refine ⟨R, V, largeT, rStart, rEnd, vInside, canonical, largeStart, ?_, largeNo44, ?_, equation, conclusion⟩
    · have prefixLaw := congrArg (List.take R.steps.length) largePrefix
      simpa only [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.take_left] using prefixLaw
    · intro sa member shape
      exact False.elim ((List.countP_eq_zero.mp largeNoB sa member) (decide_eq_true shape))
  · have smallZ := le_of_lt (lt_of_not_ge large)
    obtain ⟨family, n, cuts, Q, K, P, f, parts, _output, pStart, pEnd, pSteps, _pFour,
      _pBound, pShapes, wInside, _wUpper, _wLower, outside, ud, noTop, proper, wNone, wFull,
      lowerFull, _laterGood, budget, _nativeExecutions⟩ :=
      p1218_stageThree_actual_source_after_stageOne data wf regular noTwo U R V
        rStart rEnd vInside vLower canonical none rFour full good singletons D
    let W := (V.afterFreeCut (family.biUnion id)).afterFreeCut cuts.toFinset
    obtain ⟨prefixCost, wGood⟩ := budget weakSmall smallZ stageThreeConstants
    have lowerBudget : (Nat.card {c : M.BondComponent W.lower //
        M.r106IsFullIn W.state (M.componentOfClass W.lower c)} : ℝ) ≤ cThree⁻¹ * rho3 :=
      (Nat.cast_le.mpr lowerFull).trans lowerSmall.le
    obtain ⟨tail, T, _tailStart, tStart, tSteps, _cost, no44, goodB, equation, conclusion⟩ :=
      p1218_retained_prefix_original_equation1226 data wf regular noTwo hbond U W (wInside.trans vInside)
        P pStart pEnd pShapes ud noTop proper wNone D V.state V.lower wInside outside reductionOne
        prefixCost wGood wFull lowerBudget stageFourConstants rhoNonneg cThreeNonneg hierarchy
    refine ⟨R, V, T, rStart, rEnd, vInside, canonical, tStart, ?_, no44,
      fun sa member shape => (goodB sa member shape).2, equation, conclusion⟩
    simp only [tSteps, pSteps, List.append_assoc, List.take_left]

end Boltzmann.Molecule.RawIncidence
