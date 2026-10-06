module

public import Boltzmann.Molecule.Cutting.Prop1218RetainedStageFourOriginalBounds
public import Boltzmann.Molecule.Cutting.Prop1218StageFourOriginalEquation

/-!
# Original terminal gain pays the actual prefix and all subsequent costs

Append the actual retained-source completion to the supplied chronological
original prefix. Every prefix output is 2, 3, 4 or 33A, while the retained
completion's 33B outputs are good under the same original D. The scalar
hierarchy explicitly pays the prefix Four cost and all subsequent costs.
The Stage 6 branch uses its proved original rho/35 good-count bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem original_small_arithmetic_with_prefix
    (d : ℕ) {rho cThree cFour cFive earlier G F : ℝ}
    (rhoNonneg : 0 ≤ rho) (cThreeNonneg : 0 ≤ cThree⁻¹)
    (fourBound : F ≤ (earlier + 2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho)
    (gain : rho / 35 ≤ G)
    (constants : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
      (d : ℝ) * (earlier + 3 * cThree⁻¹ + 20 * cFive⁻¹)) :
    cFour⁻¹ * rho ≤ upsilon d / 2 * G - (d : ℝ) * F := by
  have positive := (upsilon_pos d).le
  have smallU := (upsilon_lt_one d).le
  have uSquared : upsilon d ^ 2 ≤ 1 := by nlinarith
  have uCubed : upsilon d ^ 3 ≤ upsilon d := by nlinarith
  have dimension := p1218_dimension_mul_upsilon_le_one d
  have dimensionSquared : (d : ℝ) * upsilon d ^ 2 ≤ upsilon d := by
    nlinarith [mul_le_mul_of_nonneg_right dimension positive]
  have scaleCube := mul_le_mul_of_nonneg_right uCubed rhoNonneg
  have scaleDimension := mul_le_mul_of_nonneg_right dimensionSquared rhoNonneg
  have weightedGain := mul_le_mul_of_nonneg_left gain positive
  have weightedFour := mul_le_mul_of_nonneg_left fourBound (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hierarchy := mul_le_mul_of_nonneg_right constants rhoNonneg
  have lowerNonneg : 0 ≤ (d : ℝ) * cThree⁻¹ * rho :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) cThreeNonneg) rhoNonneg
  have positiveScale : 0 ≤ upsilon d * rho := mul_nonneg positive rhoNonneg
  nlinarith

/-- An actual earlier prefix followed by the retained source execution
satisfies (12.26) on the original input, under the explicit total hierarchy. -/
theorem p1218_retained_prefix_original_equation1226
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U W : data.incidence.proposition1217UD) (inside : W.state ⊆ U.state)
    (P : data.incidence.proposition1217Run) (pStart : P.start = U.state) (pEnd : P.remaining = W.state)
    (pShapes : ∀ sa ∈ P.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (ud : data.incidence.proposition1217IsUDMolecule hbond W)
    (noTop : data.incidence.NoCTopFixedEndIn W.state W.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond W.state W.lower)
    (none : data.incidence.proposition1218SourceUpperTwoConnections W = ∅)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (seedState L : Finset data.incidence.Atom) (later : W.state ⊆ seedState)
    (outside : W.lower ⊆ L \ data.incidence.proposition1218StageThreeWeakSeeds seedState D L)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ B : Finset data.incidence.Atom, B ⊆ S → data.incidence.PieceIsThirtyThreeA S B →
        data.incidence.IsGoodPiece S B D)
    {rho3 cThree cFour cFive earlier : ℝ}
    (prefixCost : (P.fourCount : ℝ) ≤ earlier * rho3)
    (initialGood : rho3 / 6 ≤ ((data.incidence.proposition1218GoodUDConnections W).card : ℝ))
    (initialFull : (data.incidence.proposition1217FullComponentNumber W : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (initialLower : (Nat.card {c : data.incidence.BondComponent W.lower //
      data.incidence.r106IsFullIn W.state (data.incidence.componentOfClass W.lower c)} : ℝ) ≤ cThree⁻¹ * rho3)
    (constants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42)
    (rhoNonneg : 0 ≤ rho3) (cThreeNonneg : 0 ≤ cThree⁻¹)
    (hierarchy : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
      (d : ℝ) * (earlier + 3 * cThree⁻¹ + 20 * cFive⁻¹)) :
    ∃ Q T : data.incidence.proposition1217Tally,
      Q.start = W.state ∧ T.start = U.state ∧ T.steps = P.steps ++ Q.steps ∧
      T.fourCount = P.fourCount + Q.fourCount ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        sa.2 ⊆ W.lower ∧ data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      data.incidence.proposition1217Prop1218Conclusion D U cFour rho3 := by
  let M := data.incidence
  have localReduction : ∀ S : Finset M.Atom, S ⊆ W.state →
      ∀ B : Finset M.Atom, B ⊆ S → M.PieceIsThirtyThreeA S B → M.IsGoodPiece S B D :=
    fun S current B cut shape => reductionOne S (current.trans inside) B cut shape
  obtain ⟨_nativeT, Q, last, V, _nativeStart, qStart, _steps, _four, qNo44, qGoodB, _exactCrossings, _crossings, _full, branch⟩ :=
    p1218_retained_stageFour_original_bounds data wf regular noTwo hbond W ud noTop proper none
      D seedState L later outside localReduction rhoNonneg initialGood initialFull initialLower constants
  have compatible : Q.start = P.remaining := qStart.trans pEnd.symm
  let T := P.appendTally Q compatible
  have four : T.fourCount = P.fourCount + Q.fourCount := proposition1217_appendTally_fourCount P Q compatible
  have gain : Q.goodCount D ≤ T.goodCount D := by
    change Q.goodCount D ≤ (P.appendTally Q compatible).goodCount D
    rw [proposition1217_appendTally_goodCount]
    exact Nat.le_add_left _ _
  have prefixNotB : ∀ sa ∈ P.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 := by
    intro sa member bad
    rcases pShapes sa member with two | three | single | pair
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
        (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
        (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour single)
        (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1)
    · exact bad.2 pair
  have prefixNo44 : P.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0 := by
    rw [List.countP_eq_zero]
    intro sa member
    simp only [decide_eq_true_eq]
    intro bad
    rcases pShapes sa member with two | three | single | pair
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour single)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsPairOfDegree (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair.1)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)
  have no44 : T.fortyFourCount = 0 := by
    change (P.steps ++ Q.steps).countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_append, prefixNo44, Nat.zero_add]
    exact qNo44
  have goodB : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      sa.2 ⊆ W.lower ∧ M.IsGoodPiece sa.1 sa.2 D := by
    intro sa member shape
    rcases List.mem_append.mp member with earlier | later
    · exact False.elim (prefixNotB sa earlier shape)
    · exact qGoodB sa later shape
  have costReal : (T.fourCount : ℝ) = (P.fourCount : ℝ) + (Q.fourCount : ℝ) := by exact_mod_cast four
  have goodReal : (Q.goodCount D : ℝ) ≤ (T.goodCount D : ℝ) := Nat.cast_le.mpr gain
  have equation : proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 := by
    unfold proposition1217Equation1226 proposition1217Gain
    rcases branch with ⟨_large, terminalGain, terminalCost⟩ | ⟨_small, _pairGain, terminalGain, terminalCost⟩
    · have totalGain := terminalGain.trans goodReal
      have totalFour : (T.fourCount : ℝ) ≤ (earlier + 3 * cThree⁻¹ + 20 * cFive⁻¹) * rho3 := by nlinarith
      have weightedGain := mul_le_mul_of_nonneg_left totalGain (div_nonneg (upsilon_pos d).le (by norm_num : (0 : ℝ) ≤ 2))
      have weightedFour := mul_le_mul_of_nonneg_left totalFour (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      have weightedHierarchy := mul_le_mul_of_nonneg_right hierarchy rhoNonneg
      nlinarith
    · have totalFour : (T.fourCount : ℝ) ≤
          (earlier + 2 * cThree⁻¹ + 20 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho3 := by nlinarith
      exact original_small_arithmetic_with_prefix d rhoNonneg cThreeNonneg totalFour
        (terminalGain.trans goodReal) hierarchy
  exact ⟨Q, T, qStart, pStart, rfl, four, no44, goodB, equation,
    T, pStart, no44, fun sa member shape => (goodB sa member shape).2, equation⟩

end Boltzmann.Molecule.RawIncidence
