module

public import Boltzmann.Molecule.Cutting.Prop1218MainudGoodCount

/-!
# An explicitly alternative proof of (12.26) for the native Stage 6 input

The actual MAINUD execution satisfies the independently proved weaker
six-and-two crossing bound. Under the printed small-X1 threshold and
Stage 4 source bounds, that estimate already implies (12.26) with the
same explicit scalar hierarchy used by the original Stage 5 theorem.
No selection rule, branch threshold or constant is changed.

This supplies an alternative route to the final native-input inequality.
It does not prove original Proposition 13.13 or its printed intermediate
(13.23), and does not assemble the earlier physical Stage 4 cuttings back
into a tally on their original input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem dimension_upsilon_bound (d : ℕ) : (d : ℝ) * upsilon d ≤ 1 := by
  have power : (d : ℝ) ≤ (3 : ℝ) ^ (d + 1) := by
    induction d with
    | zero => norm_num
    | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        have one : (1 : ℝ) ≤ (3 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
        nlinarith
  rw [upsilon_eq]
  exact (mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (d + 1))).mpr (by simpa using power)

private theorem alternative_arithmetic
    (d : ℕ) {rho cThree cFour cFive G F H X K : ℝ}
    (rhoNonneg : 0 ≤ rho) (cThreeNonneg : 0 ≤ cThree⁻¹)
    (fourBound : F ≤ H + X)
    (crossings : rho / 7 ≤ K) (weakBound : K ≤ 6 * G + 2 * (H + X))
    (fullBound : H ≤ 10 * cFive⁻¹ * rho)
    (small : X ≤ upsilon d ^ 2 / 1000000 * rho)
    (stageFourConstants : 20 * cFive⁻¹ * rho ≤ rho / 42)
    (constants : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
      (d : ℝ) * (cThree⁻¹ + 10 * cFive⁻¹)) :
    cFour⁻¹ * rho ≤ upsilon d / 2 * G - (d : ℝ) * F := by
  have positive := (upsilon_pos d).le
  have smallU := (upsilon_lt_one d).le
  have uSquared : upsilon d ^ 2 ≤ 1 := by nlinarith
  have uCubed : upsilon d ^ 3 ≤ upsilon d := by nlinarith
  have dimension := dimension_upsilon_bound d
  have dimensionSquared : (d : ℝ) * upsilon d ^ 2 ≤ upsilon d := by
    nlinarith [mul_le_mul_of_nonneg_right dimension positive]
  have scaleCube := mul_le_mul_of_nonneg_right uCubed rhoNonneg
  have scaleDimension := mul_le_mul_of_nonneg_right dimensionSquared rhoNonneg
  have fullSmall : H ≤ rho / 84 := by linarith
  have marks : H + X ≤ rho / 84 + upsilon d ^ 2 / 1000000 * rho := by linarith
  have weightedMarks := mul_le_mul_of_nonneg_left marks positive
  have gainBase : rho / 7 ≤ 6 * G + 2 * (H + X) := crossings.trans weakBound
  have weightedGain := mul_le_mul_of_nonneg_left gainBase positive
  have four : F ≤ 10 * cFive⁻¹ * rho + upsilon d ^ 2 / 1000000 * rho := by linarith
  have weightedFour := mul_le_mul_of_nonneg_left four (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hierarchy := mul_le_mul_of_nonneg_right constants rhoNonneg
  have lowerNonneg : 0 ≤ (d : ℝ) * cThree⁻¹ * rho :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) cThreeNonneg) rhoNonneg
  have positiveScale : 0 ≤ upsilon d * rho := mul_nonneg positive rhoNonneg
  nlinarith

/-- For a native Stage 6 input, the actual complete MAINUD tally gives
(12.26) by the independently proved weaker estimate under the original
branch threshold and the already used Stage 5 scalar hierarchy. This is
an alternative proof, not a claim that original (13.13) or (13.23) holds. -/
theorem p1218_stageSix_alternative_equation1226
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (none : M.proposition1218SourceUpperTwoConnections U = ∅)
    (proper : M.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    (connected : ∀ c : M.BondComponent U.lower,
      (∀ a ∈ M.componentOfClass U.lower c, M.degreeIn U.state a = 4) →
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty)
    {d : ℕ} (D : M.SplittingData d)
    (noWeak : M.definition1216WeakDegeneracyCount D U.lower = 0)
    (reductionOne : ∀ S : Finset M.Atom, S ⊆ U.state →
      ∀ A : Finset M.Atom, A ⊆ S → M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D)
    {rho3 cThree cFour cFive : ℝ} (rhoNonneg : 0 ≤ rho3)
    (cThreeNonneg : 0 ≤ cThree⁻¹)
    (crossings : rho3 / 7 ≤ ((M.proposition1218GoodUDConnections U).card : ℝ))
    (upperFull : (M.proposition1217FullComponentNumber U : ℝ) ≤ 10 * cFive⁻¹ * rho3)
    (small : (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) ≤
      upsilon d ^ 2 / 1000000 * rho3)
    (stageFourConstants : 20 * cFive⁻¹ * rho3 ≤ rho3 / 42)
    (constants : cFour⁻¹ ≤ upsilon d / 2 * (upsilon d ^ 2 / 10000000) -
      (d : ℝ) * (cThree⁻¹ + 10 * cFive⁻¹)) :
    ∃ (P : M.proposition1217Run) (L T : M.proposition1217Tally)
      (anchors : List (Finset M.Atom × M.Atom)),
      P.start = U.state ∧
      M.proposition1218MainudUpperTrace hbond U U P.steps P.remaining anchors ∧
      P.remaining ⊆ U.lower ∧ U.upper ∩ P.remaining = ∅ ∧
      M.proposition1218StageThreeOvProper hbond P.remaining P.remaining ∧
      L.start = P.remaining ∧ M.proposition1218MainudLowerTrace hbond P.remaining L.steps ∧
      (∀ sa ∈ L.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      L.fourCount = 0 ∧ T.start = U.state ∧
      T.steps = P.steps ++ L.steps ∧ T.steps.take P.steps.length = P.steps ∧
      (∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
      T.fourCount = P.fourCount ∧
      T.fourCount ≤ (M.proposition1217FullComponentNumber U +
        M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U)) ∧
      T.fortyFourCount = 0 ∧
      U.lower.card ≤ P.remaining.card +
        3 * P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          (M.proposition1217FullComponentNumber U +
        M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U)) ∧
      (M.proposition1218StageTwoDegreeThree P.remaining P.remaining).card =
        (M.proposition1218StageTwoLowerComponents P.remaining P.remaining).card +
          L.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ∧
      (M.proposition1218StageTwoZ0 P.remaining P.remaining).card ≤
        2 * L.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ∧
      (M.proposition1218GoodUDConnections U).card ≤
        2 * L.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
        6 * P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
        2 * (M.proposition1217FullComponentNumber U +
          M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U)) ∧
      (M.proposition1218GoodUDConnections U).card ≤
        6 * T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
        2 * (M.proposition1217FullComponentNumber U +
          M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U)) ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower) ∧
      (∀ (d : ℕ) (D : M.SplittingData d), M.definition1216WeakDegeneracyCount D U.lower = 0 →
        ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThree sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ≤ T.goodCount D ∧
      (M.proposition1218GoodUDConnections U).card ≤ 6 * T.goodCount D +
        2 * (M.proposition1217FullComponentNumber U +
          M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U)) ∧
      (T.fourCount : ℝ) ≤ (10 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho3 ∧
      proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 ∧
      M.proposition1217Prop1218Conclusion D U cFour rho3 := by
  classical
  obtain ⟨P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, tStart, steps, actualPrefix, shapes, four, budget, no44, cost,
    naturalBalance, twoMarks, splitBound, totalBound, classified, good,
    allGood, pairCount, goodBound⟩ :=
    p1218_mainud_complete_good_crossing_bound path acyclic regular noTwo top bottom U
      noReverse none proper noTop connected D noWeak reductionOne
  have fourReal : (T.fourCount : ℝ) ≤ (M.proposition1217FullComponentNumber U : ℝ) +
      (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) := by
    exact_mod_cast budget
  have crossingReal : ((M.proposition1218GoodUDConnections U).card : ℝ) ≤ 6 * (T.goodCount D : ℝ) +
      2 * ((M.proposition1217FullComponentNumber U : ℝ) +
        (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ)) := by
    exact_mod_cast goodBound
  have fourBound : (T.fourCount : ℝ) ≤ (10 * cFive⁻¹ + upsilon d ^ 2 / 1000000) * rho3 := by
    nlinarith
  have equation : proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho3 :=
    alternative_arithmetic d rhoNonneg cThreeNonneg fourReal crossings crossingReal upperFull small
      stageFourConstants constants
  exact ⟨P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, tStart, steps, actualPrefix, shapes, four, budget, no44, cost,
    naturalBalance, twoMarks, splitBound, totalBound, classified, good,
    allGood, pairCount, goodBound, fourBound, equation,
    T, tStart, no44, good d D noWeak, equation⟩

end Boltzmann.Molecule.RawIncidence
