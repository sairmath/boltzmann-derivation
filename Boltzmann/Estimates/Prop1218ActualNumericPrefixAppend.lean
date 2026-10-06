module

public import Boltzmann.Molecule.Cutting.Prop1217Proof

/-!
# Append the same actual Four-charged inner prefix

The actual inner prefix has only Two, Three, Four and 33A pieces. Append
the selected original-D tail literally and retain its full good count,
exact additive Four cost and good 33B pieces. Its proven 20 C5^-1 rho cost
is paid explicitly in the resulting gain; it is never treated as zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Literal concatenation preserves the physical tail's good count and
pays the actual prefix's Four budget in the same-D gain. -/
theorem q1218_actual_numeric_prefix_append
    {M : RawIncidence} (R : M.proposition1217Run)
    (shapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    (T : M.proposition1217Tally) (middle : T.start = R.remaining)
    (no44 : T.fortyFourCount = 0) {d : ℕ} (D : M.SplittingData d)
    (goodB : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D)
    {cFour cFive rho : ℝ}
    (cost : (R.fourCount : ℝ) ≤ 20 * cFive⁻¹ * rho)
    (gain : proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho) :
    let P := R.appendTally T middle
    P.start = R.start ∧ P.steps = R.steps ++ T.steps ∧
      P.fourCount = R.fourCount + T.fourCount ∧
      (P.fourCount : ℝ) ≤ (T.fourCount : ℝ) + 20 * cFive⁻¹ * rho ∧
      T.goodCount D ≤ P.goodCount D ∧ P.fortyFourCount = 0 ∧
      (∀ sa ∈ P.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      (cFour⁻¹ - (d : ℝ) * (20 * cFive⁻¹)) * rho ≤
        proposition1217Gain d (P.goodCount D) P.fourCount := by
  intro P
  have prefixShapes : ∀ sa ∈ R.steps,
      ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
    intro sa member
    rcases shapes sa member with two | three | four | pair
    · constructor
      · intro bad
        exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
          (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1)
      · intro bad
        exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
          (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · constructor
      · intro bad
        exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
          (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1)
      · intro bad
        exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
          (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · constructor
      · intro bad
        exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four)
          (M.pieceIsPairOfDegree_of_pieceIsThirtyThree bad.1)
      · intro bad
        exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four)
          (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact ⟨fun bad => bad.2 pair, fun bad => M.false_of_pieceIsPairOfDegree
        (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair.1)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)⟩
  have four : P.fourCount = R.fourCount + T.fourCount :=
    proposition1217_appendTally_fourCount R T middle
  have count : T.goodCount D ≤ P.goodCount D := by
    rw [proposition1217_appendTally_goodCount]
    exact Nat.le_add_left _ _
  have numericFour : (P.fourCount : ℝ) ≤ (T.fourCount : ℝ) + 20 * cFive⁻¹ * rho := by
    rw [four, Nat.cast_add]
    linarith
  refine ⟨rfl, rfl, four, numericFour, count,
    q1217_appendTally_fortyFourCount_eq_zero R T middle
      (fun sa member => (prefixShapes sa member).2) no44,
    q1217_appendTally_thirtyThreeB_good R T middle
      (fun sa member shape => False.elim ((prefixShapes sa member).1 shape)) goodB, ?_⟩
  have positive := upsilon_pos d
  have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count)
    (show 0 ≤ upsilon d / 2 by positivity)
  have weightedCost := mul_le_mul_of_nonneg_left numericFour (Nat.cast_nonneg d)
  unfold proposition1217Equation1226 proposition1217Gain at gain
  unfold proposition1217Gain
  nlinarith

end Boltzmann.HardSphere
