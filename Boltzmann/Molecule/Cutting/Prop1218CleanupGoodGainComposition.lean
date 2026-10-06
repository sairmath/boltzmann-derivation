module

public import Boltzmann.Molecule.Cutting.Prop1217Proof

/-!
# Append the same zero-Four cleanup to a tally with good 33B pieces

The actual cleanup uses only Two, Three and 33A pieces. Its zero Four cost
and nonnegative good count preserve the following tally's gain under the
same physical D. The literal append preserves goodness of every 33B
piece and has no 44 piece.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Append the supplied cleanup and supplied complete tally, preserving
(12.26) with the same D and adding no exceptional shape or Four cost. -/
theorem p1218_zeroFour_cleanup_append_good
    (R : M.proposition1217Run) (four : R.fourCount = 0)
    (shapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    (T : M.proposition1217Tally) (middle : T.start = R.remaining)
    (no44 : T.fortyFourCount = 0)
    {d : ℕ} (D : M.SplittingData d)
    (goodB : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D)
    {cFour rho : ℝ}
    (gain : proposition1217Equation1226 d (T.goodCount D) T.fourCount cFour rho) :
    let P := R.appendTally T middle
    P.start = R.start ∧ P.steps = R.steps ++ T.steps ∧ P.fourCount = T.fourCount ∧
      P.fortyFourCount = 0 ∧
      (∀ sa ∈ P.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1226 d (P.goodCount D) P.fourCount cFour rho := by
  intro P
  have prefixShapes : ∀ sa ∈ R.steps,
      ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
    intro sa member
    rcases shapes sa member with two | three | pair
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
    · exact ⟨fun bad => bad.2 pair, fun bad => M.false_of_pieceIsPairOfDegree
        (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair.1)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)⟩
  have exactFour : P.fourCount = T.fourCount := by
    rw [proposition1217_appendTally_fourCount, four, Nat.zero_add]
  have allGoodB : ∀ sa ∈ P.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D := by
    intro sa member shape
    rcases List.mem_append.mp member with earlier | later
    · exact False.elim ((prefixShapes sa earlier).1 shape)
    · exact goodB sa later shape
  refine ⟨rfl, rfl, exactFour,
    q1217_appendTally_fortyFourCount_eq_zero R T middle (fun sa member => (prefixShapes sa member).2) no44,
    allGoodB, ?_⟩
  have count : T.goodCount D ≤ P.goodCount D := by
    rw [proposition1217_appendTally_goodCount]
    exact Nat.le_add_left _ _
  have countReal : (T.goodCount D : ℝ) ≤ P.goodCount D := Nat.cast_le.mpr count
  have positive := upsilon_pos d
  have weighted := mul_le_mul_of_nonneg_left countReal (show 0 ≤ upsilon d / 2 by positivity)
  unfold proposition1217Equation1226 proposition1217Gain at gain ⊢
  rw [exactFour]
  linarith

end Boltzmann.Molecule.RawIncidence
