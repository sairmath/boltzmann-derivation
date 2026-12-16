module

public import Boltzmann.Molecule.Cutting.Prop1218LowerFinish
public import Boltzmann.Molecule.Cutting.Prop1218LowerGoodThirtyThreeB

/-!
# The same complete lower tally with its original physical goodness

Invoke the proper-lower producer once. Zero weak degeneracies on its
original carrier imply Definition 9.4 goodness of every actual 33B output
under the same splitting data D. The original trace, complete tally and
Four budget are retained; 44 outputs are excluded by the actual shapes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem count_good {d : ℕ} (D : M.SplittingData d)
    (steps : List (Finset M.Atom × Finset M.Atom))
    (good : ∀ sa ∈ steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) :
    steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) ≤
      steps.countP (fun sa => decide (M.IsGoodPiece sa.1 sa.2 D)) := by
  induction steps with
  | nil => simp
  | cons sa rest ih =>
      have tail := ih (fun sb member => good sb (List.mem_cons_of_mem sa member))
      simp only [List.countP_cons]
      by_cases shape : M.PieceIsThirtyThreeB sa.1 sa.2
      · have head := good sa (List.mem_cons_self) shape
        simp only [shape, head, decide_true, ite_true]
        omega
      · simp only [shape, decide_false, Bool.false_eq_true, ite_false]
        split <;> omega

/-- Original proper source and zero weak degeneracies construct one complete
lower tally with actual 33B goodness under the same physical D. -/
theorem p1218_lower_finish_sameD
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom}
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {d : ℕ} (D : M.SplittingData d)
    (noWeak : M.definition1216WeakDegeneracyCount D S = 0) :
    ∃ T : M.proposition1217Tally, T.start = S ∧
      M.proposition1218LowerFinishTrace hbond S T.steps ∧
      (∀ sa ∈ T.steps, M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨
        M.PieceIsThirtyThree sa.1 sa.2) ∧
      T.fourCount ≤ (M.p1218_fullLowerComponents S S).card ∧
      T.fourCount ≤ Nat.card {c : M.BondComponent S //
        M.r106IsFullIn S (M.componentOfClass S c)} ∧
      (∀ sa ∈ T.steps, ∀ q ∈ sa.1, M.degreeIn sa.1 q = 3 ∨ M.degreeIn sa.1 q = 4) ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      T.thirtyThreeBCount ≤ T.goodCount D ∧ T.fortyFourCount = 0 := by
  classical
  obtain ⟨T, start, trace, shapes, budget, degrees⟩ :=
    p1218_lower_finish_exists path acyclic regular noTwo top bottom hbond proper
  have good : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D := by
    intro sa entry shape
    have state := proposition1217_state_subset_of_mem T.chain T.piece_subset T.head entry
    rw [start] at state
    exact p1218_lower_thirtyThreeB_isGoodPiece path acyclic regular noTwo top D noWeak
      ((T.piece_subset sa entry).trans state) shape
  refine ⟨T, start, trace, shapes, budget,
    budget.trans (p1218_fullLowerComponents_card_le_ambient path top bottom S S),
    degrees, good, count_good D T.steps good, ?_⟩
  change T.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
  rw [List.countP_eq_zero]
  intro sa entry
  simp only [decide_eq_true_eq]
  intro bad
  rcases shapes sa entry with three | four | pair
  · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
      (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
  · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four)
      (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
  · exact M.false_of_pieceIsPairOfDegree (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair)
      (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)

end Boltzmann.Molecule.RawIncidence
