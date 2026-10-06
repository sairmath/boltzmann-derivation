module

public import Boltzmann.Molecule.Cutting.Prop1218MainudLowerFinish

/-!
# One complete original MAINUD tally from its source geometry

The actual upper loop (1)--(7) is followed once by the genuine lower
finish (8), using the same original molecule and chronological cut list.
The complete tally has no 44 piece and its Four count is charged to the
real degree-four anchor choices of this execution. The original component
bound and good-UD lower count are separate Proposition 13.13 arguments.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Definition 13.12's geometric inputs produce the complete original
MAINUD execution, including its literal upper and lower traces. The
terminal lower state and the final tally are both constructed, and the
same tally's actual counts retain the upper anchor charge. -/
theorem p1218_mainud_complete_exists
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
      (M.udIntactBondsBetween hbond U.state (M.componentOfClass U.lower c) U.upper).Nonempty) :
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
      T.fourCount ≤ anchors.countP (fun sa => decide (M.degreeIn sa.1 sa.2 = 4)) ∧
      T.fortyFourCount = 0 ∧
      U.lower.card ≤ P.remaining.card +
        3 * P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
          anchors.countP (fun sa => decide (M.degreeIn sa.1 sa.2 = 4)) := by
  classical
  obtain ⟨P, anchors, pStart, pTrace, pSubset, pEmpty, pProper, pShapes, pFour, pCost⟩ :=
    p1218_mainud_upper_loop_exists path acyclic regular noTwo top bottom
      (Finset.Subset.refl U.state) (Finset.Subset.refl U.upper) (Finset.Subset.refl U.lower)
      noReverse none proper noTop
  have lower : P.remaining ⊆ U.lower := by
    intro a alive
    have parts : a ∈ U.upper ∪ U.lower := U.union_eq.symm ▸ pSubset alive
    rcases Finset.mem_union.mp parts with inUpper | inLower
    · have impossible := Finset.mem_inter.mpr ⟨inUpper, alive⟩
      rw [pEmpty] at impossible
      exact False.elim (Finset.notMem_empty a impossible)
    · exact inLower
  have lowerEq : U.lower ∩ P.remaining = P.remaining := Finset.inter_eq_right.mpr lower
  rw [lowerEq] at pProper pCost
  obtain ⟨L, lStart, lTrace, lShapes, lFour, _⟩ :=
    p1218_mainud_lower_finish_exists path acyclic regular noTwo top bottom connected lower pProper
  let T := P.appendTally L lStart
  have shapes : ∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    rcases List.mem_append.mp member with first | last
    · exact pShapes sa first
    · exact (lShapes sa last).elim (fun three => Or.inr (Or.inl three))
        (fun pair => Or.inr (Or.inr (Or.inr pair)))
  have four : T.fourCount = P.fourCount := by
    change (P.appendTally L lStart).fourCount = _
    rw [proposition1217_appendTally_fourCount, lFour, Nat.add_zero]
  refine ⟨P, L, T, anchors, pStart, pTrace, lower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, pStart, rfl, ?_, shapes, four, four ▸ pFour, ?_, pCost⟩
  · change (P.steps ++ L.steps).take P.steps.length = P.steps
    exact List.take_left
  · change T.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simp only [decide_eq_true_eq]
    intro bad
    rcases shapes sa member with two | three | single | pair
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour single)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsPairOfDegree (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)

end Boltzmann.Molecule.RawIncidence
