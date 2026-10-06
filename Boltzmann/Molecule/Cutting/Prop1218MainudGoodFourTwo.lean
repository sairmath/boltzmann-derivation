module

public import Boltzmann.Molecule.Cutting.Prop1218MainudFourTwoBound

/-!
# The same complete MAINUD tally counts every actual 33 as good

Use original Reduction 1 for 33A and the already proved original-lower
classification with prescribed-D zero weak degeneracy for 33B. Consume
one complete producer and preserve the same P, L, T and all their trace
and potential facts. The resulting crossing bound keeps its separately
proved sharper coefficients four and two.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Under original Reduction 1, every 33 of this same complete MAINUD
execution is good for the prescribed D. The inherited crossing bound
retains the exceptional factor two; general original Proposition 13.13 is not asserted. -/
theorem p1218_mainud_complete_good_four_two_bound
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
      ∀ A : Finset M.Atom, A ⊆ S → M.PieceIsThirtyThreeA S A → M.IsGoodPiece S A D) :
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
        4 * P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
        2 * (M.proposition1217FullComponentNumber U +
          M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U)) ∧
      (M.proposition1218GoodUDConnections U).card ≤
        4 * T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
        2 * (M.proposition1217FullComponentNumber U +
          M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U)) ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower) ∧
      (∀ (d : ℕ) (D : M.SplittingData d), M.definition1216WeakDegeneracyCount D U.lower = 0 →
        ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThree sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D) ∧
      T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ≤ T.goodCount D ∧
      (M.proposition1218GoodUDConnections U).card ≤ 4 * T.goodCount D +
        2 * (M.proposition1217FullComponentNumber U +
          M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U)) := by
  classical
  obtain ⟨P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, tStart, steps, actualPrefix, shapes, four, budget, no44, cost,
    naturalBalance, twoMarks, splitBound, totalBound, classified, good⟩ :=
    p1218_mainud_complete_four_two_crossing_bound path acyclic regular noTwo top bottom U
      noReverse none proper noTop connected
  have allGood : ∀ sa ∈ T.steps, M.PieceIsThirtyThree sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D := by
    intro sa member shape
    by_cases typeA : M.PieceIsThirtyThreeA sa.1 sa.2
    · have current : sa.1 ⊆ U.state := tStart ▸
        proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
      exact reductionOne sa.1 current sa.2 (T.piece_subset sa member) typeA
    · exact good d D noWeak sa member ⟨shape, typeA⟩
  have pairCount : T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ≤ T.goodCount D := by
    apply List.countP_mono_left
    intro sa member shape
    exact decide_eq_true (allGood sa member (of_decide_eq_true shape))
  refine ⟨P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, tStart, steps, actualPrefix, shapes, four, budget, no44, cost,
    naturalBalance, twoMarks, splitBound, totalBound, classified, good, allGood, pairCount, ?_⟩
  omega

end Boltzmann.Molecule.RawIncidence
