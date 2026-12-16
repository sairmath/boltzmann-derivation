module

public import Boltzmann.Molecule.Cutting.Prop1218MainudUpperClassification
public import Boltzmann.Molecule.Cutting.Prop1218LowerFinishGood

/-!
# Complete actual MAINUD: original 33B location and goodness under the same D

Consume the complete actual producer once. The literal upper trace and
lower finish identify every 33B piece inside the original lower carrier.
The already proved zero-weak-source theorem then makes these very same
pieces good for any prescribed original splitting data satisfying it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The complete MAINUD producer's same tally has every 33B in original
lower. With zero original lower weak degeneracies, those actual pieces
are good under the prescribed physical splitting data. Its original
execution, anchor count, upper loss bound and zero-44 conclusion persist. -/
theorem p1218_mainud_complete_classified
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
          anchors.countP (fun sa => decide (M.degreeIn sa.1 sa.2 = 4)) ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower) ∧
      ∀ (d : ℕ) (D : M.SplittingData d), M.definition1216WeakDegeneracyCount D U.lower = 0 →
        ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D := by
  classical
  obtain ⟨P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, tStart, steps, actualPrefix, shapes, four, budget, no44, cost⟩ :=
    p1218_mainud_complete_exists path acyclic regular noTwo top bottom U
      noReverse none proper noTop connected
  have upperClass := p1218_mainud_upperTrace_thirtyThreeB_lower path acyclic regular noTwo top bottom
    noReverse pTrace (Finset.Subset.refl U.state) (Finset.Subset.refl U.upper)
    (Finset.Subset.refl U.lower) noTop
  have classified : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower := by
    intro sa member shape
    rw [steps] at member
    rcases List.mem_append.mp member with first | last
    · exact upperClass sa first shape
    · have state : sa.1 ⊆ P.remaining := lStart ▸
        proposition1217_state_subset_of_mem L.chain L.piece_subset L.head last
      exact (L.piece_subset sa last).trans (state.trans pLower)
  refine ⟨P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, tStart, steps, actualPrefix, shapes, four, budget, no44, cost, classified, ?_⟩
  intro d D noWeak sa member shape
  exact p1218_lower_thirtyThreeB_isGoodPiece path acyclic regular noTwo top D noWeak
    (classified sa member shape) shape

end Boltzmann.Molecule.RawIncidence
