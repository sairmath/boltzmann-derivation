module

public import Boltzmann.Molecule.Cutting.Prop1218MainudPotentialTrace

/-!
# The same complete MAINUD tally carries its exact original lower potential

Consume the existing complete producer once. Its actual lower trace
identifies the actual entry degree-three-minus-component quantity with the
33 count of that same lower tally. The proved component arithmetic also
bounds the entry atoms in two-mark components by twice that same count.
All original Four, 44, literal execution and prescribed-D facts remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The one complete actual MAINUD execution has both its original
component budgets and its exact lower-phase potential identity, with
same-L two-mark gain. The original good-UD loss and association needed
for the final 33 inequality are not assumed or claimed. -/
theorem p1218_mainud_complete_lower_potential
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
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower) ∧
      ∀ (d : ℕ) (D : M.SplittingData d), M.definition1216WeakDegeneracyCount D U.lower = 0 →
        ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D := by
  classical
  obtain ⟨P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, tStart, steps, actualPrefix, shapes, four, budget, no44, cost,
    classified, good⟩ := p1218_mainud_complete_component_bounds path acyclic regular noTwo top bottom U
      noReverse none proper noTop connected
  have potential := p1218_mainud_lowerTrace_potential_eq_thirtyThree path acyclic regular noTwo lTrace
  have naturalBalance : (M.proposition1218StageTwoDegreeThree P.remaining P.remaining).card =
      (M.proposition1218StageTwoLowerComponents P.remaining P.remaining).card +
        L.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) := by
    unfold proposition1218MainudLowerPotential at potential
    omega
  have twoMarks := p1218_mainud_two_mark_card_le_twice_excess path regular top bottom connected pLower pProper
  refine ⟨P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, tStart, steps, actualPrefix, shapes, four, budget, no44, cost,
    naturalBalance, ?_, classified, good⟩
  omega

end Boltzmann.Molecule.RawIncidence
