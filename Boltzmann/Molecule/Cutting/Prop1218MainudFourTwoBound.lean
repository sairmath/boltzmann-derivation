module

public import Boltzmann.Molecule.Cutting.Prop1218MainudUpperTraceCrossings

/-!
# Four-and-two crossing bound on the same complete MAINUD execution

The actual pair/triple, local-cycle, focus and recorded-anchor charges
replace the old independent per-atom loss bound. Consume the complete
producer once, retaining exactly its P/L/T, potential and classifications.
The result is four actual 33 pieces' units plus twice the original
component budget; the general original five/one scope remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The same complete actual MAINUD execution satisfies the sharper
four-and-two crossing bound, with every original trace and budget retained. -/
theorem p1218_mainud_complete_four_two_crossing_bound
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
      ∀ (d : ℕ) (D : M.SplittingData d), M.definition1216WeakDegeneracyCount D U.lower = 0 →
        ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → M.IsGoodPiece sa.1 sa.2 D := by
  classical
  obtain ⟨P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, tStart, steps, actualPrefix, shapes, four, budget, no44, cost,
    naturalBalance, twoMarks, classified, good⟩ :=
    p1218_mainud_complete_lower_potential path acyclic regular noTwo top bottom U
      noReverse none proper noTop connected
  have originalDegrees : ∀ a ∈ U.lower, 3 ≤ M.degreeIn U.state a := by
    intro a member
    have degrees := proper.2.1 a member
    omega
  have retainedCount := p1218_mainud_goodUD_card_le_two_marks_add_lost path regular top bottom
    noReverse originalDegrees pLower pProper
  let E := M.proposition1218GoodUDConnections U
  have connections : ∀ e ∈ E, M.proposition1217IsUDConnection U e :=
    fun _ member => (Finset.mem_filter.mp member).2.1
  have affected := p1218_mainud_upperTrace_crossing_charge path acyclic regular noTwo top bottom
    noReverse (Finset.Subset.refl U.upper) (Finset.Subset.refl U.lower) connections pTrace
  have anchorsBound := p1218_mainud_anchor_count_le_original_components path acyclic regular noTwo
    top bottom noReverse none noTop pTrace
  have cover : M.proposition1218MainudLostLowerCrossings U P.remaining ⊆
      (U.lower \ P.remaining).biUnion (M.proposition1218UDConnectionsThrough E) := by
    intro e member
    obtain ⟨good, lost⟩ := Finset.mem_filter.mp member
    by_contra absent
    apply lost
    intro a original
    by_contra missing
    exact absent (Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp original).2, missing⟩,
        Finset.mem_filter.mpr ⟨good, (Finset.mem_inter.mp original).1⟩⟩)
  have lostCount := (Finset.card_le_card cover).trans affected
  have combined : T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) =
      P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) +
      L.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) := by
    rw [steps, List.countP_append]
  refine ⟨P, L, T, anchors, pStart, pTrace, pLower, pEmpty, pProper, lStart, lTrace,
    lShapes, lFour, tStart, steps, actualPrefix, shapes, four, budget, no44, cost,
    naturalBalance, twoMarks, ?_, ?_, classified, good⟩ <;> omega

end Boltzmann.Molecule.RawIncidence
