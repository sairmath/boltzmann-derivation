module

public import Boltzmann.Molecule.Cutting.Prop1218ActualOption1CompleteGain

/-!
# Whole-molecule (12.11) after the actual Option 1 source completion

Use the actual source theorem to construct the UD completion; no universal
Proposition 12.18 obligation or final gain is an input. Append it to the
supplied chronological whole-molecule prefix, paying the printed Option 1
Four budget and density/constants convention. This consumer retains the
prefix's structural and budget hypotheses pending its actual producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

/-- The actual source completion and a compatible original prefix give a
complete whole-molecule cutting satisfying (12.11) under the same D. -/
theorem p1218_actualOption1_prefix_equation1211
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments) (full : data.incidence.IsFull)
    {C : data.incidence.Opt1Setup} (geometry : data.incidence.Opt1Geometry C)
    {st : Opt1State data.incidence} (reaches : data.incidence.Opt1Reaches C (opt1Start C) st)
    (finished : st.stage = .finished)
    (U : data.incidence.proposition1217UD)
    (state : U.state = st.remaining) (upper : U.upper = C.upSet st.remaining)
    (lower : U.lower = C.downSet st.remaining)
    {rho cTwo cThree cFour cFive : ℝ}
    (threePower : cThree = cTwo ^ 100) (fourPower : cFour = cThree ^ 100)
    (fivePower : cFive = cFour ^ 100)
    (reduction : data.incidence.proposition1217ReductionTwo C.hbond U rho cFive)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (reductionOne : ∀ V : Finset data.incidence.Atom, V ⊆ U.state →
      ∀ A : Finset data.incidence.Atom, A ⊆ V →
        data.incidence.PieceIsThirtyThreeA V A → data.incidence.IsGoodPiece V A D)
    (rhoNonnegative : 0 ≤ rho)
    (alternative : data.incidence.proposition1217RemainingAlternative D U.lower
      (data.incidence.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp)
      cTwo cThree rho)
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ 2 / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo)
    (P : data.incidence.proposition1217Run)
    (pStart : P.start = data.incidence.atomFinset) (pEnd : P.remaining = U.state)
    (pShapes : ∀ sa ∈ P.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨
      data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
        data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    (prefixCost : (P.fourCount : ℝ) ≤ 100 * cFive⁻¹ * rho)
    {rhoOriginal cEight cEleven : ℝ} (density : cEight⁻¹ * rhoOriginal ≤ rho)
    (net : 0 ≤ cFour⁻¹ - (d : ℝ) * (100 * cFive⁻¹))
    (constants : cEleven⁻¹ * rhoOriginal ≤
      (cFour⁻¹ - (d : ℝ) * (100 * cFive⁻¹)) * (cEight⁻¹ * rhoOriginal)) :
    ∃ Q T : data.incidence.proposition1217Tally,
      Q.start = U.state ∧ T.start = data.incidence.atomFinset ∧
      T.steps = P.steps ++ Q.steps ∧ T.fourCount = P.fourCount + Q.fourCount ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsElementary sa.1 sa.2) ∧
      (∀ a : data.incidence.Atom, ∃ sa ∈ T.steps, a ∈ sa.2) ∧
      (T.steps.Pairwise fun s t => Disjoint s.2 t.2) ∧ T.steps.Nodup ∧
      T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
      proposition1217Equation1226 d (Q.goodCount D) Q.fourCount cFour rho ∧
      proposition1217Equation1211 d (T.goodCount D) T.fourCount cEleven rhoOriginal := by
  let M := data.incidence
  obtain ⟨_cleanup, _terminal, Q, _cleanupStart, _cleanupFour, _terminalStart,
    qStart, _steps, _four, qNo44, qGoodB, equation, _conclusion⟩ :=
    p1218_actualOption1_complete_original_gain data wf regular noTwo full geometry reaches finished
      U state upper lower threePower fourPower fivePower reduction D reductionOne rhoNonnegative alternative large
  have middle : Q.start = P.remaining := qStart.trans pEnd.symm
  let T := P.appendTally Q middle
  have prefixShapes : ∀ sa ∈ P.steps,
      ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
    intro sa member
    rcases pShapes sa member with two | three | four | pair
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
  have tStart : T.start = M.atomFinset := pStart
  have four : T.fourCount = P.fourCount + Q.fourCount :=
    proposition1217_appendTally_fourCount P Q middle
  have gain : Q.goodCount D ≤ T.goodCount D := by
    rw [proposition1217_appendTally_goodCount]
    exact Nat.le_add_left _ _
  have cost : (T.fourCount : ℝ) ≤ (P.fourCount : ℝ) + (Q.fourCount : ℝ) := by
    exact_mod_cast four.le
  refine ⟨Q, T, qStart, tStart, rfl, four, T.elementary, ?_,
    q1217_run_pairwise_disjoint T.toproposition1217Run,
    proposition1217Run.steps_nodup T.toproposition1217Run,
    q1217_appendTally_fortyFourCount_eq_zero P Q middle
      (fun sa member => (prefixShapes sa member).2) qNo44,
    q1217_appendTally_thirtyThreeB_good P Q middle
      (fun sa member shape => False.elim ((prefixShapes sa member).1 shape)) qGoodB,
    equation, proposition1217_equation1211_of_equation1226 gain cost prefixCost equation density net constants⟩
  intro a
  apply q1217_exists_step_of_mem T
  rw [tStart, atomFinset]
  exact Finset.mem_univ a

end Boltzmann.Molecule.RawIncidence
