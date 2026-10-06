module

public import Boltzmann.Molecule.Cutting.Prop1218LowerOriginalRun
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveUpperComplete

/-!
# One complete original Stage 5 tally from the actual physical lower cut

Produce the actual native MD tally once and map its exact chronological
list to the original Run P. Produce the upper cleanup, fixed-hull loop and
UP completion once. Their complete upper tally starts exactly where P
ends, so literal concatenation gives a complete original UD tally. The
same D proves every 33B good; its Four budget uses the original two layers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Source Stage 5 geometry constructs one complete original tally, with
its physical MD execution, literal lower prefix, actual upper traces,
original Four budget and the same D for every 33B output. -/
theorem p1218_stageFive_complete_exists
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (forest : data.incidence.IsForestIn hbond U.upper)
    (originalNoTwo : ∀ a ∈ U.upper, data.incidence.degreeIn U.state a ≠ 2)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (noTop : data.incidence.NoCTopFixedEndIn U.state U.upper)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    (noSingleton : ∀ B ⊆ U.upper, data.incidence.r106IsFullIn Finset.univ B → ∀ e : data.incidence.BondEdge,
      data.incidence.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ {e})
    (noIsolated : ∀ B ⊆ U.upper, B.Nonempty →
      data.incidence.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ ∅)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (noWeak : data.incidence.definition1216WeakDegeneracyCount D U.lower = 0) :
    let M := data.incidence
    let free := generalCutOutputData data wf U.lower true
    let native := (generalCutOutputData_wellFormed data wf U.lower true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf U.lower true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let freeD := p1218_actual_output_splittingData data wf U.lower true D
    ∃ (L : free.incidence.proposition1217Tally) (P : M.proposition1217Run)
      (V T : M.proposition1217Tally),
      L.start = Finset.univ ∧ free.incidence.proposition1218LowerFinishTrace native Finset.univ L.steps ∧
      (∀ sa ∈ L.steps, free.incidence.PieceIsThirtyThreeB sa.1 sa.2 → free.incidence.IsGoodPiece sa.1 sa.2 freeD) ∧
      L.thirtyThreeBCount ≤ L.goodCount freeD ∧ L.fortyFourCount = 0 ∧
      P.start = U.state ∧ P.remaining = U.upper ∧
      P.steps = L.steps.map (fun sa => (Finset.univ \ (U.lower \ sa.1.image decode), sa.2.image decode)) ∧
      P.fourCount = L.fourCount ∧
      P.fourCount ≤ Nat.card {c : M.BondComponent U.lower // M.r106IsFullIn U.state (M.componentOfClass U.lower c)} ∧
      V.start = U.upper ∧ V.fourCount ≤ M.proposition1217FullComponentNumber U ∧
      V.thirtyThreeBCount = 0 ∧ V.fortyFourCount = 0 ∧
      T.start = U.state ∧ T.steps = P.steps ++ V.steps ∧ T.steps.take P.steps.length = P.steps ∧
      T.fourCount = P.fourCount + V.fourCount ∧
      T.fourCount ≤ Nat.card {c : M.BondComponent U.lower // M.r106IsFullIn U.state (M.componentOfClass U.lower c)} +
        M.proposition1217FullComponentNumber U ∧
      V.toproposition1217Run.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount ∧
      (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) / 10 ≤
        (T.toproposition1217Run.thirtyThreeACount : ℝ) ∧
      (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower ∧ M.IsGoodPiece sa.1 sa.2 D) ∧
      T.fortyFourCount = 0 ∧ P.goodCount D ≤ T.goodCount D ∧ V.goodCount D ≤ T.goodCount D ∧
      ∃ (cuts : List M.Atom) (R Q E : M.proposition1217Run)
        (upSteps : List (UpState M × Finset M.Atom)) (fin : UpState M) (F : M.proposition1217Tally),
        M.Section15MaintrDegreeTwoRun U.upper U.upper cuts R.remaining ∧ cuts.Nodup ∧
        R.start = U.upper ∧ R.remaining = U.upper \ cuts.toFinset ∧
        R.steps = M.proposition1218DegreeTwoSteps U.upper cuts ∧
        M.proposition1218MainudX0 U = cuts.toFinset.filter (fun a => M.atomKind a = .C) ∧
        M.proposition1218MainudX1 U = R.remaining.filter (fun a => M.atomKind a = .C ∧ M.degreeIn R.remaining a = 3) ∧
        let H := M.proposition1218StageFiveCarrier U R.remaining
        M.proposition1218MainudX1 U ⊆ H ∧ H ⊆ R.remaining ∧
        Q.start = R.remaining ∧ Q.remaining = R.remaining \ H ∧
        M.proposition1218StageFiveLargeTrace R.remaining H R.remaining Q.steps Q.remaining ∧
        E.start = R.start ∧ E.steps = R.steps ++ Q.steps ∧ E.remaining = Q.remaining ∧
        E.fourCount = 0 ∧ E.thirtyThreeACount = Q.thirtyThreeACount ∧
        M.ToyUpRun (⟨Q.remaining, ∅, ∅⟩ : UpState M) upSteps fin ∧ fin.remaining = ∅ ∧
        F.start = Q.remaining ∧ F.steps = M.proposition1218UpCutSteps upSteps ∧
        V.steps = E.steps ++ F.steps ∧ V.steps.take E.steps.length = E.steps ∧
        E.thirtyThreeACount ≤ V.toproposition1217Run.thirtyThreeACount := by
  intro M free native atoms decode freeD
  obtain ⟨L, lStart, lTrace, _lShapes, _lActualBudget, _lBudget, _lNativeBudget,
      _lDegrees, lGood, lCount, lNo44, P, pStart, pEnd, pSteps, pFour,
      pBudget, pShapes, pInside, pGood⟩ :=
    p1218_lower_actual_free_original_run data wf regular noTwo hbond U whole noReverse proper D noWeak
  obtain ⟨cuts, R, rTrace, nodup, rStart, rEnd, rSteps, _rShapes, _rFour, _rNoTop,
    _rNoTwo, x0, x1, _components, _seeds, selected, inside, _ports, _degrees,
    _noTopH, _noTwoH, _componentEq, _twoMarks, _marked, _count, Q, E, qStart, qEnd,
    qTrace, _qCuts, _qNoTop, _qTerminal, _qShapes, _qFour, _qCount, eStart, eSteps,
    eEnd, eFour, _eCount, _lowerBound, _potentialBound, _qGain, eExact, _eGain,
    upSteps, fin, F, V, upTrace, upTerminal, fStart, fSteps, _fFour,
    vStart, vSteps, vPrefix, vFour, eGain, vGain, vNoB, vNo44, _eGood⟩ :=
    p1218_stageFive_upper_complete_gain wf.linePathWellFormed wf.parentAcyclic regular noTwo
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts hbond U forest originalNoTwo
      noReverse noTop noSingleton noIsolated
  have compatible : V.start = P.remaining := vStart.trans pEnd.symm
  let T := P.appendTally V compatible
  have four : T.fourCount = P.fourCount + V.fourCount :=
    proposition1217_appendTally_fourCount P V compatible
  have gain : V.toproposition1217Run.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount := by
    change V.steps.countP _ ≤ (P.steps ++ V.steps).countP _
    rw [List.countP_append]
    exact Nat.le_add_left _ _
  have pNo44 : P.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0 := by
    rw [List.countP_eq_zero]
    intro sa entry
    simp only [decide_eq_true_eq]
    intro bad
    rcases pShapes sa entry with three | single | pair
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour single)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsPairOfDegree (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)
  refine ⟨L, P, V, T, lStart, lTrace, lGood, lCount, lNo44, pStart, pEnd, pSteps, pFour,
    pBudget, vStart, vFour, vNoB, vNo44, pStart, rfl, ?_, four, ?_, gain,
    vGain.trans (Nat.cast_le.mpr gain), ?_, ?_, ?_, ?_, cuts, R, Q, E, upSteps, fin, F,
    rTrace, nodup, rStart.trans (p1218_state_sdiff_lower U), rEnd, rSteps, x0, x1,
    selected, inside, qStart, qEnd, qTrace, eStart, eSteps, eEnd, eFour, eExact,
    upTrace, upTerminal, fStart, fSteps, vSteps, vPrefix, eGain⟩
  · change (P.steps ++ V.steps).take P.steps.length = P.steps
    exact List.take_left
  · rw [four]
    exact Nat.add_le_add pBudget vFour
  · intro sa entry shape
    rcases List.mem_append.mp entry with lower | upper
    · exact ⟨pInside sa lower, pGood sa lower shape⟩
    · have zero := vNoB
      change V.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0 at zero
      have absent := List.countP_eq_zero.mp zero sa upper
      exact False.elim (absent (decide_eq_true shape))
  · change (P.steps ++ V.steps).countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_append, pNo44, Nat.zero_add]
    exact vNo44
  · change P.goodCount D ≤ (P.appendTally V compatible).goodCount D
    rw [proposition1217_appendTally_goodCount]
    exact Nat.le_add_right _ _
  · change V.goodCount D ≤ (P.appendTally V compatible).goodCount D
    rw [proposition1217_appendTally_goodCount]
    exact Nat.le_add_left _ _

end Boltzmann.Molecule.RawIncidence
