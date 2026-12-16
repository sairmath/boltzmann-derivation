module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveLargeGain
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRemainderUp
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerFullFinish

/-!
# Finish the same Stage 5 upper execution and preserve the actual μ/10 gain

The source producer is invoked once. Its actual cleanup R, fixed-hull loop
Q and concatenation E are retained. UP executes the exact complement of
that H and is literally appended to E. The complete upper tally retains
the original μ/10 actual 33A gain. Its Four outputs are charged to the
original upper full-component number; 33B and 44 outputs are absent.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Complete the upper layer from original Stage 5 source assumptions.
Every original fixed-hull witness survives unchanged inside the result. -/
theorem p1218_stageFive_upper_complete_gain
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwoSegments : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (hbond : M.BondOrientationWellFormed)
    (U : M.proposition1217UD) (forest : M.IsForestIn hbond U.upper)
    (originalNoTwo : ∀ a ∈ U.upper, M.degreeIn U.state a ≠ 2)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper)
    (noSingleton : ∀ B ⊆ U.upper, M.r106IsFullIn Finset.univ B → ∀ e : M.BondEdge,
      M.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ {e})
    (noIsolated : ∀ B ⊆ U.upper, B.Nonempty →
      M.udIntactBondsBetween hbond Finset.univ B (Finset.univ \ B) ≠ ∅) :
    ∃ (cuts : List M.Atom) (R : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun U.upper U.upper cuts R.remaining ∧
      cuts.Nodup ∧ R.start = U.state \ U.lower ∧ R.remaining = U.upper \ cuts.toFinset ∧
      R.steps = M.proposition1218DegreeTwoSteps U.upper cuts ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧ R.fourCount = 0 ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ a ∈ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      M.proposition1218MainudX0 U = cuts.toFinset.filter (fun a => M.atomKind a = .C) ∧
      M.proposition1218MainudX1 U = R.remaining.filter
        (fun a => M.atomKind a = .C ∧ M.degreeIn R.remaining a = 3) ∧
      M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) ≤
        M.proposition1218OvComponentNumber R.remaining
          (R.remaining.filter (fun a => M.degreeIn R.remaining a = 3)) ∧
      M.proposition1218MainudX1 U ⊆ M.proposition1218StageTwoZ0 R.remaining R.remaining ∧
      let H := M.proposition1218StageFiveCarrier U R.remaining
      M.proposition1218MainudX1 U ⊆ H ∧ H ⊆ R.remaining ∧
      (∀ p : M.Port, M.portAtom p ∈ H → M.portForm H p = M.portForm R.remaining p) ∧
      (∀ a ∈ H, M.degreeIn H a = M.degreeIn R.remaining a) ∧
      M.NoCTopFixedEndIn H H ∧ (∀ a ∈ H, M.degreeIn H a ≠ 2) ∧
      (∀ a ∈ H, M.proposition1218StageTwoLowerComponent H H a =
        M.proposition1218StageTwoLowerComponent R.remaining R.remaining a) ∧
      (∀ a ∈ H, 2 ≤ (M.proposition1218StageTwoLowerComponent H H a ∩
        M.proposition1218StageTwoDegreeThree H H).card) ∧
      M.proposition1218StageTwoDegreeThree H H = M.proposition1218MainudX1 U ∪
        H.filter (fun a => M.atomKind a = .O ∧ M.degreeIn H a = 3) ∧
      M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) ≤
        M.proposition1218OvComponentNumber H (M.proposition1218StageTwoDegreeThree H H) ∧
      ∃ Q E : M.proposition1217Run,
        Q.start = R.remaining ∧ Q.remaining = R.remaining \ H ∧
        M.proposition1218StageFiveLargeTrace R.remaining H R.remaining Q.steps Q.remaining ∧
        (∀ sa ∈ Q.steps, sa.2 ⊆ H) ∧
        M.NoCTopFixedEndIn Q.remaining Q.remaining ∧
        (∀ a ∈ Q.remaining, M.degreeIn Q.remaining a ≠ 2) ∧
        (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsThirtyThreeA sa.1 sa.2) ∧ Q.fourCount = 0 ∧
        Q.thirtyThreeACount = Q.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
        E.start = R.start ∧ E.steps = R.steps ++ Q.steps ∧ E.remaining = Q.remaining ∧
        E.fourCount = 0 ∧ E.thirtyThreeACount = R.thirtyThreeACount + Q.thirtyThreeACount ∧
        (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) / 10 ≤
          M.proposition1218StageTwoPotential R.remaining R.remaining -
            M.proposition1218StageTwoPotential Q.remaining Q.remaining ∧
        M.proposition1218StageTwoPotential R.remaining R.remaining -
          M.proposition1218StageTwoPotential Q.remaining Q.remaining ≤
            (Q.thirtyThreeACount : ℝ) ∧
        (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) / 10 ≤
          (Q.thirtyThreeACount : ℝ) ∧
        E.thirtyThreeACount = Q.thirtyThreeACount ∧
        (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) / 10 ≤
          (E.thirtyThreeACount : ℝ) ∧
        ∃ (upSteps : List (UpState M × Finset M.Atom)) (fin : UpState M)
          (F T : M.proposition1217Tally),
          M.ToyUpRun (⟨Q.remaining, ∅, ∅⟩ : UpState M) upSteps fin ∧
          fin.remaining = ∅ ∧ F.start = Q.remaining ∧
          F.steps = M.proposition1218UpCutSteps upSteps ∧
          F.fourCount ≤ M.proposition1217FullComponentNumber U ∧
          T.start = U.upper ∧ T.steps = E.steps ++ F.steps ∧
          T.steps.take E.steps.length = E.steps ∧
          T.fourCount ≤ M.proposition1217FullComponentNumber U ∧
          E.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount ∧
          (M.proposition1218OvComponentNumber U.state (M.proposition1218MainudX1 U) : ℝ) / 10 ≤
            (T.toproposition1217Run.thirtyThreeACount : ℝ) ∧
          T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
          ∀ (d : ℕ) (D : M.SplittingData d), E.goodCount D ≤ T.goodCount D := by
  classical
  obtain ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, seeds, selected, inside, ports, degrees,
    noTopH, noTwoH, componentEq, twoMarks, marked, count, Q, E, qStart, qEnd,
    qTrace, qCuts, qNoTop, qTerminal, qShapes, qFour, qCount, eStart, eSteps,
    eEnd, eFour, eCount, lowerBound, potentialBound, qGain, eExact, eGain⟩ :=
      p1218_stageFive_upper_cleanup_large_gain path acyclic regular noTwoSegments
        top bottom hbond U forest originalNoTwo noReverse noTop noSingleton noIsolated
  have remainingSubset : Q.remaining ⊆ U.upper := by
    rw [qEnd, remaining]
    exact Finset.sdiff_subset.trans Finset.sdiff_subset
  obtain ⟨upSteps, fin, F, upTrace, upTerminal, fStart, fSteps, _, fFour,
    fNoB, fNo44, _⟩ := p1218_stageFive_remainder_up_exists path acyclic regular top bottom
      noTwoSegments U Q.remaining remainingSubset qNoTop
  have compatible : F.start = E.remaining := fStart.trans eEnd.symm
  let T := E.appendTally F compatible
  have gain : E.thirtyThreeACount ≤ T.toproposition1217Run.thirtyThreeACount := by
    change E.steps.countP _ ≤ (E.steps ++ F.steps).countP _
    rw [List.countP_append]
    exact Nat.le_add_right _ _
  have noExceptional : ∀ sa ∈ E.steps,
      ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
    intro sa member
    rw [eSteps] at member
    apply p1218_lower_finish_noExceptional
    rcases List.mem_append.mp member with member | member
    · exact Or.inl (shapes sa member)
    · rcases qShapes sa member with two | three | pair
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inr pair))
  have noB : E.steps.countP (fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0 := by
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (noExceptional sa member).1
  have no44 : E.steps.countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0 := by
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (noExceptional sa member).2
  refine ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, seeds, selected, inside, ports, degrees, noTopH,
    noTwoH, componentEq, twoMarks, marked, count, Q, E, qStart, qEnd, qTrace, qCuts,
    qNoTop, qTerminal, qShapes, qFour, qCount, eStart, eSteps, eEnd, eFour, eCount,
    lowerBound, potentialBound, qGain, eExact, eGain, upSteps, fin, F, T,
    upTrace, upTerminal, fStart, fSteps, fFour, ?_, rfl, ?_, ?_, gain,
    eGain.trans (Nat.cast_le.mpr gain), ?_, ?_, ?_⟩
  · exact eStart.trans (start.trans (p1218_state_sdiff_lower U))
  · change (E.steps ++ F.steps).take E.steps.length = E.steps
    exact List.take_left
  · change (E.appendTally F compatible).fourCount ≤ _
    rw [proposition1217_appendTally_fourCount, eFour, Nat.zero_add]
    exact fFour
  · change (E.steps ++ F.steps).countP _ = 0
    rw [List.countP_append, noB, Nat.zero_add]
    exact fNoB
  · change (E.steps ++ F.steps).countP _ = 0
    rw [List.countP_append, no44, Nat.zero_add]
    exact fNo44
  · intro d D
    change E.goodCount D ≤ (E.appendTally F compatible).goodCount D
    rw [proposition1217_appendTally_goodCount]
    exact Nat.le_add_right _ _

end Boltzmann.Molecule.RawIncidence
