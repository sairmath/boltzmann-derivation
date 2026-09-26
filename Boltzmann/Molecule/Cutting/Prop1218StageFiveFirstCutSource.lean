import Boltzmann.Molecule.Cutting.Prop1218StageFivePhaseCleanup

/-!
# An actual Stage 5 phase appended to the same cleanup Run

The source region and lowest mark determine its live focus and actual
first single/pair cut. The partner may leave the selected two-mark region
but stays in its selected whole component. The exact original one-step
Run is appended to the same cleanup Run, with literal lists and counters.
The same first cut is completed by its fixed-focus sweep and subsequent
degree-two cleanup, then appended to the original cleanup Run. No component
is discarded by restriction, and no complete 3COMPUP gain is asserted.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- The source supplies a lowest marked anchor, its live focus and its
first actual elementary cut, extending the same original Run with exact
Four and 33A counts and retaining all prior source-carrier conclusions.
The same first cut also extends through a complete fixed-focus phase and
terminal degree-two cleanup on the unchanged whole-state carrier. -/
theorem p1218_stageFive_upper_cleanup_first_cut
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwoSegments : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (hbond : M.BondOrientationWellFormed)
    (U : M.proposition1217UD)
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
      (∀ a ∈ H, ∃ A : Finset M.Atom,
        A ⊆ H ∧ A ⊆ M.proposition1218StageTwoLowerComponent R.remaining R.remaining a ∧
        (∀ x y : M.AtomIn A, M.PostCutSameComponentWithin R.remaining A x y) ∧
        (∀ x ∈ A, ∀ y ∈ R.remaining,
          M.proposition1218LiveParent R.remaining x y → y ∈ A) ∧
        (A ∩ M.proposition1218StageTwoDegreeThree R.remaining R.remaining).card = 2) ∧
      (∀ a ∈ H, ∃ (A : Finset M.Atom) (n : M.Atom) (B : Finset M.Atom)
          (Q E : M.proposition1217Run),
        A ⊆ H ∧
        (∀ x y : M.AtomIn A, M.PostCutSameComponentWithin R.remaining A x y) ∧
        (∀ x ∈ A, ∀ y ∈ R.remaining,
          M.proposition1218LiveParent R.remaining x y → y ∈ A) ∧
        (A ∩ M.proposition1218StageTwoDegreeThree R.remaining R.remaining).card = 2 ∧
        n ∈ A ∧ M.degreeIn R.remaining n = 3 ∧
        M.IsLowestIn (A ∩ M.proposition1218StageTwoDegreeThree R.remaining R.remaining) n ∧
        n ∈ M.proposition1218StageFiveLiveFocus R.remaining n ∧
        M.proposition1218StageFiveLiveFocus R.remaining n ⊆ A ∧
        (∀ m ∈ M.proposition1218StageFiveLiveFocus R.remaining n \ {n},
          M.degreeIn R.remaining m = 4) ∧
        M.NoCBottomFixedEndIn R.remaining (M.proposition1218StageFiveLiveFocus R.remaining n \ {n}) ∧
        M.NoCTopFixedEndIn R.remaining
          (R.remaining \ (M.proposition1218StageFiveLiveFocus R.remaining n \ {n})) ∧
        M.proposition1218StageFiveFirstCut R.remaining n B ∧ n ∈ B ∧ B ⊆ H ∧
        Q.start = R.remaining ∧ Q.steps = [(R.remaining, B)] ∧ Q.remaining = R.remaining \ B ∧
        (M.PieceIsThree R.remaining B ∨ M.PieceIsThirtyThreeA R.remaining B) ∧ Q.fourCount = 0 ∧
        Q.thirtyThreeACount = (if M.HasDegThreeOvNeighbour R.remaining n then 1 else 0) ∧
        E.start = R.start ∧ E.steps = R.steps ++ [(R.remaining, B)] ∧
        E.remaining = R.remaining \ B ∧ E.fourCount = 0 ∧
        E.thirtyThreeACount = R.thirtyThreeACount +
          (if M.HasDegThreeOvNeighbour R.remaining n then 1 else 0) ∧
        M.NoCBottomFixedEndIn E.remaining (M.proposition1218StageFiveLiveFocus R.remaining n \ B) ∧
        M.NoCTopFixedEndIn E.remaining
          (E.remaining \ (M.proposition1218StageFiveLiveFocus R.remaining n \ B)) ∧
        ∃ (P W G : M.proposition1217Run) (cleanupCuts : List M.Atom),
          P.start = R.remaining ∧ P.steps.head? = some (R.remaining, B) ∧
          M.proposition1218StageFivePhaseTrace
            (M.proposition1218StageFiveLiveFocus R.remaining n) R.remaining P.steps P.remaining ∧
          M.proposition1218StageFiveLiveFocus R.remaining n ∩ P.remaining = ∅ ∧
          M.Section15MaintrDegreeTwoRun P.remaining P.remaining cleanupCuts W.remaining ∧
          cleanupCuts.Nodup ∧ W.start = R.remaining ∧
          W.steps = P.steps ++ M.proposition1218DegreeTwoSteps P.remaining cleanupCuts ∧
          W.remaining = P.remaining \ cleanupCuts.toFinset ∧ W.remaining ⊆ R.remaining ∧
          (∀ m ∈ W.remaining, M.degreeIn W.remaining m ≠ 2) ∧
          M.NoCTopFixedEndIn W.remaining W.remaining ∧
          (∀ sa ∈ W.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsThirtyThreeA sa.1 sa.2) ∧
          W.fourCount = 0 ∧ W.thirtyThreeACount = P.thirtyThreeACount ∧
          W.thirtyThreeACount = W.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
          G.start = R.start ∧ G.steps = R.steps ++ W.steps ∧ G.remaining = W.remaining ∧
          G.fourCount = 0 ∧ G.thirtyThreeACount = R.thirtyThreeACount + W.thirtyThreeACount) := by
  classical
  obtain ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, seeds, selected, inside, ports, degrees,
    noTopH, noTwoH, componentEq, twoMarks, marked, count, regions⟩ :=
      p1218_stageFive_upper_cleanup_select path acyclic regular top bottom hbond U
        originalNoTwo noReverse noTop noSingleton noIsolated
  refine ⟨cuts, R, trace, nodup, start, remaining, steps, shapes, four, noTopFinal,
    terminal, x0, x1, components, seeds, selected, inside, ports, degrees,
    noTopH, noTwoH, componentEq, twoMarks, marked, count, regions, ?_⟩
  intro a member
  obtain ⟨A, inH, _, connected, closed, marks⟩ := regions a member
  obtain ⟨n, inA, degree, lowest, inFocus, focusInside, focusFour, focusBottom, outsideTop⟩ :=
    p1218_stageFive_region_anchor path acyclic regular top bottom (inH.trans inside)
      noTopFinal terminal closed marks
  obtain ⟨B, Q, cut, nCut, subset, qStart, qSteps, qEnd, shape, qFour, qPair⟩ :=
    p1218_stageFive_firstCut_run path acyclic regular noTwoSegments noTopFinal
      (inside (inH inA)) degree
  have cutInside := p1218_stageFive_firstCut_subset_hull path (inH inA) cut
  have fixed := p1218_stageFive_firstCut_mono path acyclic regular top bottom noTopFinal
    (inside (inH inA)) focusFour cut
  let E := R.appendRun Q qStart
  refine ⟨A, n, B, Q, E, inH, connected, closed, marks, inA, degree, lowest,
    inFocus, focusInside, focusFour, focusBottom, outsideTop, cut, nCut, cutInside,
    qStart, qSteps, qEnd, shape, qFour, qPair, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change R.steps ++ Q.steps = _
    rw [qSteps]
  · exact (proposition1217Run.appendRun_remaining R Q qStart).trans qEnd
  · change (R.appendRun Q qStart).fourCount = 0
    rw [proposition1217Run.appendRun_fourCount, four, qFour, Nat.zero_add]
  · change (R.appendRun Q qStart).thirtyThreeACount = _
    rw [proposition1217Run.appendRun_thirtyThreeACount, qPair]
  · change M.NoCBottomFixedEndIn (R.appendRun Q qStart).remaining _
    rw [proposition1217Run.appendRun_remaining, qEnd]
    exact fixed.1
  · change M.NoCTopFixedEndIn (R.appendRun Q qStart).remaining
      ((R.appendRun Q qStart).remaining \ _)
    rw [proposition1217Run.appendRun_remaining, qEnd]
    exact fixed.2

  · obtain ⟨P, W, cleanupCuts, pStart, pHead, pTrace, exhausted, cleanup, cleanNodup,
        wStart, wSteps, wRest, wSubset, terminalW, noTopW, wShapes, wFour, wPair, wCount⟩ :=
      proposition1218_stageFive_phase_cleanup_of_firstCut path acyclic regular top bottom
        noTwoSegments noTopFinal (inside (inH inA)) degree focusFour cut
    let G := R.appendRun W wStart
    refine ⟨P, W, G, cleanupCuts, pStart, pHead, pTrace, exhausted, cleanup, cleanNodup,
      wStart, wSteps, wRest, wSubset, terminalW, noTopW, wShapes, wFour, wPair, wCount,
      rfl, rfl, R.appendRun_remaining W wStart, ?_, ?_⟩
    · change (R.appendRun W wStart).fourCount = 0
      rw [proposition1217Run.appendRun_fourCount, four, wFour, Nat.zero_add]
    · exact R.appendRun_thirtyThreeACount W wStart

end Boltzmann.Molecule.RawIncidence
