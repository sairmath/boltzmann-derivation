module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveSingleComponents

/-!
# An actual Stage 5 phase appended to the same cleanup Run

The source region and lowest mark determine its live focus and actual
first single/pair cut. The partner may leave the selected two-mark region
but stays in its selected whole component. The exact original one-step
Run is appended to the same cleanup Run, with literal lists and counters.
The same first cut is completed by its fixed-focus sweep and subsequent
degree-two cleanup, then repeated phases exhaust that same original region.
Current single-three components of the original selected hull are then
removed by actual component UP phases. Every list is appended to the original
cleanup Run, and its exterior is retained. No 3COMPUP gain is asserted.
-/

@[expose] public section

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
          G.fourCount = 0 ∧ G.thirtyThreeACount = R.thirtyThreeACount + W.thirtyThreeACount ∧
          ∃ D J : M.proposition1217Run,
            D.start = W.remaining ∧
            M.proposition1218StageFiveRegionTrace R.remaining A W.remaining D.steps D.remaining ∧
            D.remaining ⊆ W.remaining ∧ A ∩ D.remaining = ∅ ∧
            M.NoCTopFixedEndIn D.remaining D.remaining ∧
            (∀ m ∈ D.remaining, M.degreeIn D.remaining m ≠ 2) ∧
            (∀ sa ∈ D.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
              M.PieceIsThirtyThreeA sa.1 sa.2) ∧
            D.fourCount = 0 ∧
            D.thirtyThreeACount = D.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
            J.start = R.start ∧ J.steps = G.steps ++ D.steps ∧ J.remaining = D.remaining ∧
            J.fourCount = 0 ∧ J.thirtyThreeACount = G.thirtyThreeACount + D.thirtyThreeACount ∧
            (∀ sa ∈ W.steps ++ D.steps, sa.2 ⊆ H) ∧ D.remaining \ H = R.remaining \ H ∧
            ∃ V K : M.proposition1217Run,
              V.start = D.remaining ∧ V.remaining ⊆ D.remaining ∧
              M.proposition1218StageFiveSingleComponentsTrace R.remaining H
                D.remaining V.steps V.remaining ∧
              (∀ sa ∈ V.steps, sa.2 ⊆ H) ∧ V.remaining \ H = D.remaining \ H ∧
              M.NoCTopFixedEndIn V.remaining V.remaining ∧
              (∀ m ∈ V.remaining, M.degreeIn V.remaining m ≠ 2) ∧
              M.proposition1218StageTwoNoSingleComponents V.remaining V.remaining H ∧
              (∀ sa ∈ V.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
                M.PieceIsThirtyThreeA sa.1 sa.2) ∧
              V.fourCount = 0 ∧
              V.thirtyThreeACount = V.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
              K.start = R.start ∧ K.steps = J.steps ++ V.steps ∧ K.remaining = V.remaining ∧
              K.fourCount = 0 ∧ K.thirtyThreeACount = J.thirtyThreeACount + V.thirtyThreeACount) := by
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
  obtain ⟨A, inH, inComponent, connected, closed, marks⟩ := regions a member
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
    have gFour : G.fourCount = 0 := by
      change (R.appendRun W wStart).fourCount = 0
      rw [proposition1217Run.appendRun_fourCount, four, wFour, Nat.zero_add]
    have gRest : G.remaining = W.remaining := R.appendRun_remaining W wStart
    refine ⟨P, W, G, cleanupCuts, pStart, pHead, pTrace, exhausted, cleanup, cleanNodup,
      wStart, wSteps, wRest, wSubset, terminalW, noTopW, wShapes, wFour, wPair, wCount,
      rfl, rfl, gRest, gFour, R.appendRun_thirtyThreeACount W wStart, ?_⟩
    have removed : (A \ W.remaining).Nonempty := by
      refine ⟨n, Finset.mem_sdiff.mpr ⟨inA, ?_⟩⟩
      intro alive
      have bad := Finset.mem_inter.mpr ⟨inFocus, cleanup.remaining_subset alive⟩
      rw [exhausted] at bad
      exact Finset.notMem_empty n bad
    obtain ⟨D, dStart, dTrace, dSubset, done, noTopD, terminalD, dShapes, dFour, dCount⟩ :=
      proposition1218_stageFive_region_continue_exists path acyclic regular top bottom
        noTwoSegments R.remaining A connected closed W.remaining wSubset noTopW terminalW removed
    have compatible : D.start = G.remaining := dStart.trans gRest.symm
    let J := G.appendRun D compatible
    have jRest : J.remaining = D.remaining := G.appendRun_remaining D compatible
    have jFour : J.fourCount = 0 := by
      change (G.appendRun D compatible).fourCount = 0
      rw [proposition1217Run.appendRun_fourCount, gFour, dFour, Nat.zero_add]
    obtain ⟨pCuts, pSubset, pKeep⟩ := p1218_stageFive_phaseTrace_component_local path
      (focusInside.trans inComponent) pTrace (Finset.Subset.refl R.remaining)
    obtain ⟨cleanCuts, wKeep⟩ := p1218_stageFive_cleanup_component_local path terminal
      pSubset cleanup pSubset pKeep
    obtain ⟨dCuts, _, dKeep⟩ := p1218_stageFive_regionTrace_component_local path
      inComponent terminal dTrace wKeep
    have componentInH : M.proposition1218StageTwoLowerComponent R.remaining R.remaining a ⊆
        M.proposition1218StageFiveCarrier U R.remaining :=
      p1218_lowerComponent_subset_componentHull member
    have prefixCuts : ∀ sa ∈ W.steps ++ D.steps,
        sa.2 ⊆ M.proposition1218StageFiveCarrier U R.remaining := by
      intro sa entry
      rcases List.mem_append.mp entry with entry | entry
      · rw [wSteps] at entry
        rcases List.mem_append.mp entry with entry | entry
        · exact (pCuts sa entry).trans componentInH
        · exact (cleanCuts sa entry).trans componentInH
      · exact (dCuts sa entry).trans componentInH
    have outside : D.remaining \ M.proposition1218StageFiveCarrier U R.remaining =
        R.remaining \ M.proposition1218StageFiveCarrier U R.remaining := by
      apply Finset.Subset.antisymm
      · intro b hb
        exact Finset.mem_sdiff.mpr
          ⟨wSubset (dSubset (Finset.mem_sdiff.mp hb).1), (Finset.mem_sdiff.mp hb).2⟩
      · intro b hb
        obtain ⟨alive, notH⟩ := Finset.mem_sdiff.mp hb
        exact Finset.mem_sdiff.mpr
          ⟨dKeep (Finset.mem_sdiff.mpr ⟨alive, fun inC => notH (componentInH inC)⟩), notH⟩
    refine ⟨D, J, dStart, dTrace, dSubset, done, noTopD, terminalD, dShapes, dFour, dCount,
      rfl, rfl, jRest, jFour, G.appendRun_thirtyThreeACount D compatible, prefixCuts, outside, ?_⟩
    obtain ⟨V, vStart, vSubset, vTrace, vCuts, vOutside, noTopV, terminalV, noSingles,
        vShapes, vFour, vCount⟩ :=
      proposition1218_stageFive_single_components_exists path acyclic regular top bottom
        noTwoSegments R.remaining (M.proposition1218MainudX1 U) D.remaining
          (dSubset.trans wSubset) noTopD terminalD
    have compatibleV : V.start = J.remaining := vStart.trans jRest.symm
    let K := J.appendRun V compatibleV
    refine ⟨V, K, vStart, vSubset, vTrace, vCuts, vOutside, noTopV, terminalV, noSingles,
      vShapes, vFour, vCount, rfl, rfl, J.appendRun_remaining V compatibleV, ?_,
      J.appendRun_thirtyThreeACount V compatibleV⟩
    change (J.appendRun V compatibleV).fourCount = 0
    rw [proposition1217Run.appendRun_fourCount, jFour, vFour, Nat.zero_add]

end Boltzmann.Molecule.RawIncidence
