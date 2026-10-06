module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionBoundary
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionPhase

/-!
# Exhausting the original region by actual successive lower phases

The original A is fixed. After a completed phase and lower cleanup, a
surviving part of A has a current degree-three atom on an original crossing
bond. A fresh highest degree-three anchor is selected in that surviving
part, its own live focus is exhausted, and lower cleanup is completed.
Each phase deletes its anchor, so finite cardinal descent constructs the
whole continuation until A is empty.

The initial phase is the already proved batch-eight execution. Later
states need no current connectedness, exact two-mark count, upper degree
bound or canonical UD assertion. This stops before the single-three
component DOWN cleanup and the subsequent region selection of (5)--(6).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Actual successive phases on the surviving part of one original region.
Each phase records its new anchor, first cut, fixed-focus sweep and then
whole-current-lower cleanup before any next anchor is chosen. -/
inductive proposition1218StageTwoRegionTrace (M : RawIncidence)
    (U : M.proposition1217UD) (A : Finset M.Atom) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom} (empty : A ∩ S = ∅) :
      proposition1218StageTwoRegionTrace M U A S [] S
  | cons {S mid next T B : Finset M.Atom} {n : M.Atom}
      {phaseSteps rest : List (Finset M.Atom × Finset M.Atom)} {cuts : List M.Atom}
      (subset : S ⊆ U.state)
      (anchor : M.proposition1218StageTwoNextAnchor (U.restrictTo S subset) (A ∩ S) n)
      (first : M.proposition1218StageTwoFirstCut (U.restrictTo S subset) n B)
      (head : phaseSteps.head? = some (S, B))
      (sweep : M.proposition1218StageTwoPhaseTrace (U.lower ∩ S)
        (M.proposition1218StageTwoLiveFocus S (U.lower ∩ S) n) S phaseSteps mid)
      (exhausted : M.proposition1218StageTwoLiveFocus S (U.lower ∩ S) n ∩ mid = ∅)
      (cleanup : M.Section15MaintrDegreeTwoRun ((U.lower ∩ S) ∩ mid) mid cuts next)
      (terminal : ∀ a ∈ U.lower ∩ next, M.degreeIn next a ≠ 2)
      (tail : proposition1218StageTwoRegionTrace M U A next rest T) :
      proposition1218StageTwoRegionTrace M U A S
        ((phaseSteps ++ M.proposition1218DegreeTwoSteps mid cuts) ++ rest) T

/-- The original region supplies a new actual anchor after any completed
phase and cleanup, or the continuation stops exactly when A is exhausted. -/
theorem proposition1218_stageTwo_region_continue_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {A : Finset M.Atom} (hAL : A ⊆ U.lower)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin U.state A x y)
    (closed : ∀ x ∈ A, ∀ y ∈ U.lower,
      M.proposition1218LiveParent U.state y x → y ∈ A)
    (S : Finset M.Atom) (subset : S ⊆ U.state)
    (noBottom : M.NoCBottomFixedEndIn S (U.lower ∩ S))
    (terminal : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
    (removed : (A \ S).Nonempty) :
    ∃ R : M.proposition1217Run,
      R.start = S ∧ M.proposition1218StageTwoRegionTrace U A S R.steps R.remaining ∧
      R.remaining ⊆ S ∧ A ∩ R.remaining = ∅ ∧
      M.NoCBottomFixedEndIn R.remaining (U.lower ∩ R.remaining) ∧
      (∀ a ∈ U.lower ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  induction bound : S.card using Nat.strong_induction_on generalizing S with
  | h bound ih =>
      by_cases empty : A ∩ S = ∅
      · refine ⟨M.p1218_emptyRun S, rfl, .nil empty, Finset.Subset.refl S,
          empty, noBottom, terminal, ?_, ?_⟩
        · simp [p1218_emptyRun]
        · exact p1218_phase_run_counts _ (by simp [p1218_emptyRun])
      · have survives := Finset.nonempty_iff_ne_empty.mpr empty
        obtain ⟨a, member, degree⟩ := p1218_region_surviving_degree_three
          hpath hacyclic hreg htop hbottom connected hAL survives removed noBottom terminal
        let V := U.restrictTo S subset
        have inLower : A ∩ S ⊆ V.lower := p1218_regionSubset_restrictTo subset hAL
        have currentClosed := p1218_regionClosed_restrictTo subset closed
        have nonempty : ((A ∩ S).filter fun a => M.degreeIn V.state a = 3).Nonempty :=
          ⟨a, Finset.mem_filter.mpr ⟨member, degree⟩⟩
        obtain ⟨n, anchor⟩ := proposition1218_stageTwo_nextAnchor_exists
          hpath hacyclic hreg htop hbottom (U := V) noBottom terminal inLower currentClosed nonempty
        obtain ⟨B, cut⟩ := p1218_firstCut_exists V n
        obtain ⟨P, Q, cuts, _, head, sweep, exhausted, cleanup, qstart, qsteps,
          qsubset, anchorCut, nextTerminal, nextNoBottom, qshapes, _, _, _⟩ :=
          proposition1218_stageTwo_next_phase hpath hacyclic hreg htop hbottom hnoTwo
            (p1218_noReverse_restrictTo subset hno) noBottom anchor cut
        change Q.remaining ⊆ S at qsubset
        have smaller : Q.remaining.card < S.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset qsubset]
          exact ⟨n, (Finset.mem_inter.mp anchor.anchor_mem).2, anchorCut⟩
        have lowerEq : V.lower ∩ Q.remaining = U.lower ∩ Q.remaining := by
          change (U.lower ∩ S) ∩ Q.remaining = _
          ext b
          simp only [Finset.mem_inter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, qsubset h.2⟩, h.2⟩⟩
        rw [lowerEq] at nextNoBottom nextTerminal
        have stillRemoved : (A \ Q.remaining).Nonempty := by
          obtain ⟨b, hb⟩ := removed
          exact ⟨b, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1,
            fun h => (Finset.mem_sdiff.mp hb).2 (qsubset h)⟩⟩
        obtain ⟨D, dstart, dtrace, dsubset, done, finalNoBottom, finalTerminal,
          dshapes, _, _⟩ := ih Q.remaining.card (by omega) Q.remaining
            (qsubset.trans subset) nextNoBottom nextTerminal stillRemoved rfl
        let R := Q.appendRun D dstart
        have rest : R.remaining = D.remaining := Q.appendRun_remaining D dstart
        have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨
            M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
          intro sa entry
          change sa ∈ Q.steps ++ D.steps at entry
          rcases List.mem_append.mp entry with entry | entry
          · exact qshapes sa entry
          · exact dshapes sa entry
        refine ⟨R, qstart, ?_, ?_, ?_, ?_, ?_, allShapes,
          p1218_phase_run_counts R allShapes⟩
        · rw [rest]
          change M.proposition1218StageTwoRegionTrace U A S (Q.steps ++ D.steps) D.remaining
          rw [qsteps]
          exact .cons subset anchor cut head sweep exhausted cleanup nextTerminal dtrace
        · rw [rest]
          exact dsubset.trans qsubset
        · simpa only [rest] using done
        · simpa only [rest] using finalNoBottom
        · simpa only [rest] using finalTerminal

/-- Consume the already constructed initial phase, then repeatedly execute
new phases in the surviving original A until it is empty. The former
canonical state is used only to obtain that initial phase. -/
theorem proposition1218_stageTwo_region_loop_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {A : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n) :
    ∃ (B : Finset M.Atom) (P I Q E : M.proposition1217Run) (cuts : List M.Atom),
      M.proposition1218StageTwoFirstCut U n B ∧
      P.start = U.state ∧ P.steps.head? = some (U.state, B) ∧
      M.proposition1218StageTwoPhaseTrace U.lower
        (M.proposition1218StageTwoLiveFocus U.state U.lower n) U.state P.steps P.remaining ∧
      M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ P.remaining = ∅ ∧
      M.Section15MaintrDegreeTwoRun (U.lower ∩ P.remaining) P.remaining cuts I.remaining ∧
      I.start = U.state ∧ I.steps = P.steps ++ M.proposition1218DegreeTwoSteps P.remaining cuts ∧
      Q.start = I.remaining ∧
      M.proposition1218StageTwoRegionTrace U A I.remaining Q.steps Q.remaining ∧
      E.start = U.state ∧ E.steps = I.steps ++ Q.steps ∧ E.remaining = Q.remaining ∧
      E.remaining ⊆ U.state ∧ A ∩ E.remaining = ∅ ∧
      M.NoCBottomFixedEndIn E.remaining (U.lower ∩ E.remaining) ∧
      (∀ a ∈ U.lower ∩ E.remaining, M.degreeIn E.remaining a ≠ 2) ∧
      (∀ sa ∈ E.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      E.fourCount = 0 ∧
      E.thirtyThreeACount = E.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  obtain ⟨B, cut⟩ := p1218_firstCut_exists U n
  obtain ⟨P, I, cuts, pstart, head, sweep, exhausted, cleanup, istart, isteps,
    isubset, terminal, noBottom, ishapes, _, _, _⟩ :=
    proposition1218_stageTwo_phase_cleanup_of_firstCut hpath hacyclic hreg htop hbottom
      hnoTwo canonical selection cut
  have nRemoved : n ∉ I.remaining := by
    intro member
    have bad := Finset.mem_inter.mpr ⟨selection.anchor_focus, cleanup.remaining_subset member⟩
    rw [exhausted] at bad
    exact Finset.notMem_empty n bad
  have removed : (A \ I.remaining).Nonempty :=
    ⟨n, Finset.mem_sdiff.mpr ⟨selection.anchor_mem, nRemoved⟩⟩
  have hAL : A ⊆ U.lower := selection.region.subsetLarge.trans
    (p1218_componentHull_subset U.state U.lower _)
  obtain ⟨Q, qstart, trace, qsubset, done, finalNoBottom, finalTerminal, qshapes, _, _⟩ :=
    proposition1218_stageTwo_region_continue_exists hpath hacyclic hreg htop hbottom hnoTwo
      U canonical.1.2.2.2.2 hAL selection.region.connected selection.region.parentClosed
      I.remaining isubset noBottom terminal removed
  let E := I.appendRun Q qstart
  have rest : E.remaining = Q.remaining := I.appendRun_remaining Q qstart
  have allShapes : ∀ sa ∈ E.steps, M.PieceIsTwo sa.1 sa.2 ∨
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa entry
    change sa ∈ I.steps ++ Q.steps at entry
    rcases List.mem_append.mp entry with entry | entry
    · exact ishapes sa entry
    · exact qshapes sa entry
  refine ⟨B, P, I, Q, E, cuts, cut, pstart, head, sweep, exhausted, cleanup,
    istart, isteps, qstart, trace, istart, rfl, rest, ?_, ?_, ?_, ?_,
    allShapes, p1218_phase_run_counts E allShapes⟩
  · rw [rest]
    exact qsubset.trans isubset
  · simpa only [rest] using done
  · simpa only [rest] using finalNoBottom
  · simpa only [rest] using finalTerminal

/-- The same actual Stage 1 R,V now supplies the whole exhaustion of one
selected A by successive phases. The extension counts its own actual pieces;
no positive gain or next-region selection is inferred. -/
theorem proposition1218_stageOne_exists_source_region_loop
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      (∀ Y : Finset M.Atom, Y ⊆ V.lower → M.proposition1218StageTwoSeedStatistics V Y) ∧
      ((M.proposition1218StageTwoZ0 V.state V.lower).Nonempty →
        ∃ (A : Finset M.Atom) (n : M.Atom) (Q E : M.proposition1217Run),
          M.proposition1218StageTwoInitialSelection V A n ∧
          Q.start = V.state ∧ Q.remaining ⊆ V.state ∧ A ∩ Q.remaining = ∅ ∧
          M.NoCBottomFixedEndIn Q.remaining (V.lower ∩ Q.remaining) ∧
          (∀ a ∈ V.lower ∩ Q.remaining, M.degreeIn Q.remaining a ≠ 2) ∧
          (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsThirtyThreeA sa.1 sa.2) ∧
          Q.fourCount = 0 ∧
          Q.thirtyThreeACount = Q.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
          E.start = U.state ∧ E.steps = R.steps ++ Q.steps ∧ E.remaining = Q.remaining ∧
          E.fourCount = R.fourCount ∧
          E.thirtyThreeACount = R.thirtyThreeACount + Q.thirtyThreeACount) := by
  obtain ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, select⟩ :=
    proposition1218_stageOne_exists_source_two_mark_selection hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  refine ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, ?_⟩
  intro nonempty
  obtain ⟨A, n, selection⟩ := select nonempty
  obtain ⟨_, _, _, _, Q, _, _, _, _, _, _, _, _, _, _, _, qstart, _, _,
    qsubset, done, noBottom, terminal, shapes, qfour, qpair⟩ :=
    proposition1218_stageTwo_region_loop_exists hpath hacyclic hreg htop hbottom hnoTwo
      canonical selection
  have compatible : Q.start = R.remaining := qstart.trans remaining.symm
  let E := R.appendRun Q compatible
  refine ⟨A, n, Q, E, selection, qstart, qsubset, done, noBottom, terminal,
    shapes, qfour, qpair, start, rfl, R.appendRun_remaining Q compatible, ?_,
    R.appendRun_thirtyThreeACount Q compatible⟩
  change (R.appendRun Q compatible).fourCount = R.fourCount
  rw [proposition1217Run.appendRun_fourCount, qfour, Nat.add_zero]

end Boltzmann.Molecule.RawIncidence
