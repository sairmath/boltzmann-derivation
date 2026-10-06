module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionReselect
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionCycle

/-!
# Repeated actual region cycles exhausting the original large carrier

The original Stage 2 large carrier H is fixed throughout. A nonempty
surviving H component has a current degree-three atom by the surviving-mark
bridge; the preceding single-component DOWN stage excludes exactly one,
so a new actual two-mark region can be selected. Each produced cycle
executes its A-loop and subsequent single-component DOWN before returning
to this selection step. Its deleted anchor strictly decreases the current
whole state, giving a finite original Run with endpoint exactly S minus H.

All degrees and port forms remain whole-state quantities. This produces
the full actual H execution with its actual Four and 33A counters, but no
Proposition 13.7 positive gain or quantitative Stage 2 branch decision.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every original component in the large carrier starts with at least two
marks, hence the initial no-single condition is a consequence of H itself. -/
theorem p1218_largeCarrier_initial_noSingle (U : M.proposition1217UD) :
    M.proposition1218StageTwoNoSingleComponents U.state U.lower
      (M.proposition1218StageTwoLargeCarrier U.state U.lower) := by
  classical
  intro a ha
  have two := p1218_largeCarrier_component_marks (Finset.mem_inter.mp ha).1
  have same : M.proposition1218StageTwoDegreeThree U.state
      (M.proposition1218StageTwoLowerComponent U.state U.lower a) =
      M.proposition1218StageTwoLowerComponent U.state U.lower a ∩
        M.proposition1218StageTwoDegreeThree U.state U.lower := by
    ext b
    simp only [proposition1218StageTwoDegreeThree, Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun h => ⟨h.1, p1218_lowerComponent_subset _ _ _ h.1, h.2⟩,
      fun h => ⟨h.1, h.2.2⟩⟩
  rw [same]
  omega

/-- Successive complete source cycles, stopping exactly at H exhaustion. -/
inductive proposition1218StageTwoLargeTrace (M : RawIncidence)
    (U : M.proposition1217UD) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom}
      (empty : M.proposition1218StageTwoLargeCarrier U.state U.lower ∩ S = ∅) :
      proposition1218StageTwoLargeTrace M U S [] S
  | cons {S next T : Finset M.Atom}
      {steps rest : List (Finset M.Atom × Finset M.Atom)}
      (cycle : M.proposition1218StageTwoRegionCycleTrace U S steps next)
      (tail : proposition1218StageTwoLargeTrace M U next rest T) :
      proposition1218StageTwoLargeTrace M U S (steps ++ rest) T

/-- The actual next region is internally produced at every nonterminal
state. Its executed anchor deletion drives strict finite descent. -/
theorem proposition1218_stageTwo_large_continue_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (S : Finset M.Atom) (subset : S ⊆ U.state)
    (noBottom : M.NoCBottomFixedEndIn S (U.lower ∩ S))
    (terminal : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower)) :
    ∃ R : M.proposition1217Run,
      R.start = S ∧
      R.remaining = S \ M.proposition1218StageTwoLargeCarrier U.state U.lower ∧
      M.proposition1218StageTwoLargeTrace U S R.steps R.remaining ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) ∧
      M.NoCBottomFixedEndIn R.remaining (U.lower ∩ R.remaining) ∧
      (∀ a ∈ U.lower ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
  induction bound : S.card using Nat.strong_induction_on generalizing S with
  | h fuel ih =>
      by_cases empty : H ∩ S = ∅
      · have same : S = S \ H := by
          apply Finset.Subset.antisymm
          · intro a ha
            refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
            intro member
            have bad := Finset.mem_inter.mpr ⟨member, ha⟩
            rw [empty] at bad
            exact Finset.notMem_empty a bad
          · exact Finset.sdiff_subset
        refine ⟨M.p1218_emptyRun S, rfl, same, .nil empty, ?_, noBottom, terminal,
          ?_, ?_⟩
        · simp [p1218_emptyRun]
        · simp [p1218_emptyRun]
        · exact p1218_phase_run_counts _ (by simp [p1218_emptyRun])
      · obtain ⟨A, n, inH, selection⟩ := proposition1218_stageTwo_next_region_exists
          hpath hacyclic hreg htop hbottom subset noBottom terminal noSingle
          (Finset.nonempty_iff_ne_empty.mpr empty)
        obtain ⟨Q, qstart, qsubset, _, anchorCut, qtrace, qcuts, nextNoBottom,
          nextTerminal, nextNoSingle, qshapes, _, _⟩ :=
          proposition1218_stageTwo_region_cycle_exists hpath hacyclic hreg htop hbottom
            hnoTwo U hno S subset noBottom terminal selection
            (inH.trans Finset.inter_subset_left)
        have smaller : Q.remaining.card < S.card := by
          apply Finset.card_lt_card
          refine (Finset.ssubset_iff_of_subset qsubset).mpr ⟨n,
            (Finset.mem_inter.mp (inH selection.anchor_mem)).2, anchorCut⟩
        obtain ⟨D, dstart, dend, dtrace, dcuts, finalNoBottom, finalTerminal,
          dshapes, _, _⟩ := ih Q.remaining.card (by omega) Q.remaining
            (qsubset.trans subset) nextNoBottom nextTerminal nextNoSingle rfl
        let R := Q.appendRun D dstart
        have rest : R.remaining = D.remaining := Q.appendRun_remaining D dstart
        have outside := p1218_remaining_outside H Q.start Q.steps qcuts
        change Q.remaining \ H = Q.start \ H at outside
        rw [qstart] at outside
        have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨
            M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
          intro sa entry
          change sa ∈ Q.steps ++ D.steps at entry
          rcases List.mem_append.mp entry with entry | entry
          · exact qshapes sa entry
          · exact dshapes sa entry
        refine ⟨R, qstart, rest.trans (dend.trans outside), ?_, ?_, ?_, ?_, allShapes,
          p1218_phase_run_counts R allShapes⟩
        · rw [rest]
          exact .cons qtrace dtrace
        · intro sa entry
          change sa ∈ Q.steps ++ D.steps at entry
          rcases List.mem_append.mp entry with entry | entry
          · exact qcuts sa entry
          · exact dcuts sa entry
        · simpa only [rest] using finalNoBottom
        · simpa only [rest] using finalTerminal

/-- Complete execution of the original Stage 2 large carrier, from natural
lower input. Initial H itself supplies the no-single selection condition. -/
theorem proposition1218_stageTwo_large_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    (terminal : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2) :
    ∃ R : M.proposition1217Run,
      R.start = U.state ∧
      R.remaining = U.state \ M.proposition1218StageTwoLargeCarrier U.state U.lower ∧
      M.proposition1218StageTwoLargeTrace U U.state R.steps R.remaining ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) ∧
      M.NoCBottomFixedEndIn R.remaining (U.lower ∩ R.remaining) ∧
      (∀ a ∈ U.lower ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  have lowerEq : U.lower ∩ U.state = U.lower :=
    Finset.inter_eq_left.mpr (proposition1217_lower_subset_state U)
  exact proposition1218_stageTwo_large_continue_exists hpath hacyclic hreg htop hbottom
    hnoTwo U hno U.state (Finset.Subset.refl _)
    (by simpa only [lowerEq] using noBottom)
    (by simpa only [lowerEq] using terminal)
    (by simpa only [lowerEq] using p1218_largeCarrier_initial_noSingle U)

/-- The same Stage 1 R,V now supplies an actual complete H execution. All
old estimates remain about that V; no quantitative branch or gain is added. -/
theorem proposition1218_stageOne_exists_source_large_loop
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD) (Q E : M.proposition1217Run),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      (∀ Y : Finset M.Atom, Y ⊆ V.lower → M.proposition1218StageTwoSeedStatistics V Y) ∧
      Q.start = V.state ∧
      Q.remaining = V.state \ M.proposition1218StageTwoLargeCarrier V.state V.lower ∧
      M.proposition1218StageTwoLargeTrace V V.state Q.steps Q.remaining ∧
      (∀ sa ∈ Q.steps, sa.2 ⊆ M.proposition1218StageTwoLargeCarrier V.state V.lower) ∧
      V.upper ⊆ Q.remaining ∧ M.NoCTopFixedEndIn Q.remaining V.upper ∧
      M.NoCBottomFixedEndIn Q.remaining (V.lower ∩ Q.remaining) ∧
      (∀ a ∈ V.lower ∩ Q.remaining, M.degreeIn Q.remaining a ≠ 2) ∧
      (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ Q.fourCount = 0 ∧
      Q.thirtyThreeACount = Q.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
      E.start = U.state ∧ E.steps = R.steps ++ Q.steps ∧ E.remaining = Q.remaining ∧
      E.fourCount = R.fourCount ∧
      E.thirtyThreeACount = R.thirtyThreeACount + Q.thirtyThreeACount ∧
      List.Forall₂ (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2)
        (((CutComponent.remainderOf M Q.start).piece V.lower).replayPieces Q.steps) Q.steps ∧
      ((CutComponent.remainderOf M Q.start).piece V.lower).replayLegal Q.steps := by
  obtain ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, _⟩ :=
    proposition1218_stageOne_exists_source_two_mark_selection hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  obtain ⟨Q, qstart, qend, trace, cuts, noBottom, terminal, shapes, qfour, qpair⟩ :=
    proposition1218_stageTwo_large_exists hpath hacyclic hreg htop hbottom hnoTwo V
      canonical.1.2.2.2.2 canonical.2.2 canonical.1.2.2.2.1
  have lowerCuts : ∀ sa ∈ Q.steps, sa.2 ⊆ V.lower :=
    fun sa entry => (cuts sa entry).trans (p1218_componentHull_subset V.state V.lower _)
  have keepUpper := p1218_lowerRun_upper_preserved hpath canonical.1.2.2.2.2
    canonical.2.1 Q qstart lowerCuts
  have compatible : Q.start = R.remaining := qstart.trans remaining.symm
  let E := R.appendRun Q compatible
  refine ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper.1, keepUpper.2,
    noBottom, terminal, shapes, qfour, qpair, start, rfl,
    R.appendRun_remaining Q compatible, ?_, R.appendRun_thirtyThreeACount Q compatible,
    Q.lowerReplay_samePieces V.lower, Q.lowerReplay_legal V.lower lowerCuts⟩
  change (R.appendRun Q compatible).fourCount = R.fourCount
  rw [proposition1217Run.appendRun_fourCount, qfour, Nat.add_zero]

end Boltzmann.Molecule.RawIncidence
