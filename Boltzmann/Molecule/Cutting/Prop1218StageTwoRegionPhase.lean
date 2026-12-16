module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseEntry
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseRun

/-!
# A subsequent phase inside the surviving original region

A new anchor is selected from the current surviving part of the original
region. No current two-mark region or canonical UD molecule is assumed.
The local entry proof supplies the actual post-first-cut invariant; the
previous finite fixed-focus sweep and lower cleanup then execute unchanged.
Every degree and piece is read in the whole current state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Complete the freshly selected focus by consuming the existing actual
finite tail. The input anchor no longer contains a two-mark-region claim. -/
theorem proposition1218_stageTwo_next_phase_sweep
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {A B : Finset M.Atom} {n : M.Atom}
    (anchor : M.proposition1218StageTwoNextAnchor U A n)
    (cut : M.proposition1218StageTwoFirstCut U n B) :
    ∃ P : M.proposition1217Run,
      P.start = U.state ∧ P.steps.head? = some (U.state, B) ∧
      M.proposition1218StageTwoPhaseTrace U.lower
        (M.proposition1218StageTwoLiveFocus U.state U.lower n) U.state P.steps P.remaining ∧
      P.remaining ⊆ U.state ∧
      M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ P.remaining = ∅ ∧
      M.NoCBottomFixedEndIn P.remaining (U.lower ∩ P.remaining) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      P.fourCount = 0 ∧
      P.thirtyThreeACount = P.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  let F := M.proposition1218StageTwoLiveFocus U.state U.lower n
  have focusSubset : F ⊆ U.state := fun a ha => proposition1217_lower_subset_state U
    (Finset.mem_filter.mp ha).1
  have li := p1218_phase_inter_cut_of_subset (proposition1217_lower_subset_state U) B
  have fi := p1218_phase_inter_cut_of_subset focusSubset B
  have inv : M.proposition1218StageTwoPhaseInvariant (U.state \ B)
      (U.lower ∩ (U.state \ B)) (F ∩ (U.state \ B)) := by
    rw [li, fi]
    exact p1218_nextAnchor_firstCut_invariant hpath hacyclic hreg htop hbottom
      hno noBottom anchor cut
  have anchorCut : n ∉ U.state \ B := fun member =>
    (Finset.mem_sdiff.mp member).2 (p1218_firstCut_anchor_mem cut)
  obtain ⟨Q, start, trace, subset, finalInv, exhausted, shapes⟩ :=
    proposition1218_stageTwo_phase_tail_exists hpath hacyclic hreg htop hbottom hnoTwo
      U n (U.state \ B) anchorCut inv
  have hn := (Finset.mem_filter.mp anchor.anchor_focus).1
  have inState : B ⊆ U.state := fun a ha => proposition1217_lower_subset_state U
    (p1218_firstCut_subset_lower cut hn ha)
  have shape := p1218_firstCut_pieceShape hpath hacyclic hreg hnoTwo noBottom
    hn anchor.anchor_degree cut
  have elementary := p1218_firstCut_elementary hpath hacyclic hreg hnoTwo noBottom
    hn anchor.anchor_degree cut
  let P := M.p1218_prependPiece U.state B Q start inState elementary
  have prest : P.remaining = Q.remaining :=
    p1218_prependPiece_remaining U.state B Q start inState elementary
  have step : M.proposition1218StageTwoPhaseStep U.state (U.lower ∩ U.state)
      (F ∩ U.state) B := by
    rw [Finset.inter_eq_left.mpr (proposition1217_lower_subset_state U),
      Finset.inter_eq_left.mpr focusSubset]
    have lowest := p1218_nextAnchor_lowest hacyclic anchor
    cases cut with
    | singleton noNeighbour => exact .single lowest (fun h => noNeighbour h.2)
    | pair member ne degree adjacent =>
        exact .pair lowest anchor.anchor_degree member ne degree adjacent
  have allShapes : ∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    change sa ∈ (U.state, B) :: Q.steps at member
    rcases List.mem_cons.mp member with rfl | member
    · exact Or.inr shape
    · exact shapes sa member
  refine ⟨P, rfl, rfl, ?_, ?_, ?_, ?_, allShapes, p1218_phase_run_counts P allShapes⟩
  · rw [prest]
    exact .cons step trace
  · rw [prest]
    exact fun a ha => (Finset.mem_sdiff.mp (subset ha)).1
  · simpa only [prest] using exhausted
  · rw [prest]
    exact finalInv.noBottom_of_focus_empty exhausted

/-- The entire new phase is the existing fixed-focus sweep followed by
whole-lower cleanup. The chosen anchor is absent at its exact endpoint. -/
theorem proposition1218_stageTwo_next_phase
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {A B : Finset M.Atom} {n : M.Atom}
    (anchor : M.proposition1218StageTwoNextAnchor U A n)
    (cut : M.proposition1218StageTwoFirstCut U n B) :
    ∃ (P R : M.proposition1217Run) (cuts : List M.Atom),
      P.start = U.state ∧ P.steps.head? = some (U.state, B) ∧
      M.proposition1218StageTwoPhaseTrace U.lower
        (M.proposition1218StageTwoLiveFocus U.state U.lower n) U.state P.steps P.remaining ∧
      M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ P.remaining = ∅ ∧
      M.Section15MaintrDegreeTwoRun (U.lower ∩ P.remaining) P.remaining cuts R.remaining ∧
      R.start = U.state ∧
      R.steps = P.steps ++ M.proposition1218DegreeTwoSteps P.remaining cuts ∧
      R.remaining ⊆ U.state ∧ n ∉ R.remaining ∧
      (∀ a ∈ U.lower ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      M.NoCBottomFixedEndIn R.remaining (U.lower ∩ R.remaining) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount = 0 ∧ R.thirtyThreeACount = P.thirtyThreeACount ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  obtain ⟨P, start, head, trace, subset, exhausted, restNoBottom, shapes, four, _⟩ :=
    proposition1218_stageTwo_next_phase_sweep hpath hacyclic hreg htop hbottom hnoTwo
      hno noBottom anchor cut
  obtain ⟨cuts, T, C, cleanup, terminal, finalNoBottom, cstart, crest, csteps,
    cfour, cpair, two⟩ := proposition1218_stageTwo_cleanup_exists hpath hacyclic hreg
      htop hbottom P.remaining (U.lower ∩ P.remaining) Finset.inter_subset_right restNoBottom
  let R := P.appendRun C cstart
  have rest : R.remaining = T := (P.appendRun_remaining C cstart).trans crest
  have lowerEq : (U.lower ∩ P.remaining) ∩ T = U.lower ∩ T := by
    ext a
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, cleanup.remaining_subset h.2⟩, h.2⟩⟩
  have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    change sa ∈ P.steps ++ C.steps at member
    rcases List.mem_append.mp member with member | member
    · exact shapes sa member
    · exact Or.inl (two sa member)
  refine ⟨P, R, cuts, start, head, trace, exhausted, ?_, start, ?_, ?_, ?_, ?_, ?_,
    allShapes, ?_, ?_, (p1218_phase_run_counts R allShapes).2⟩
  · simpa only [rest] using cleanup
  · change P.steps ++ C.steps = _
    rw [csteps]
  · rw [rest]
    exact fun a ha => subset (cleanup.remaining_subset ha)
  · intro member
    have inP := cleanup.remaining_subset (rest ▸ member)
    have bad := Finset.mem_inter.mpr ⟨anchor.anchor_focus, inP⟩
    rw [exhausted] at bad
    exact Finset.notMem_empty n bad
  · simpa only [rest, lowerEq] using terminal
  · simpa only [rest, lowerEq] using finalNoBottom
  · change (P.appendRun C cstart).fourCount = 0
    rw [proposition1217Run.appendRun_fourCount, four, cfour, Nat.zero_add]
  · change (P.appendRun C cstart).thirtyThreeACount = P.thirtyThreeACount
    rw [proposition1217Run.appendRun_thirtyThreeACount, cpair, Nat.add_zero]

end Boltzmann.Molecule.RawIncidence
