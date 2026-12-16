module

public import Boltzmann.Molecule.Cutting.Prop1218StageFivePhaseComplete
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeUpperCleanupTerminal

/-!
# Degree-two cleanup after exhausting the fixed upper focus

The existing finite degree-two selector and its proved whole-state replay
apply once the sweep restores global no-C-top. Cleanup records only Two
pieces. It is appended after, never interleaved with, the fixed-focus trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Produce a terminal whole-upper degree-two cleanup with its exact list. -/
theorem proposition1218_stageFive_cleanup_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (S : Finset M.Atom)
    (noTop : M.NoCTopFixedEndIn S S) :
    ∃ (cuts : List M.Atom) (R : M.proposition1217Run),
      M.Section15MaintrDegreeTwoRun S S cuts R.remaining ∧ cuts.Nodup ∧
      R.start = S ∧ R.remaining = S \ cuts.toFinset ∧
      R.steps = M.proposition1218DegreeTwoSteps S cuts ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ a ∈ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧
      R.fourCount = 0 ∧ R.thirtyThreeACount = 0 := by
  classical
  obtain ⟨cuts, T, trace, terminal⟩ := M.section15MaintrDegreeTwo_exists_terminal S S
  let U : M.proposition1217UD :=
    ⟨S, S, ∅, Finset.union_empty S, Finset.disjoint_empty_right S⟩
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b := by
    intro a member
    exact False.elim (Finset.notMem_empty a member)
  obtain ⟨R, start, rest, steps, shapes, finalNoTop, _⟩ :=
    p1218_upperDegreeTwoRun_to_run_two path acyclic regular top bottom
      trace U rfl (Finset.inter_self S).symm noReverse noTop
  have same : S ∩ T = T := Finset.inter_eq_right.mpr trace.remaining_subset
  refine ⟨cuts, R, ?_, trace.nodup, start, rest.trans trace.remaining_eq, steps,
    ?_, ?_, shapes, p1218_run_fourCount_eq_zero_of_two R shapes,
    p1218_run_thirtyThreeACount_eq_zero_of_two R shapes⟩
  · simpa only [rest] using trace
  · simpa only [rest, same] using finalNoTop
  · simpa only [rest, same] using terminal

/-- First cut, finite frozen-focus sweep and subsequent cleanup form the
same original Run. Cleanup adds no Four or 33A outputs. -/
theorem proposition1218_stageFive_phase_cleanup_of_firstCut
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {S B : Finset M.Atom} {n : M.Atom}
    (noTop : M.NoCTopFixedEndIn S S) (alive : n ∈ S) (degree : M.degreeIn S n = 3)
    (fullFocus : ∀ m ∈ M.proposition1218StageFiveLiveFocus S n \ {n}, M.degreeIn S m = 4)
    (cut : M.proposition1218StageFiveFirstCut S n B) :
    ∃ (P R : M.proposition1217Run) (cuts : List M.Atom),
      P.start = S ∧ P.steps.head? = some (S, B) ∧
      M.proposition1218StageFivePhaseTrace (M.proposition1218StageFiveLiveFocus S n)
        S P.steps P.remaining ∧
      M.proposition1218StageFiveLiveFocus S n ∩ P.remaining = ∅ ∧
      M.Section15MaintrDegreeTwoRun P.remaining P.remaining cuts R.remaining ∧
      cuts.Nodup ∧ R.start = S ∧
      R.steps = P.steps ++ M.proposition1218DegreeTwoSteps P.remaining cuts ∧
      R.remaining = P.remaining \ cuts.toFinset ∧ R.remaining ⊆ S ∧
      (∀ a ∈ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount = 0 ∧ R.thirtyThreeACount = P.thirtyThreeACount ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  obtain ⟨P, start, head, trace, subset, exhausted, globalNoTop, shapes, four, _⟩ :=
    proposition1218_stageFive_phase_of_firstCut path acyclic regular top bottom noTwo
      noTop alive degree fullFocus cut
  obtain ⟨cuts, C, cleanup, nodup, cStart, cRest, cSteps, finalNoTop, terminal, two,
    cFour, cPair⟩ := proposition1218_stageFive_cleanup_exists path acyclic regular top bottom
      P.remaining globalNoTop
  let R := P.appendRun C cStart
  have rest : R.remaining = C.remaining := P.appendRun_remaining C cStart
  have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    change sa ∈ P.steps ++ C.steps at member
    rcases List.mem_append.mp member with member | member
    · exact shapes sa member
    · exact Or.inl (two sa member)
  refine ⟨P, R, cuts, start, head, trace, exhausted, ?_, nodup, start, ?_,
    rest.trans cRest, ?_, ?_, ?_, allShapes, ?_, ?_, (p1218_phase_run_counts R allShapes).2⟩
  · simpa only [rest] using cleanup
  · change P.steps ++ C.steps = _
    rw [cSteps]
  · rw [rest]
    exact cleanup.remaining_subset.trans subset
  · simpa only [rest] using terminal
  · simpa only [rest] using finalNoTop
  · change (P.appendRun C cStart).fourCount = 0
    rw [proposition1217Run.appendRun_fourCount, four, cFour, Nat.zero_add]
  · change (P.appendRun C cStart).thirtyThreeACount = P.thirtyThreeACount
    rw [proposition1217Run.appendRun_thirtyThreeACount, cPair, Nat.add_zero]

end Boltzmann.Molecule.RawIncidence
