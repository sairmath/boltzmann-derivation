module

public import Boltzmann.Molecule.Cutting.Prop1218StageFivePhaseRun

/-!
# Complete the actual first upper cut by its fixed-focus sweep

The first cut and every subsequent choice belong to one literal trace and
one original Run. Exhaustion restores global no-C-top, and all actual
pieces are Two, Three or 33A, with exact counts on that same list.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Complete a source first cut without assuming any tail execution. -/
theorem proposition1218_stageFive_phase_of_firstCut
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {S B : Finset M.Atom} {n : M.Atom}
    (noTop : M.NoCTopFixedEndIn S S) (alive : n ∈ S) (degree : M.degreeIn S n = 3)
    (fullFocus : ∀ m ∈ M.proposition1218StageFiveLiveFocus S n \ {n}, M.degreeIn S m = 4)
    (cut : M.proposition1218StageFiveFirstCut S n B) :
    ∃ P : M.proposition1217Run,
      P.start = S ∧ P.steps.head? = some (S, B) ∧
      M.proposition1218StageFivePhaseTrace (M.proposition1218StageFiveLiveFocus S n)
        S P.steps P.remaining ∧
      P.remaining ⊆ S ∧
      M.proposition1218StageFiveLiveFocus S n ∩ P.remaining = ∅ ∧
      M.NoCTopFixedEndIn P.remaining P.remaining ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      P.fourCount = 0 ∧
      P.thirtyThreeACount = P.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  let F := M.proposition1218StageFiveLiveFocus S n
  have inside : F ⊆ S := fun a member => (Finset.mem_filter.mp member).1
  have nCut : n ∈ B := by cases cut <;> simp
  have cutInside : B ⊆ S := by
    cases cut with
    | single _ => exact Finset.singleton_subset_iff.mpr alive
    | pair member _ _ _ =>
        exact Finset.insert_subset_iff.mpr ⟨alive, Finset.singleton_subset_iff.mpr member⟩
  have inv : M.proposition1218StageFivePhaseInvariant (S \ B) (F ∩ (S \ B)) := by
    rw [p1218_phase_inter_cut_of_subset inside]
    exact p1218_stageFive_phaseInvariant_after_firstCut path acyclic regular top bottom
      noTop alive fullFocus cut
  have anchorCut : n ∉ S \ B := fun member => (Finset.mem_sdiff.mp member).2 nCut
  obtain ⟨Q, start, trace, subset, _, exhausted, finalNoTop, shapes, _, _⟩ :=
    proposition1218_stageFive_phase_tail_exists path acyclic regular top bottom noTwo
      S n (S \ B) anchorCut inv
  have shape := p1218_stageFive_firstCut_shape path acyclic regular noTwo noTop degree cut
  have elementary : M.PieceIsElementary S B := p1218_phase_shape_elementary (Or.inr shape)
  let P := M.p1218_prependPiece S B Q start cutInside elementary
  have rest : P.remaining = Q.remaining :=
    p1218_prependPiece_remaining S B Q start cutInside elementary
  have step : M.proposition1218StageFivePhaseStep S (F ∩ S) B := by
    rw [Finset.inter_eq_left.mpr inside]
    have highest := p1218_stageFive_anchor_highest acyclic alive
    cases cut with
    | single noNeighbour => exact .single highest (fun pairable => noNeighbour pairable.2)
    | pair member ne partnerDegree adjacent =>
        exact .pair highest degree member ne partnerDegree adjacent
  have allShapes : ∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    change sa ∈ (S, B) :: Q.steps at member
    rcases List.mem_cons.mp member with rfl | member
    · exact Or.inr shape
    · exact shapes sa member
  refine ⟨P, rfl, rfl, ?_, ?_, ?_, ?_, allShapes, p1218_phase_run_counts P allShapes⟩
  · rw [rest]
    exact .cons step trace
  · rw [rest]
    exact subset.trans Finset.sdiff_subset
  · simpa only [rest] using exhausted
  · simpa only [rest] using finalNoTop

end Boltzmann.Molecule.RawIncidence
