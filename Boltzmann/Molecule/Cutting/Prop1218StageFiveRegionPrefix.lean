module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionLoop

/-!
# Execute one freshly selected upper region to exhaustion

Select its first lowest current mark, execute the actual first phase and
cleanup, then consume the finite continuation on the same original region.
The combined original Run records all choices and strictly decreases the
whole current state because its first anchor is removed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The source region supplies an actual complete repeated-phase prefix;
no first-cut, tail, or terminal Run witness is supplied by the caller. -/
theorem proposition1218_stageFive_region_prefix_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {S A : Finset M.Atom} (inside : A ⊆ S)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ b ∈ S, M.degreeIn S b ≠ 2)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
    (marked : (A ∩ M.proposition1218StageTwoDegreeThree S S).Nonempty) :
    ∃ R : M.proposition1217Run,
      R.start = S ∧ M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining ∧
      R.remaining ⊆ S ∧ R.remaining.card < S.card ∧ A ∩ R.remaining = ∅ ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ b ∈ R.remaining, M.degreeIn R.remaining b ≠ 2) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  obtain ⟨n, anchor, degree, lowest, inFocus, focus, fullFocus, _, _⟩ :=
    p1218_stageFive_next_anchor path acyclic regular top bottom inside noTop terminal closed marked
  obtain ⟨B, _, first, _, _, _, _, _, _, _, _⟩ :=
    p1218_stageFive_firstCut_run path acyclic regular noTwo noTop (inside anchor) degree
  obtain ⟨P, I, cuts, _, head, sweep, exhausted, cleanup, _, iStart, iSteps, _, iSubset,
    iTerminal, iNoTop, iShapes, _, _, _⟩ :=
    proposition1218_stageFive_phase_cleanup_of_firstCut path acyclic regular top bottom noTwo
      noTop (inside anchor) degree fullFocus first
  have anchorCut : n ∉ I.remaining := by
    intro kept
    have bad := Finset.mem_inter.mpr ⟨inFocus, cleanup.remaining_subset kept⟩
    rw [exhausted] at bad
    exact Finset.notMem_empty n bad
  have removed : (A \ I.remaining).Nonempty :=
    ⟨n, Finset.mem_sdiff.mpr ⟨anchor, anchorCut⟩⟩
  obtain ⟨D, dStart, dTrace, dSubset, done, finalNoTop, finalTerminal, dShapes, _, _⟩ :=
    proposition1218_stageFive_region_continue_exists path acyclic regular top bottom noTwo
      S A connected closed I.remaining iSubset iNoTop iTerminal removed
  let R := I.appendRun D dStart
  have rest : R.remaining = D.remaining := I.appendRun_remaining D dStart
  have subset : R.remaining ⊆ S := by rw [rest]; exact dSubset.trans iSubset
  have smaller : R.remaining.card < S.card := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset subset).mpr ⟨n, inside anchor, ?_⟩
    exact fun alive => anchorCut (dSubset (rest ▸ alive))
  have trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining := by
    rw [rest]
    change M.proposition1218StageFiveRegionTrace S A S (I.steps ++ D.steps) D.remaining
    rw [iSteps]
    have same : A ∩ S = A := Finset.inter_eq_left.mpr inside
    refine .cons (Finset.Subset.refl S) ?_ degree ?_ ?_ fullFocus first head sweep exhausted
      cleanup iTerminal dTrace
    · simpa only [same] using anchor
    · simpa only [same] using lowest
    · simpa only [same] using focus
  have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    change sa ∈ I.steps ++ D.steps at member
    rcases List.mem_append.mp member with member | member
    · exact iShapes sa member
    · exact dShapes sa member
  refine ⟨R, iStart, trace, subset, smaller, ?_, ?_, ?_, allShapes,
    p1218_phase_run_counts R allShapes⟩
  · simpa only [rest] using done
  · simpa only [rest] using finalNoTop
  · simpa only [rest] using finalTerminal

end Boltzmann.Molecule.RawIncidence
