module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveComponentIsolation

/-!
# Exhaust a marked whole upper component by actual source UP phases

A component containing a degree-three atom supplies a lowest marked anchor.
Its complete fixed-focus phase and degree-two cleanup remove that anchor;
the proved region continuation exhausts the component. Component confinement
identifies the exact endpoint as its complement in the original whole state.
Every recorded shape and count belongs to the same original Run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A whole current component is closed under actual surviving children. -/
theorem p1218_stageFive_component_childClosed {S : Finset M.Atom} {a : M.Atom} :
    ∀ x ∈ M.proposition1218StageTwoLowerComponent S S a,
      ∀ y ∈ S, M.proposition1218LiveParent S x y →
        y ∈ M.proposition1218StageTwoLowerComponent S S a := by
  intro x member y alive parent
  obtain ⟨aAlive, xAlive, connected⟩ := (p1218_mem_lowerComponent S S a x).mp member
  refine (p1218_mem_lowerComponent S S a y).mpr ⟨aAlive, alive, ?_⟩
  exact M.postCutSameComponentWithin_trans
    (M.postCutSameComponentWithin_rel ⟨y, alive⟩ ⟨x, xAlive⟩
      ((M.p1218_postCutBondAdjacent_iff_liveParent S y x).mpr (Or.inr parent))) connected

/-- Execute the lowest-mark, highest-focus rule and intervening Two cleanup
until this whole marked component is exhausted. No outside atom is removed. -/
theorem proposition1218_stageFive_component_up_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {S : Finset M.Atom} (noTop : M.NoCTopFixedEndIn S S)
    (terminal : ∀ b ∈ S, M.degreeIn S b ≠ 2) {a : M.Atom} (alive : a ∈ S)
    (marked : ∃ n ∈ M.proposition1218StageTwoLowerComponent S S a, M.degreeIn S n = 3) :
    ∃ R : M.proposition1217Run,
      R.start = S ∧ R.remaining = S \ M.proposition1218StageTwoLowerComponent S S a ∧
      M.proposition1218StageFiveRegionTrace S (M.proposition1218StageTwoLowerComponent S S a)
        S R.steps R.remaining ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ M.proposition1218StageTwoLowerComponent S S a) ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ b ∈ R.remaining, M.degreeIn R.remaining b ≠ 2) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  let C := M.proposition1218StageTwoLowerComponent S S a
  have inside : C ⊆ S := p1218_lowerComponent_subset S S a
  have nonempty : (C ∩ M.proposition1218StageTwoDegreeThree S S).Nonempty := by
    obtain ⟨n, member, degree⟩ := marked
    exact ⟨n, Finset.mem_inter.mpr ⟨member,
      (p1218_mem_stageTwoDegreeThree S S n).mpr ⟨inside member, degree⟩⟩⟩
  have closed : ∀ x ∈ C, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ C :=
    p1218_stageFive_component_childClosed
  have connected : ∀ x y : M.AtomIn C, M.PostCutSameComponentWithin S C x y :=
    p1218_lowerComponent_preconnected alive
  obtain ⟨n, anchor, degree, lowest, inFocus, focus, fullFocus, _, _⟩ :=
    p1218_stageFive_next_anchor path acyclic regular top bottom inside noTop terminal closed nonempty
  obtain ⟨B, _, first, _, _, _, _, _, _, _, _⟩ :=
    p1218_stageFive_firstCut_run path acyclic regular noTwo noTop (inside anchor) degree
  obtain ⟨P, I, cuts, _, head, sweep, exhausted, cleanup, _, iStart, iSteps, _, iSubset,
    iTerminal, iNoTop, iShapes, _, _, _⟩ :=
    proposition1218_stageFive_phase_cleanup_of_firstCut path acyclic regular top bottom noTwo
      noTop (inside anchor) degree fullFocus first
  have removed : (C \ I.remaining).Nonempty := by
    refine ⟨n, Finset.mem_sdiff.mpr ⟨anchor, ?_⟩⟩
    intro kept
    have bad := Finset.mem_inter.mpr ⟨inFocus, cleanup.remaining_subset kept⟩
    rw [exhausted] at bad
    exact Finset.notMem_empty n bad
  obtain ⟨D, dStart, dTrace, dSubset, done, finalNoTop, finalTerminal, dShapes, _, _⟩ :=
    proposition1218_stageFive_region_continue_exists path acyclic regular top bottom noTwo
      S C connected closed I.remaining iSubset iNoTop iTerminal removed
  let R := I.appendRun D dStart
  have rest : R.remaining = D.remaining := I.appendRun_remaining D dStart
  have trace : M.proposition1218StageFiveRegionTrace S C S R.steps R.remaining := by
    rw [rest]
    change M.proposition1218StageFiveRegionTrace S C S (I.steps ++ D.steps) D.remaining
    rw [iSteps]
    have same : C ∩ S = C := Finset.inter_eq_left.mpr inside
    refine .cons (Finset.Subset.refl S) ?_ degree ?_ ?_ fullFocus first head sweep exhausted
      cleanup iTerminal dTrace
    · simpa only [same] using anchor
    · simpa only [same] using lowest
    · simpa only [same] using focus
  obtain ⟨localCuts, subset, keep⟩ := p1218_stageFive_regionTrace_component_local path
    (Finset.Subset.refl C) terminal trace Finset.sdiff_subset
  have endpoint : R.remaining = S \ C := by
    apply Finset.Subset.antisymm
    · intro b member
      refine Finset.mem_sdiff.mpr ⟨subset member, ?_⟩
      intro inC
      have bad := Finset.mem_inter.mpr ⟨inC, rest ▸ member⟩
      rw [done] at bad
      exact Finset.notMem_empty b bad
    · exact keep
  have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    change sa ∈ I.steps ++ D.steps at member
    rcases List.mem_append.mp member with member | member
    · exact iShapes sa member
    · exact dShapes sa member
  refine ⟨R, iStart, endpoint, trace, localCuts, ?_, ?_, allShapes,
    p1218_phase_run_counts R allShapes⟩
  · simpa only [rest] using finalNoTop
  · simpa only [rest] using finalTerminal

end Boltzmann.Molecule.RawIncidence
