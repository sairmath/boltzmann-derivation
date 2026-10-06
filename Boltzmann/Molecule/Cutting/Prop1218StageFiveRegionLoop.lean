module

public import Boltzmann.Molecule.Cutting.Prop1218StageFivePhaseCleanup
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionBoundary
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoNextAnchor

/-!
# Successive upper phases exhaust the original selected region

After a phase and terminal cleanup, a partly removed originally connected
region has a surviving endpoint of an original crossing bond. Its current
degree is three. Choose a lowest such mark in the surviving child-closed
region and run its actual fixed-focus phase and cleanup. Strict descent
constructs the complete continuation on this same original region.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original child closure restricts to every smaller whole state. -/
theorem p1218_stageFive_regionClosed_restrict
    {S₀ S A : Finset M.Atom} (subset : S ⊆ S₀)
    (closed : ∀ x ∈ A, ∀ y ∈ S₀, M.proposition1218LiveParent S₀ x y → y ∈ A) :
    ∀ x ∈ A ∩ S, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A ∩ S := by
  intro x member y alive parent
  exact Finset.mem_inter.mpr
    ⟨closed x (Finset.mem_inter.mp member).1 y (subset alive)
      (p1218_liveParent_mono subset parent), alive⟩

/-- An original crossing bond supplies the next current degree-three atom
without assuming current connectedness or a surviving two-mark count. -/
theorem p1218_stageFive_region_surviving_degree_three
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {S₀ S A : Finset M.Atom}
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S₀ A x y)
    (survives : (A ∩ S).Nonempty) (removed : (A \ S).Nonempty)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2) :
    ∃ a ∈ A ∩ S, M.degreeIn S a = 3 := by
  obtain ⟨a, member, bound⟩ := p1218_region_surviving_degree_le_three path top bottom
    connected survives removed
  have alternatives := p1218_stageFive_terminal_degrees path acyclic regular top bottom
    noTop terminal (Finset.mem_inter.mp member).2
  exact ⟨a, member, by omega⟩

/-- Every phase keeps its own live focus fixed; after its complete cleanup,
the next anchor is chosen in the surviving part of the original region A. -/
inductive proposition1218StageFiveRegionTrace (M : RawIncidence)
    (S₀ A : Finset M.Atom) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom} (empty : A ∩ S = ∅) :
      proposition1218StageFiveRegionTrace M S₀ A S [] S
  | cons {S mid next T B : Finset M.Atom} {n : M.Atom}
      {phaseSteps rest : List (Finset M.Atom × Finset M.Atom)} {cuts : List M.Atom}
      (subset : S ⊆ S₀) (anchor : n ∈ A ∩ S) (degree : M.degreeIn S n = 3)
      (lowest : M.IsLowestIn ((A ∩ S) ∩ M.proposition1218StageTwoDegreeThree S S) n)
      (focus : M.proposition1218StageFiveLiveFocus S n ⊆ A ∩ S)
      (fullFocus : ∀ m ∈ M.proposition1218StageFiveLiveFocus S n \ {n}, M.degreeIn S m = 4)
      (first : M.proposition1218StageFiveFirstCut S n B)
      (head : phaseSteps.head? = some (S, B))
      (sweep : M.proposition1218StageFivePhaseTrace (M.proposition1218StageFiveLiveFocus S n)
        S phaseSteps mid)
      (exhausted : M.proposition1218StageFiveLiveFocus S n ∩ mid = ∅)
      (cleanup : M.Section15MaintrDegreeTwoRun mid mid cuts next)
      (terminal : ∀ a ∈ next, M.degreeIn next a ≠ 2)
      (tail : proposition1218StageFiveRegionTrace M S₀ A next rest T) :
      proposition1218StageFiveRegionTrace M S₀ A S
        ((phaseSteps ++ M.proposition1218DegreeTwoSteps mid cuts) ++ rest) T

/-- Execute successive phases until the surviving original region is empty.
Each complete phase removes its newly selected anchor, giving strict finite
descent. Every output and count refers to this same constructed original Run. -/
theorem proposition1218_stageFive_region_continue_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (S₀ A : Finset M.Atom)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S₀ A x y)
    (closed : ∀ x ∈ A, ∀ y ∈ S₀, M.proposition1218LiveParent S₀ x y → y ∈ A)
    (S : Finset M.Atom) (subset : S ⊆ S₀)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (removed : (A \ S).Nonempty) :
    ∃ R : M.proposition1217Run,
      R.start = S ∧ M.proposition1218StageFiveRegionTrace S₀ A S R.steps R.remaining ∧
      R.remaining ⊆ S ∧ A ∩ R.remaining = ∅ ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ a ∈ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  induction bound : S.card using Nat.strong_induction_on generalizing S with
  | h bound ih =>
      by_cases empty : A ∩ S = ∅
      · refine ⟨M.p1218_emptyRun S, rfl, .nil empty, Finset.Subset.refl S,
          empty, noTop, terminal, ?_, ?_⟩
        · simp [p1218_emptyRun]
        · exact p1218_phase_run_counts _ (by simp [p1218_emptyRun])
      · have survives := Finset.nonempty_iff_ne_empty.mpr empty
        obtain ⟨a, member, degree⟩ := p1218_stageFive_region_surviving_degree_three
          path acyclic regular top bottom connected survives removed noTop terminal
        have currentClosed := p1218_stageFive_regionClosed_restrict subset closed
        have marked : ((A ∩ S) ∩ M.proposition1218StageTwoDegreeThree S S).Nonempty :=
          ⟨a, Finset.mem_inter.mpr ⟨member, (p1218_mem_stageTwoDegreeThree S S a).mpr
            ⟨(Finset.mem_inter.mp member).2, degree⟩⟩⟩
        obtain ⟨n, anchor, nDegree, lowest, inFocus, focus, fullFocus, _, _⟩ :=
          p1218_stageFive_next_anchor path acyclic regular top bottom Finset.inter_subset_right
            noTop terminal currentClosed marked
        obtain ⟨B, _, first, _, _, _, _, _, _, _, _⟩ :=
          p1218_stageFive_firstCut_run path acyclic regular noTwo noTop
            (Finset.mem_inter.mp anchor).2 nDegree
        obtain ⟨P, Q, cuts, _, head, sweep, exhausted, cleanup, _, qStart, qSteps, _, qSubset,
          nextTerminal, nextNoTop, qShapes, _, _, _⟩ :=
          proposition1218_stageFive_phase_cleanup_of_firstCut path acyclic regular top bottom noTwo
            noTop (Finset.mem_inter.mp anchor).2 nDegree fullFocus first
        have anchorCut : n ∉ Q.remaining := by
          intro alive
          have bad := Finset.mem_inter.mpr ⟨inFocus, cleanup.remaining_subset alive⟩
          rw [exhausted] at bad
          exact Finset.notMem_empty n bad
        have smaller : Q.remaining.card < S.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset qSubset]
          exact ⟨n, (Finset.mem_inter.mp anchor).2, anchorCut⟩
        have stillRemoved : (A \ Q.remaining).Nonempty := by
          obtain ⟨b, old⟩ := removed
          exact ⟨b, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp old).1,
            fun alive => (Finset.mem_sdiff.mp old).2 (qSubset alive)⟩⟩
        obtain ⟨D, dStart, dTrace, dSubset, done, finalNoTop, finalTerminal, dShapes, _, _⟩ :=
          ih Q.remaining.card (by omega) Q.remaining (qSubset.trans subset)
            nextNoTop nextTerminal stillRemoved rfl
        let R := Q.appendRun D dStart
        have rest : R.remaining = D.remaining := Q.appendRun_remaining D dStart
        have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsThirtyThreeA sa.1 sa.2 := by
          intro sa entry
          change sa ∈ Q.steps ++ D.steps at entry
          rcases List.mem_append.mp entry with entry | entry
          · exact qShapes sa entry
          · exact dShapes sa entry
        refine ⟨R, qStart, ?_, ?_, ?_, ?_, ?_, allShapes, p1218_phase_run_counts R allShapes⟩
        · rw [rest]
          change M.proposition1218StageFiveRegionTrace S₀ A S (Q.steps ++ D.steps) D.remaining
          rw [qSteps]
          exact .cons subset anchor nDegree lowest focus fullFocus first head sweep exhausted
            cleanup nextTerminal dTrace
        · rw [rest]
          exact dSubset.trans qSubset
        · simpa only [rest] using done
        · simpa only [rest] using finalNoTop
        · simpa only [rest] using finalTerminal

end Boltzmann.Molecule.RawIncidence
