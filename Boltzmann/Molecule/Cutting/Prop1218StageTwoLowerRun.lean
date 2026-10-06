module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLowerOrder

/-!
# Section 13.5: a whole-state lower singleton prefix

Starting from the Stage 1 invariant, repeatedly cut a highest surviving
lower atom as a singleton. The order lemma preserves the invariant in the
actual whole-state remainder, and the singleton shape theorem proves that
each recorded piece is elementary there. Cardinal descent constructs the
execution and leaves precisely the original upper layer.

This is a lower singleton sweep, not the DOWN or 3COMPDN algorithm. Its
Four bound is the number of lower atoms. It does not assert Proposition
13.7's gain or a full-component bound for these lower outputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Finite lower-cardinality descent produces a genuine original run.
Every recorded cut is a singleton from the original lower part, and the
record has exactly one step per lower atom. No terminal run or elementary
output certificate is an input. -/
theorem proposition1218_stageTwo_lower_exists_singleton_run
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD) :
    M.proposition1218StageOneInvariant hbond U →
      ∃ R : M.proposition1217Run, R.start = U.state ∧
        R.remaining = U.upper ∧ R.steps.length = U.lower.card ∧
        ∀ sa ∈ R.steps, ∃ n ∈ U.lower, sa.2 = {n} := by
  classical
  induction bound : U.lower.card using Nat.strong_induction_on generalizing U with
  | h bound ih =>
      intro inv
      by_cases empty : U.lower = ∅
      · have state : U.state = U.upper := by
          simpa only [empty, Finset.union_empty] using U.union_eq.symm
        refine ⟨M.p1218_emptyRun U.state, rfl, ?_, ?_, ?_⟩
        · simpa only [p1218_emptyRun, proposition1217Run.remaining,
            proposition1217Remaining, List.foldl_nil] using state
        · rw [← bound]
          simp [p1218_emptyRun, empty]
        · simp [p1218_emptyRun]
      · obtain ⟨n, highest⟩ := M.exists_isHighestIn hacyclic
          (Finset.nonempty_iff_ne_empty.mpr empty)
        let next := U.afterFreeCut {n}
        have nextLower : next.lower = U.lower.erase n :=
          p1218_lower_after_lower_singleton U n
        have nextUpper : next.upper = U.upper :=
          p1218_upper_after_lower_singleton U highest.1
        have nextInv : M.proposition1218StageOneInvariant hbond next :=
          inv.erase_highest_lower hpath highest
        have smaller : next.lower.card < U.lower.card := by
          rw [nextLower]
          exact Finset.card_erase_lt_of_mem highest.1
        obtain ⟨tail, tailStart, tailRemaining, tailLength, tailSingletons⟩ :=
          ih next.lower.card (by omega) next rfl nextInv
        have member : n ∈ U.state := proposition1217_lower_subset_state U highest.1
        have elementary : M.PieceIsElementary U.state {n} :=
          inv.singleton_elementary hpath hacyclic hreg htop hbottom member
        have nextStart : tail.start = U.state \ {n} := tailStart
        let run := M.p1218_prependSingleton U.state n tail nextStart member elementary
        refine ⟨run, rfl, ?_, ?_, ?_⟩
        · exact (p1218_prependSingleton_remaining U.state n tail nextStart member
            elementary).trans (tailRemaining.trans nextUpper)
        · rw [← bound]
          change tail.steps.length + 1 = U.lower.card
          rw [tailLength, nextLower, Finset.card_erase_of_mem highest.1]
          have positive : 0 < U.lower.card := Finset.card_pos.mpr ⟨n, highest.1⟩
          omega
        · intro sa entry
          change sa ∈ (U.state, {n}) :: tail.steps at entry
          rcases List.mem_cons.mp entry with rfl | entry
          · exact ⟨n, highest.1, rfl⟩
          · obtain ⟨a, lower, singleton⟩ := tailSingletons sa entry
            rw [nextLower] at lower
            exact ⟨a, Finset.mem_of_mem_erase lower, singleton⟩

/-- Singleton pieces cannot have either exceptional two-atom shape. -/
theorem p1218_singleton_run_noExceptional (R : M.proposition1217Run)
    (singletons : ∀ sa ∈ R.steps, ∃ n : M.Atom, sa.2 = {n}) :
    ∀ sa ∈ R.steps,
      ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
  intro sa entry
  obtain ⟨n, singleton⟩ := singletons sa entry
  constructor
  · intro bad
    have card := M.card_eq_two_of_pieceIsThirtyThree bad.1
    rw [singleton, Finset.card_singleton] at card
    omega
  · intro bad
    have card := M.card_eq_two_of_pieceIsFortyFour bad
    rw [singleton, Finset.card_singleton] at card
    omega

/-- The constructed whole-state lower prefix has the exact terminal upper
carrier, at most one Four per lower atom, and no exceptional output shape.
All assertions concern this same original run. -/
theorem proposition1218_stageTwo_lower_exists_run
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (inv : M.proposition1218StageOneInvariant hbond U) :
    ∃ R : M.proposition1217Run, R.start = U.state ∧ R.remaining = U.upper ∧
      R.steps.length = U.lower.card ∧ R.fourCount ≤ U.lower.card ∧
      (∀ sa ∈ R.steps, ∃ n ∈ U.lower, sa.2 = {n}) ∧
      (∀ sa ∈ R.steps,
        ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2) := by
  obtain ⟨R, start, remaining, length, singletons⟩ :=
    proposition1218_stageTwo_lower_exists_singleton_run hpath hacyclic hreg htop hbottom
      U inv
  refine ⟨R, start, remaining, length, ?_, singletons, ?_⟩
  · simpa only [length] using p1218_run_fourCount_le_length R
  · apply p1218_singleton_run_noExceptional R
    intro sa entry
    obtain ⟨n, _, singleton⟩ := singletons sa entry
    exact ⟨n, singleton⟩

end Boltzmann.Molecule.RawIncidence
