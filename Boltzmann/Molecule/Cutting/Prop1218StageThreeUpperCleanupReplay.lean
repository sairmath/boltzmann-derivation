module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeUpperCleanupStep
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseCleanup

/-!
# Section 13.5, Stage 3: replay upper degree-two cleanup

An existing finite degree-two trace on the original upper carrier is
replayed as an actual original run, with the same chronological singleton
records. At every intermediate state the current upper part is exactly the
intersection of that fixed original carrier with the surviving state.

Each recorded singleton has shape `{2}`. The replay propagates upper no-top
and no-reverse using the actual singleton partition, and preserves intactness
of every original maximal ov-segment incident to a surviving lower atom.
No lower fixed-end condition or post-SELECT canonical partition is needed.
This theorem replays a supplied trace; terminal trace production is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Replay the same upper degree-two trace in the original run interface.
The fixed carrier equality identifies every selected atom as currently
upper; the lower carrier and its incident intact segments survive each cut. -/
theorem p1218_upperDegreeTwoRun_to_run_two
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A S cuts T) :
    ∀ U : M.proposition1217UD, U.state = S → U.upper = A ∩ S →
      (∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) →
      M.NoCTopFixedEndIn U.state U.upper →
      ∃ R : M.proposition1217Run, R.start = U.state ∧ R.remaining = T ∧
        R.steps = M.proposition1218DegreeTwoSteps U.state cuts ∧
        (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧
        M.NoCTopFixedEndIn T (A ∩ T) ∧
        (∀ (e : M.Edge) (q : M.Atom), q ∈ U.lower → q ∈ M.segmentAtoms e →
          (M.SegmentIntact T e ↔ M.SegmentIntact U.state e)) := by
  classical
  induction trace with
  | nil S =>
      intro U state upper _ noTop
      refine ⟨M.p1218_emptyRun U.state, rfl, state, rfl, ?_, ?_, ?_⟩
      · simp [p1218_emptyRun]
      · simpa only [state, upper] using noTop
      · intro e q _ _
        rw [state]
  | @cons S T n rest member degree tail ih =>
      intro U state upper hno noTop
      have hnUpper : n ∈ U.upper := upper.symm ▸ member
      have hn : n ∈ U.state := proposition1217_upper_subset_state U hnUpper
      have nDegree : M.degreeIn U.state n = 2 := state.symm ▸ degree
      let next := U.afterFreeCut {n}
      have nextState : next.state = S \ {n} := by
        change U.state \ {n} = S \ {n}
        rw [state]
      have nextUpper : next.upper = A ∩ (S \ {n}) := by
        change U.upper ∩ (U.state \ {n}) = A ∩ (S \ {n})
        rw [upper, state]
        ext a
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
        tauto
      have partition := p1218_upperDegreeTwo_partition
        hpath hacyclic hreg htop hbottom hno noTop hnUpper nDegree
      have nextLower : next.lower = U.lower := partition.1
      have nextNoTop : M.NoCTopFixedEndIn next.state next.upper := partition.2.2.1
      have nextNoReverse : ∀ a ∈ next.lower, ∀ b ∈ next.upper, ¬ M.Parent a b :=
        partition.2.2.2
      obtain ⟨tailRun, tailStart, tailRemaining, tailSteps, tailTwo,
          finalNoTop, tailSegments⟩ :=
        ih next nextState nextUpper nextNoReverse nextNoTop
      have two := p1218_upperDegreeTwo_singleton_two
        hpath hacyclic hreg noTop hnUpper nDegree
      have elementary := M.pieceIsElementary_of_pieceIsTwo two
      let R := M.p1218_prependSingleton U.state n tailRun tailStart hn elementary
      refine ⟨R, rfl, ?_, ?_, ?_, finalNoTop, ?_⟩
      · exact (p1218_prependSingleton_remaining U.state n tailRun tailStart hn elementary).trans
          tailRemaining
      · change (U.state, {n}) :: tailRun.steps =
          (U.state, {n}) :: M.proposition1218DegreeTwoSteps (U.state \ {n}) rest
        rw [tailSteps]
        rfl
      · intro sa entry
        change sa ∈ (U.state, {n}) :: tailRun.steps at entry
        rcases List.mem_cons.mp entry with rfl | entry
        · exact two
        · exact tailTwo sa entry
      · intro e q hq onSegment
        have hqNext : q ∈ next.lower := nextLower.symm ▸ hq
        exact (tailSegments e q hqNext onSegment).trans
          (p1218_upperDegreeTwo_lower_segmentIntact hpath hacyclic hreg htop hbottom
            hno noTop hnUpper nDegree hq onSegment)

end Boltzmann.Molecule.RawIncidence
