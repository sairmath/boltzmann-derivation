module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionCycle

/-!
# Full actual upper loop exhausting the fixed original marked hull

Current surviving components provide actual new two-mark regions. Each
complete region cycle exhausts its region and finishes single-three
components before the next selection. Strict descent on the whole current
state constructs a finite trace and original Run, with exact hull complement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Successive complete region cycles stop exactly when the original H is
exhausted; the state remains the actual whole remainder at every point. -/
inductive proposition1218StageFiveLargeTrace (M : RawIncidence)
    (S₀ H : Finset M.Atom) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom} (empty : H ∩ S = ∅) :
      proposition1218StageFiveLargeTrace M S₀ H S [] S
  | cons {S next T : Finset M.Atom} {steps rest : List (Finset M.Atom × Finset M.Atom)}
      (cycle : M.proposition1218StageFiveRegionCycleTrace S₀ H S steps next)
      (tail : proposition1218StageFiveLargeTrace M S₀ H next rest T) :
      proposition1218StageFiveLargeTrace M S₀ H S (steps ++ rest) T

/-- Internally reselect and execute all remaining regions, preserving the
same original hull. The exact endpoint and counts concern this same Run. -/
theorem proposition1218_stageFive_large_continue_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (S₀ X S : Finset M.Atom) (originalMarks : ∀ b ∈ X, M.degreeIn S₀ b = 3)
    (subset : S ⊆ S₀) (noTop : M.NoCTopFixedEndIn S S)
    (terminal : ∀ b ∈ S, M.degreeIn S b ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S S
      (M.proposition1218StageTwoComponentHull S₀ S₀ X)) :
    let H := M.proposition1218StageTwoComponentHull S₀ S₀ X
    ∃ R : M.proposition1217Run,
      R.start = S ∧ R.remaining = S \ H ∧
      M.proposition1218StageFiveLargeTrace S₀ H S R.steps R.remaining ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ H) ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ b ∈ R.remaining, M.degreeIn R.remaining b ≠ 2) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  let H := M.proposition1218StageTwoComponentHull S₀ S₀ X
  change ∃ R : M.proposition1217Run, R.start = S ∧ R.remaining = S \ H ∧
    M.proposition1218StageFiveLargeTrace S₀ H S R.steps R.remaining ∧
    (∀ sa ∈ R.steps, sa.2 ⊆ H) ∧ M.NoCTopFixedEndIn R.remaining R.remaining ∧
    (∀ b ∈ R.remaining, M.degreeIn R.remaining b ≠ 2) ∧
    (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
    R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2))
  induction bound : S.card using Nat.strong_induction_on generalizing S with
  | h bound ih =>
      by_cases empty : H ∩ S = ∅
      · have same : S = S \ H := by
          apply Finset.Subset.antisymm
          · intro a member
            refine Finset.mem_sdiff.mpr ⟨member, ?_⟩
            intro inH
            have bad := Finset.mem_inter.mpr ⟨inH, member⟩
            rw [empty] at bad
            exact Finset.notMem_empty a bad
          · exact Finset.sdiff_subset
        refine ⟨M.p1218_emptyRun S, rfl, same, .nil empty, ?_, noTop, terminal, ?_, ?_⟩
        · simp [p1218_emptyRun]
        · simp [p1218_emptyRun]
        · exact p1218_phase_run_counts _ (by simp [p1218_emptyRun])
      · obtain ⟨a, A, member, region, _, connected, closed, marks⟩ :=
          proposition1218_stageFive_next_region_exists path acyclic regular top bottom
            originalMarks subset noTop terminal noSingle (Finset.nonempty_iff_ne_empty.mpr empty)
        obtain ⟨Q, qStart, qSubset, smaller, _, cycle, qCuts, outside, qNoTop,
          qTerminal, qNoSingle, qShapes, _, _⟩ :=
          proposition1218_stageFive_region_cycle_exists path acyclic regular top bottom noTwo
            S₀ X S subset noTop terminal member region connected closed marks
        obtain ⟨D, dStart, endpoint, trace, dCuts, finalNoTop, finalTerminal, dShapes, _, _⟩ :=
          ih Q.remaining.card (by omega) Q.remaining (qSubset.trans subset)
            qNoTop qTerminal qNoSingle rfl
        let R := Q.appendRun D dStart
        have rest : R.remaining = D.remaining := Q.appendRun_remaining D dStart
        have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsThirtyThreeA sa.1 sa.2 := by
          intro sa entry
          change sa ∈ Q.steps ++ D.steps at entry
          rcases List.mem_append.mp entry with entry | entry
          · exact qShapes sa entry
          · exact dShapes sa entry
        refine ⟨R, qStart, rest.trans (endpoint.trans outside), ?_, ?_, ?_, ?_, allShapes,
          p1218_phase_run_counts R allShapes⟩
        · rw [rest]
          exact .cons cycle trace
        · intro sa entry
          change sa ∈ Q.steps ++ D.steps at entry
          rcases List.mem_append.mp entry with entry | entry
          · exact qCuts sa entry
          · exact dCuts sa entry
        · simpa only [rest] using finalNoTop
        · simpa only [rest] using finalTerminal

/-- Seeds whose original components have two marks supply the initial
no-single condition on their exact whole-component hull. -/
theorem p1218_stageFive_hull_initial_noSingle {S X : Finset M.Atom}
    (seeds : X ⊆ M.proposition1218StageTwoZ0 S S) :
    M.proposition1218StageTwoNoSingleComponents S S
      (M.proposition1218StageTwoComponentHull S S X) := by
  classical
  intro a member
  obtain ⟨b, seed, inComponent⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp member).1
  have two := ((p1218_mem_stageTwoZ0 S S b).mp (seeds seed)).2
  have same := p1218_lowerComponent_eq_of_mem inComponent
  have marks : M.proposition1218StageTwoDegreeThree S
      (M.proposition1218StageTwoLowerComponent S S a) =
      M.proposition1218StageTwoLowerComponent S S a ∩ M.proposition1218StageTwoDegreeThree S S := by
    ext c
    simp only [p1218_mem_stageTwoDegreeThree, Finset.mem_inter]
    exact ⟨fun h => ⟨h.1, p1218_lowerComponent_subset S S a h.1, h.2⟩,
      fun h => ⟨h.1, h.2.2⟩⟩
  rw [marks, same]
  omega

/-- The source seed property internally supplies original marks and the
initial no-single condition, so the complete fixed-H execution starts now. -/
theorem proposition1218_stageFive_large_initial_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (S X : Finset M.Atom) (seeds : X ⊆ M.proposition1218StageTwoZ0 S S)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ b ∈ S, M.degreeIn S b ≠ 2) :
    let H := M.proposition1218StageTwoComponentHull S S X
    ∃ R : M.proposition1217Run,
      R.start = S ∧ R.remaining = S \ H ∧
      M.proposition1218StageFiveLargeTrace S H S R.steps R.remaining ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ H) ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ b ∈ R.remaining, M.degreeIn R.remaining b ≠ 2) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  have originalMarks : ∀ b ∈ X, M.degreeIn S b = 3 := by
    intro b member
    exact ((p1218_mem_stageTwoDegreeThree S S b).mp
      ((p1218_mem_stageTwoZ0 S S b).mp (seeds member)).1).2
  exact proposition1218_stageFive_large_continue_exists path acyclic regular top bottom noTwo
    S X S originalMarks (Finset.Subset.refl S) noTop terminal
    (p1218_stageFive_hull_initial_noSingle seeds)

end Boltzmann.Molecule.RawIncidence
