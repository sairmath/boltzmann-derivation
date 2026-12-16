module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveComponentUp
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSingleComponents

/-!
# Actual single-three-component finishing in the fixed Stage 5 carrier

Select current whole components with exactly one degree-three atom that
meet the original component hull. Run the proved component UP phases and
repeat. Actual component monotonicity keeps all cuts in the original hull;
no unrelated original component is included by changing the working state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Each actual one-mark component selection is followed by its complete
source UP phases, then the current component condition is tested again. -/
inductive proposition1218StageFiveSingleComponentsTrace (M : RawIncidence)
    (S₀ H : Finset M.Atom) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom} (done : M.proposition1218StageTwoNoSingleComponents S S H) :
      proposition1218StageFiveSingleComponentsTrace M S₀ H S [] S
  | cons {S next T : Finset M.Atom} {a : M.Atom}
      {steps rest : List (Finset M.Atom × Finset M.Atom)}
      (subset : S ⊆ S₀) (member : a ∈ H ∩ S)
      (single : (M.proposition1218StageTwoDegreeThree S
        (M.proposition1218StageTwoLowerComponent S S a)).card = 1)
      (up : M.proposition1218StageFiveRegionTrace S
        (M.proposition1218StageTwoLowerComponent S S a) S steps next)
      (endpoint : next = S \ M.proposition1218StageTwoLowerComponent S S a)
      (tail : proposition1218StageFiveSingleComponentsTrace M S₀ H next rest T) :
      proposition1218StageFiveSingleComponentsTrace M S₀ H S (steps ++ rest) T

/-- Finite current-state descent selects and executes all single-three
components meeting the same original whole-component hull. -/
theorem proposition1218_stageFive_single_components_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (S₀ X S : Finset M.Atom) (subset : S ⊆ S₀)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2) :
    let H := M.proposition1218StageTwoComponentHull S₀ S₀ X
    ∃ R : M.proposition1217Run,
      R.start = S ∧ R.remaining ⊆ S ∧
      M.proposition1218StageFiveSingleComponentsTrace S₀ H S R.steps R.remaining ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ H) ∧ R.remaining \ H = S \ H ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ a ∈ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      M.proposition1218StageTwoNoSingleComponents R.remaining R.remaining H ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  let H := M.proposition1218StageTwoComponentHull S₀ S₀ X
  change ∃ R : M.proposition1217Run, R.start = S ∧ R.remaining ⊆ S ∧
    M.proposition1218StageFiveSingleComponentsTrace S₀ H S R.steps R.remaining ∧
    (∀ sa ∈ R.steps, sa.2 ⊆ H) ∧ R.remaining \ H = S \ H ∧
    M.NoCTopFixedEndIn R.remaining R.remaining ∧
    (∀ a ∈ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
    M.proposition1218StageTwoNoSingleComponents R.remaining R.remaining H ∧
    (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
    R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2))
  induction bound : S.card using Nat.strong_induction_on generalizing S with
  | h bound ih =>
      by_cases done : M.proposition1218StageTwoNoSingleComponents S S H
      · refine ⟨M.p1218_emptyRun S, rfl, Finset.Subset.refl S, .nil done,
          ?_, rfl, noTop, terminal, done, ?_, ?_⟩
        · simp [p1218_emptyRun]
        · simp [p1218_emptyRun]
        · exact p1218_phase_run_counts _ (by simp [p1218_emptyRun])
      · obtain ⟨a, member, single⟩ : ∃ a ∈ H ∩ S,
            (M.proposition1218StageTwoDegreeThree S
              (M.proposition1218StageTwoLowerComponent S S a)).card = 1 := by
          unfold proposition1218StageTwoNoSingleComponents at done
          push Not at done
          exact done
        let C := M.proposition1218StageTwoLowerComponent S S a
        have alive := (Finset.mem_inter.mp member).2
        have aInC : a ∈ C := p1218_lowerComponent_self alive
        have inH : C ⊆ H := (p1218_lowerComponent_mono subset subset a).trans
          (p1218_lowerComponent_subset_componentHull (Finset.mem_inter.mp member).1)
        have marked : ∃ n ∈ C, M.degreeIn S n = 3 := by
          have count : (M.proposition1218StageTwoDegreeThree S C).card = 1 := single
          obtain ⟨n, hn⟩ := Finset.card_pos.mp
            (by omega : 0 < (M.proposition1218StageTwoDegreeThree S C).card)
          exact ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩
        obtain ⟨Q, qStart, endpoint, qTrace, qCuts, nextNoTop, nextTerminal, qShapes, _, _⟩ :=
          proposition1218_stageFive_component_up_exists path acyclic regular top bottom noTwo
            noTop terminal alive marked
        have qSubset : Q.remaining ⊆ S := by rw [endpoint]; exact Finset.sdiff_subset
        have smaller : Q.remaining.card < S.card := by
          rw [endpoint]
          apply Finset.card_lt_card
          refine (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨a, alive, ?_⟩
          exact fun h => (Finset.mem_sdiff.mp h).2 aInC
        obtain ⟨D, dStart, dSubset, dTrace, dCuts, outside, finalNoTop, finalTerminal,
          finalDone, dShapes, _, _⟩ := ih Q.remaining.card (by omega) Q.remaining
            (qSubset.trans subset) nextNoTop nextTerminal rfl
        let R := Q.appendRun D dStart
        have rest : R.remaining = D.remaining := Q.appendRun_remaining D dStart
        have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
            M.PieceIsThirtyThreeA sa.1 sa.2 := by
          intro sa entry
          change sa ∈ Q.steps ++ D.steps at entry
          rcases List.mem_append.mp entry with entry | entry
          · exact qShapes sa entry
          · exact dShapes sa entry
        refine ⟨R, qStart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, allShapes,
          p1218_phase_run_counts R allShapes⟩
        · rw [rest]
          exact dSubset.trans qSubset
        · rw [rest]
          exact .cons subset member single qTrace endpoint dTrace
        · intro sa entry
          change sa ∈ Q.steps ++ D.steps at entry
          rcases List.mem_append.mp entry with entry | entry
          · exact (qCuts sa entry).trans inH
          · exact dCuts sa entry
        · rw [rest, outside, endpoint]
          change (S \ C) \ H = S \ H
          ext b
          simp only [Finset.mem_sdiff]
          exact ⟨fun h => ⟨h.1.1, h.2⟩,
            fun h => ⟨⟨h.1, fun inC => h.2 (inH inC)⟩, h.2⟩⟩
        · simpa only [rest] using finalNoTop
        · simpa only [rest] using finalTerminal
        · simpa only [rest] using finalDone

end Boltzmann.Molecule.RawIncidence
