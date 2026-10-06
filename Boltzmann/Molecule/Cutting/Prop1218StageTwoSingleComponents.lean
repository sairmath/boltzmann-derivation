module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentDown

/-!
# Selecting and exhausting the current single-three components

Definition 13.6(5), dualised, selects ordinary current lower components
with exactly one degree-three atom. Degrees still use the whole state.
For the Stage 2 consumer this operation is restricted to the original
large carrier, produced by the existing Z0/component-hull construction.
The other original lower components have their separate DOWN treatment
in Stage 2; they are not silently added to this inner operation.

Each selected component is processed by the actual local DOWN execution.
It disappears, so current-state cardinal descent constructs all selections
and their chronological original Run. No selection, closure, execution or
terminal certificate is supplied by the caller.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A surviving ordinary component stays within the original large carrier
when its anchor is there. Actual path monotonicity supplies the inclusion. -/
theorem p1218_currentComponent_subset_largeCarrier
    {U : M.proposition1217UD} {S : Finset M.Atom} (subset : S ⊆ U.state)
    {a : M.Atom} (member : a ∈ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a ⊆
      M.proposition1218StageTwoLargeCarrier U.state U.lower := by
  have current := p1218_lowerComponent_mono (M := M) subset
    (show U.lower ∩ S ⊆ U.lower from Finset.inter_subset_left) a
  exact current.trans (p1218_lowerComponent_subset_componentHull member)

/-- No remaining component meeting the selected carrier has exactly one
current degree-three atom. Full components are not silently discarded. -/
def proposition1218StageTwoNoSingleComponents (M : RawIncidence)
    (S L H : Finset M.Atom) : Prop :=
  ∀ a ∈ H ∩ L,
    (M.proposition1218StageTwoDegreeThree S
      (M.proposition1218StageTwoLowerComponent S L a)).card ≠ 1

/-- Actual component selections, each followed by its complete local DOWN.
The terminal condition is evaluated again in the current whole state. -/
inductive proposition1218StageTwoSingleComponentsTrace (M : RawIncidence)
    (U : M.proposition1217UD) (H : Finset M.Atom) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom}
      (done : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S) H) :
      proposition1218StageTwoSingleComponentsTrace M U H S [] S
  | cons {S next T : Finset M.Atom} {a : M.Atom}
      {steps rest : List (Finset M.Atom × Finset M.Atom)}
      (subset : S ⊆ U.state) (member : a ∈ H ∩ (U.lower ∩ S))
      (single : (M.proposition1218StageTwoDegreeThree S
        (M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a)).card = 1)
      (down : M.proposition1218StageTwoComponentDownTrace (U.restrictTo S subset)
        (M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a) S steps next)
      (endpoint : next = S \ M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a)
      (tail : proposition1218StageTwoSingleComponentsTrace M U H next rest T) :
      proposition1218StageTwoSingleComponentsTrace M U H S (steps ++ rest) T

/-- Internally select each current one-mark component of the original large
carrier, execute its actual DOWN and repeat until none remains. -/
theorem proposition1218_stageTwo_single_components_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (S : Finset M.Atom) (subset : S ⊆ U.state)
    (noBottom : M.NoCBottomFixedEndIn S (U.lower ∩ S))
    (terminal : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    ∃ R : M.proposition1217Run,
      R.start = S ∧ R.remaining ⊆ S ∧
      M.proposition1218StageTwoSingleComponentsTrace U
        (M.proposition1218StageTwoLargeCarrier U.state U.lower) S R.steps R.remaining ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) ∧
      R.remaining \ M.proposition1218StageTwoLargeCarrier U.state U.lower =
        S \ M.proposition1218StageTwoLargeCarrier U.state U.lower ∧
      M.NoCBottomFixedEndIn R.remaining (U.lower ∩ R.remaining) ∧
      (∀ a ∈ U.lower ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      M.proposition1218StageTwoNoSingleComponents R.remaining (U.lower ∩ R.remaining)
        (M.proposition1218StageTwoLargeCarrier U.state U.lower) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  let H := M.proposition1218StageTwoLargeCarrier U.state U.lower
  induction bound : S.card using Nat.strong_induction_on generalizing S with
  | h bound ih =>
      by_cases done : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S) H
      · refine ⟨M.p1218_emptyRun S, rfl, Finset.Subset.refl S, .nil done,
          ?_, rfl, noBottom, terminal, done, ?_, ?_⟩
        · simp [p1218_emptyRun]
        · simp [p1218_emptyRun]
        · exact p1218_phase_run_counts _ (by simp [p1218_emptyRun])
      · obtain ⟨a, member, single⟩ : ∃ a ∈ H ∩ (U.lower ∩ S),
            (M.proposition1218StageTwoDegreeThree S
              (M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a)).card = 1 := by
          unfold proposition1218StageTwoNoSingleComponents at done
          push Not at done
          exact done
        let V := U.restrictTo S subset
        let C := M.proposition1218StageTwoLowerComponent S (U.lower ∩ S) a
        have ha : a ∈ V.lower := (Finset.mem_inter.mp member).2
        have aC : a ∈ C := p1218_lowerComponent_self ha
        have inH : C ⊆ H := p1218_currentComponent_subset_largeCarrier subset
          (Finset.mem_inter.mp member).1
        have mark : ∃ n ∈ C, M.degreeIn V.state n = 3 := by
          have count : (M.proposition1218StageTwoDegreeThree S C).card = 1 := single
          obtain ⟨n, hn⟩ := Finset.card_pos.mp (by omega :
            0 < (M.proposition1218StageTwoDegreeThree S C).card)
          exact ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩
        obtain ⟨Q, qstart, endpoint, qtrace, qcuts, nextNoBottom, nextTerminal,
          qshapes, _, _⟩ := proposition1218_stageTwo_component_down_exists
            hpath hacyclic hreg htop hbottom hnoTwo
            (p1218_noReverse_restrictTo subset hno) noBottom terminal ha mark
        have qsubset : Q.remaining ⊆ S := by
          rw [endpoint]
          exact Finset.sdiff_subset
        have smaller : Q.remaining.card < S.card := by
          rw [endpoint]
          apply Finset.card_lt_card
          refine (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr ⟨a,
            (Finset.mem_inter.mp ha).2, ?_⟩
          exact fun h => (Finset.mem_sdiff.mp h).2 aC
        have lowerEq : V.lower ∩ Q.remaining = U.lower ∩ Q.remaining := by
          change (U.lower ∩ S) ∩ Q.remaining = _
          ext b
          simp only [Finset.mem_inter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, qsubset h.2⟩, h.2⟩⟩
        rw [lowerEq] at nextNoBottom nextTerminal
        obtain ⟨D, dstart, dsubset, dtrace, dcuts, outside, finalNoBottom,
          finalTerminal, finalDone, dshapes, _, _⟩ := ih Q.remaining.card (by omega)
            Q.remaining (qsubset.trans subset) nextNoBottom nextTerminal rfl
        let R := Q.appendRun D dstart
        have rest : R.remaining = D.remaining := Q.appendRun_remaining D dstart
        have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨
            M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
          intro sa entry
          change sa ∈ Q.steps ++ D.steps at entry
          rcases List.mem_append.mp entry with entry | entry
          · exact qshapes sa entry
          · exact dshapes sa entry
        refine ⟨R, qstart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, allShapes,
          p1218_phase_run_counts R allShapes⟩
        · rw [rest]
          exact dsubset.trans qsubset
        · rw [rest]
          exact .cons subset member single qtrace endpoint dtrace
        · intro sa entry
          change sa ∈ Q.steps ++ D.steps at entry
          rcases List.mem_append.mp entry with entry | entry
          · exact (qcuts sa entry).trans inH
          · exact dcuts sa entry
        · rw [rest, outside, endpoint]
          change (S \ C) \ H = S \ H
          ext b
          simp only [Finset.mem_sdiff]
          exact ⟨fun h => ⟨h.1.1, h.2⟩,
            fun h => ⟨⟨h.1, fun hc => h.2 (inH hc)⟩, h.2⟩⟩
        · simpa only [rest] using finalNoBottom
        · simpa only [rest] using finalTerminal
        · simpa only [rest] using finalDone

end Boltzmann.Molecule.RawIncidence
