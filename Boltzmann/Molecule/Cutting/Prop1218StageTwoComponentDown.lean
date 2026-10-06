module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentIsolation
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionPhase
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionBoundary

/-!
# Whole-state DOWN confined to one actual lower component

The component is an actual ordinary bond component of the current lower
carrier. Every degree is evaluated in the whole state. A highest current
degree-three anchor is produced internally, its live focus is frozen for
the sweep, and degree-two cleanup follows only after that focus is empty.

The existing lower-wide selectors are proved to stay inside this component:
ov-neighbours cannot leave it, and cuts inside it preserve all outside lower
degrees. The resulting trace therefore records component-local sweeps and
cleanup, with the exact original whole-state endpoint and counters.

This is not an identification with the old ambient-ancestor `DownStep`, nor
an endpoint-exact detached-incidence transport. No tree gain or vanishing
pair count is assumed or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A source phase followed by cleanup inside the same original component.
The anchor and its fixed focus are selected in the current whole state. -/
inductive proposition1218StageTwoComponentDownTrace (M : RawIncidence)
    (U : M.proposition1217UD) (C : Finset M.Atom) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom} (empty : C ∩ S = ∅) :
      proposition1218StageTwoComponentDownTrace M U C S [] S
  | cons {S mid next T B : Finset M.Atom} {n : M.Atom}
      {phaseSteps rest : List (Finset M.Atom × Finset M.Atom)} {cuts : List M.Atom}
      (subset : S ⊆ U.state)
      (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
      (anchor : M.proposition1218StageTwoNextAnchor (U.restrictTo S subset) (C ∩ S) n)
      (first : M.proposition1218StageTwoFirstCut (U.restrictTo S subset) n B)
      (head : phaseSteps.head? = some (S, B))
      (sweep : M.proposition1218StageTwoPhaseTrace C
        (M.proposition1218StageTwoLiveFocus S (U.lower ∩ S) n) S phaseSteps mid)
      (exhausted : M.proposition1218StageTwoLiveFocus S (U.lower ∩ S) n ∩ mid = ∅)
      (cleanup : M.Section15MaintrDegreeTwoRun C mid cuts next)
      (terminal : ∀ a ∈ U.lower ∩ next, M.degreeIn next a ≠ 2)
      (tail : proposition1218StageTwoComponentDownTrace M U C next rest T) :
      proposition1218StageTwoComponentDownTrace M U C S
        ((phaseSteps ++ M.proposition1218DegreeTwoSteps mid cuts) ++ rest) T

/-- Restrict an actual sweep to a component using ov-neighbour confinement.
The singleton's negative pair test remains valid for the smaller carrier. -/
theorem p1218_component_phase_local
    {S0 L C L0 F S T : Finset M.Atom}
    (confined : ∀ {V : Finset M.Atom}, V ⊆ S0 → ∀ {m k : M.Atom},
      m ∈ C → k ∈ L →
      (M.OvParentIn V k m ∨ M.OvParentIn V m k) → k ∈ C)
    (lower : L0 ⊆ L) (focus : F ⊆ C)
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoPhaseTrace L0 F S steps T) :
    S ⊆ S0 → C ∩ S ⊆ L0 →
      M.proposition1218StageTwoPhaseTrace C F S steps T ∧
      (∀ sa ∈ steps, sa.2 ⊆ C) ∧ T ⊆ S ∧ S \ C ⊆ T := by
  induction trace with
  | nil empty =>
      intro _ _
      exact ⟨.nil empty, by simp, Finset.Subset.refl _, Finset.sdiff_subset⟩
  | @cons S T B steps step tail ih =>
      intro subset cover
      have localStep : M.proposition1218StageTwoPhaseStep S (C ∩ S) (F ∩ S) B := by
        cases step with
        | single lowest noPair =>
            apply proposition1218StageTwoPhaseStep.single lowest
            rintro ⟨degree, k, member, ne, partnerDegree, adjacent⟩
            exact noPair ⟨degree, k,
              Finset.mem_inter.mpr ⟨cover member, (Finset.mem_inter.mp member).2⟩,
              ne, partnerDegree, adjacent⟩
        | pair lowest degree member ne partnerDegree adjacent =>
            have inC := confined subset (focus (Finset.mem_inter.mp lowest.1).1)
              (lower (Finset.mem_inter.mp member).1) adjacent
            exact .pair lowest degree
              (Finset.mem_inter.mpr ⟨inC, (Finset.mem_inter.mp member).2⟩)
              ne partnerDegree adjacent
      have focusCurrent : F ∩ S ⊆ C ∩ S :=
        fun a ha => Finset.mem_inter.mpr
          ⟨focus (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
      have inC : B ⊆ C :=
        ((p1218_phaseStep_subset_nonempty focusCurrent localStep).1).trans
          Finset.inter_subset_left
      have nextCover : C ∩ (S \ B) ⊆ L0 := by
        intro a ha
        exact cover (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha).2).1⟩)
      obtain ⟨localTail, cuts, finalSubset, keep⟩ :=
        ih (Finset.sdiff_subset.trans subset) nextCover
      refine ⟨.cons localStep localTail, ?_, finalSubset.trans Finset.sdiff_subset, ?_⟩
      · intro sa entry
        rcases List.mem_cons.mp entry with rfl | entry
        · exact inC
        · exact cuts sa entry
      · intro a ha
        obtain ⟨member, outside⟩ := Finset.mem_sdiff.mp ha
        exact keep (Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨member, fun h => outside (inC h)⟩, outside⟩)

/-- A lower-wide degree-two selector cannot choose outside the component:
those degrees retain their initial, non-two values. -/
theorem p1218_component_cleanup_local
    {S0 L C A S T : Finset M.Atom}
    (outsideDegree : ∀ {V : Finset M.Atom}, V ⊆ S0 → S0 \ C ⊆ V →
      ∀ {n : M.Atom}, n ∈ L \ C → M.degreeIn V n = M.degreeIn S0 n)
    (initialTerminal : ∀ n ∈ L, M.degreeIn S0 n ≠ 2)
    (lower : A ⊆ L) {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A S cuts T) :
    S ⊆ S0 → S0 \ C ⊆ S →
      M.Section15MaintrDegreeTwoRun C S cuts T ∧ S0 \ C ⊆ T := by
  induction trace with
  | nil S =>
      intro _ keep
      exact ⟨.nil S, keep⟩
  | @cons S T n rest member degree tail ih =>
      intro subset keep
      obtain ⟨inA, inS⟩ := Finset.mem_inter.mp member
      have inC : n ∈ C := by
        by_contra outside
        have equal := outsideDegree subset keep (Finset.mem_sdiff.mpr ⟨lower inA, outside⟩)
        exact initialTerminal n (lower inA) (equal.symm.trans degree)
      have keepNext : S0 \ C ⊆ S \ {n} := by
        intro a ha
        refine Finset.mem_sdiff.mpr ⟨keep ha, ?_⟩
        intro singleton
        have equal : a = n := Finset.mem_singleton.mp singleton
        exact (Finset.mem_sdiff.mp ha).2 (equal.symm ▸ inC)
      obtain ⟨localTail, finalKeep⟩ := ih (Finset.sdiff_subset.trans subset) keepNext
      exact ⟨.cons (Finset.mem_inter.mpr ⟨inC, inS⟩) degree localTail, finalKeep⟩

/-- The chronological singleton records of component cleanup cut only that
component, at their own current whole states. -/
theorem p1218_component_cleanup_cuts {C S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun C S cuts T) :
    ∀ sa ∈ M.proposition1218DegreeTwoSteps S cuts, sa.2 ⊆ C := by
  induction trace with
  | nil => simp [proposition1218DegreeTwoSteps]
  | @cons S T n rest member _ _ ih =>
      intro sa entry
      change sa ∈ (S, {n}) :: M.proposition1218DegreeTwoSteps (S \ {n}) rest at entry
      rcases List.mem_cons.mp entry with rfl | entry
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp member).1
      · exact ih sa entry

/-- Finite descent on the whole current state. After the initial phase,
the original component boundary supplies every subsequent degree-three
candidate; a current connectivity hypothesis is never requested. -/
theorem p1218_component_down_core
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD} {C : Finset M.Atom}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (inLower : C ⊆ U.lower)
    (connected : ∀ x y : M.AtomIn C, M.PostCutSameComponentWithin U.state C x y)
    (closed : ∀ x ∈ C, ∀ y ∈ U.lower,
      M.proposition1218LiveParent U.state y x → y ∈ C)
    (confined : ∀ {V : Finset M.Atom}, V ⊆ U.state → ∀ {m k : M.Atom},
      m ∈ C → k ∈ U.lower →
      (M.OvParentIn V k m ∨ M.OvParentIn V m k) → k ∈ C)
    (outsideDegree : ∀ {V : Finset M.Atom}, V ⊆ U.state → U.state \ C ⊆ V →
      ∀ {n : M.Atom}, n ∈ U.lower \ C → M.degreeIn V n = M.degreeIn U.state n)
    (initialTerminal : ∀ n ∈ U.lower, M.degreeIn U.state n ≠ 2)
    (S : Finset M.Atom) (subset : S ⊆ U.state) (keep : U.state \ C ⊆ S)
    (noBottom : M.NoCBottomFixedEndIn S (U.lower ∩ S))
    (terminal : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
    (restart : (∃ a ∈ C ∩ S, M.degreeIn S a = 3) ∨ (C \ S).Nonempty) :
    ∃ R : M.proposition1217Run,
      R.start = S ∧ R.remaining = U.state \ C ∧
      M.proposition1218StageTwoComponentDownTrace U C S R.steps R.remaining ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ C) ∧
      M.NoCBottomFixedEndIn R.remaining (U.lower ∩ R.remaining) ∧
      (∀ a ∈ U.lower ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  induction bound : S.card using Nat.strong_induction_on generalizing S with
  | h fuel ih =>
      by_cases empty : C ∩ S = ∅
      · have same : S = U.state \ C := by
          apply Finset.Subset.antisymm
          · intro a ha
            refine Finset.mem_sdiff.mpr ⟨subset ha, ?_⟩
            intro inC
            have bad := Finset.mem_inter.mpr ⟨inC, ha⟩
            rw [empty] at bad
            exact Finset.notMem_empty a bad
          · exact keep
        refine ⟨M.p1218_emptyRun S, rfl, same, .nil empty, ?_, noBottom, terminal,
          ?_, ?_⟩
        · simp [p1218_emptyRun]
        · simp [p1218_emptyRun]
        · exact p1218_phase_run_counts _ (by simp [p1218_emptyRun])
      · have survives := Finset.nonempty_iff_ne_empty.mpr empty
        have candidate : ∃ a ∈ C ∩ S, M.degreeIn S a = 3 := by
          rcases restart with candidate | removed
          · exact candidate
          · exact p1218_region_surviving_degree_three hpath hacyclic hreg htop hbottom
              connected inLower survives removed noBottom terminal
        let V := U.restrictTo S subset
        have currentLower : C ∩ S ⊆ V.lower := p1218_regionSubset_restrictTo subset inLower
        have currentClosed := p1218_regionClosed_restrictTo subset closed
        have nonempty : ((C ∩ S).filter fun a => M.degreeIn V.state a = 3).Nonempty := by
          obtain ⟨a, member, degree⟩ := candidate
          exact ⟨a, Finset.mem_filter.mpr ⟨member, degree⟩⟩
        obtain ⟨n, anchor⟩ := proposition1218_stageTwo_nextAnchor_exists
          hpath hacyclic hreg htop hbottom (U := V)
          noBottom terminal currentLower currentClosed nonempty
        obtain ⟨B, cut⟩ := p1218_firstCut_exists V n
        obtain ⟨P, Q, cuts, pstart, head, sweep, exhausted, cleanup, qstart, qsteps,
          qsubset, anchorCut, nextTerminal, nextNoBottom, qshapes, _, _, _⟩ :=
          proposition1218_stageTwo_next_phase hpath hacyclic hreg htop hbottom hnoTwo
            (p1218_noReverse_restrictTo subset hno) noBottom anchor cut
        have focusSubset : M.proposition1218StageTwoLiveFocus S V.lower n ⊆ C :=
          anchor.focus_subset.trans Finset.inter_subset_left
        have cover : C ∩ S ⊆ V.lower := currentLower
        obtain ⟨localSweep, phaseCuts, phaseSubset, phaseKeep⟩ :=
          p1218_component_phase_local confined (show V.lower ⊆ U.lower from Finset.inter_subset_left)
            focusSubset sweep subset cover
        have keepMid : U.state \ C ⊆ P.remaining := by
          intro a ha
          exact phaseKeep (Finset.mem_sdiff.mpr ⟨keep ha, (Finset.mem_sdiff.mp ha).2⟩)
        have cleanupLower : V.lower ∩ P.remaining ⊆ U.lower :=
          Finset.inter_subset_left.trans Finset.inter_subset_left
        obtain ⟨localCleanup, keepNext⟩ := p1218_component_cleanup_local outsideDegree
          initialTerminal cleanupLower cleanup (phaseSubset.trans subset) keepMid
        have cleanupCuts := p1218_component_cleanup_cuts localCleanup
        have qcuts : ∀ sa ∈ Q.steps, sa.2 ⊆ C := by
          intro sa member
          rw [qsteps] at member
          rcases List.mem_append.mp member with member | member
          · exact phaseCuts sa member
          · exact cleanupCuts sa member
        change Q.remaining ⊆ S at qsubset
        have smaller : Q.remaining.card < S.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset qsubset]
          exact ⟨n, (Finset.mem_inter.mp anchor.anchor_mem).2, anchorCut⟩
        have lowerEq : V.lower ∩ Q.remaining = U.lower ∩ Q.remaining := by
          change (U.lower ∩ S) ∩ Q.remaining = _
          ext a
          simp only [Finset.mem_inter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, qsubset h.2⟩, h.2⟩⟩
        rw [lowerEq] at nextNoBottom nextTerminal
        have removed : (C \ Q.remaining).Nonempty :=
          ⟨n, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp anchor.anchor_mem).1, anchorCut⟩⟩
        obtain ⟨D, dstart, dend, dtrace, dcuts, finalNoBottom, finalTerminal,
          dshapes, _, _⟩ := ih Q.remaining.card (by omega) Q.remaining
            (qsubset.trans subset) keepNext nextNoBottom nextTerminal (Or.inr removed) rfl
        let R := Q.appendRun D dstart
        have rest : R.remaining = D.remaining := Q.appendRun_remaining D dstart
        have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨
            M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
          intro sa entry
          change sa ∈ Q.steps ++ D.steps at entry
          rcases List.mem_append.mp entry with entry | entry
          · exact qshapes sa entry
          · exact dshapes sa entry
        refine ⟨R, qstart, rest.trans dend, ?_, ?_, ?_, ?_, allShapes,
          p1218_phase_run_counts R allShapes⟩
        · rw [rest]
          change M.proposition1218StageTwoComponentDownTrace U C S
            (Q.steps ++ D.steps) D.remaining
          rw [qsteps]
          exact .cons subset terminal anchor cut head localSweep exhausted localCleanup nextTerminal dtrace
        · intro sa entry
          change sa ∈ Q.steps ++ D.steps at entry
          rcases List.mem_append.mp entry with entry | entry
          · exact qcuts sa entry
          · exact dcuts sa entry
        · simpa only [rest] using finalNoBottom
        · simpa only [rest] using finalTerminal

/-- Execute component-local DOWN from natural current-state input. The
component and all isolation premises are derived from its representative;
the caller supplies no choices, trace, output shapes or counting certificate. -/
theorem proposition1218_stageTwo_component_down_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    (terminal : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    {a : M.Atom} (ha : a ∈ U.lower)
    (mark : ∃ n ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a,
      M.degreeIn U.state n = 3) :
    let C := M.proposition1218StageTwoLowerComponent U.state U.lower a
    ∃ R : M.proposition1217Run,
      R.start = U.state ∧ R.remaining = U.state \ C ∧
      M.proposition1218StageTwoComponentDownTrace U C U.state R.steps R.remaining ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ C) ∧
      M.NoCBottomFixedEndIn R.remaining (U.lower ∩ R.remaining) ∧
      (∀ a ∈ U.lower ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  let C := M.proposition1218StageTwoLowerComponent U.state U.lower a
  have inLower : C ⊆ U.lower := p1218_lowerComponent_subset _ _ _
  have lowerEq : U.lower ∩ U.state = U.lower :=
    Finset.inter_eq_left.mpr (proposition1217_lower_subset_state U)
  apply p1218_component_down_core hpath hacyclic hreg htop hbottom hnoTwo hno inLower
    (p1218_lowerComponent_preconnected ha) p1218_component_parentClosed
    (fun {_} subset {_} {_} member partner adjacent =>
      p1218_component_ovNeighbour hpath hno subset member partner adjacent.symm)
    (fun {_} subset keep {_} member => p1218_component_outside_degree hpath hno subset keep member)
    terminal U.state (Finset.Subset.refl _) Finset.sdiff_subset
  · simpa only [lowerEq] using noBottom
  · simpa only [lowerEq] using terminal
  · left
    obtain ⟨n, member, degree⟩ := mark
    exact ⟨n, Finset.mem_inter.mpr
      ⟨member, proposition1217_lower_subset_state U (inLower member)⟩, degree⟩

end Boltzmann.Molecule.RawIncidence
