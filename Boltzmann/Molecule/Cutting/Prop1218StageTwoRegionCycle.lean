module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionFinish

/-!
# A new actual region cycle in the fixed original large carrier

The current UD partition need not be canonical. A selected actual two-mark
region supplies a generic anchor, the complete first phase, and then the
existing continuation through exhaustion of that same region. Component
isolation proves that every pair and every degree-two cleanup cut stays in
the region's original current lower component.

The final single-three-component operation is called with the original
base UD partition. Its large carrier is therefore fixed across cycles.
All steps use their actual whole states and are appended as original Runs.
This is an execution and shape statement, not the boundary charge or the
positive gain of Proposition 13.7, and not a native detached-incidence bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A connected selected region lies in the actual lower component of its
anchor, with all paths evaluated in the same whole current state. -/
theorem p1218_initialSelection_subset_component
    {U : M.proposition1217UD} {A : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n) :
    A ⊆ M.proposition1218StageTwoLowerComponent U.state U.lower n := by
  have lower : A ⊆ U.lower := selection.region.subsetLarge.trans
    (p1218_componentHull_subset U.state U.lower _)
  intro a ha
  exact (p1218_mem_lowerComponent U.state U.lower n a).mpr
    ⟨lower selection.anchor_mem, lower ha,
      p1218_postCutSameComponentWithin_map lower
        (fun _ _ _ _ adjacent => adjacent)
        (selection.region.connected ⟨a, ha⟩ ⟨n, selection.anchor_mem⟩)⟩

/-- The region continuation's lower-wide choices stay inside one original
component. Outside degrees retain their initial non-two values, so cleanup
cannot remove an atom there. All premises are later derived from the actual
component; they are not certificates requested by the cycle producer. -/
theorem p1218_regionTrace_component_local
    {U : M.proposition1217UD} {C A S T : Finset M.Atom}
    (inLower : C ⊆ U.lower) (region : A ⊆ C)
    (confined : ∀ {V : Finset M.Atom}, V ⊆ U.state → ∀ {m k : M.Atom},
      m ∈ C → k ∈ U.lower →
      (M.OvParentIn V k m ∨ M.OvParentIn V m k) → k ∈ C)
    (outsideDegree : ∀ {V : Finset M.Atom}, V ⊆ U.state → U.state \ C ⊆ V →
      ∀ {a : M.Atom}, a ∈ U.lower \ C → M.degreeIn V a = M.degreeIn U.state a)
    (initialTerminal : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoRegionTrace U A S steps T) :
    U.state \ C ⊆ S →
      (∀ sa ∈ steps, sa.2 ⊆ C) ∧ U.state \ C ⊆ T := by
  induction trace with
  | nil _ =>
      intro keep
      exact ⟨by simp, keep⟩
  | @cons S mid _ _ _ n _ _ _ subset anchor _ _
      sweep _ cleanup _ _ ih =>
      intro keep
      have focus : M.proposition1218StageTwoLiveFocus S (U.lower ∩ S) n ⊆ C :=
        anchor.focus_subset.trans (Finset.inter_subset_left.trans region)
      have cover : C ∩ S ⊆ U.lower ∩ S := by
        intro a ha
        exact Finset.mem_inter.mpr
          ⟨inLower (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
      obtain ⟨_, phaseCuts, phaseSubset, phaseKeep⟩ :=
        p1218_component_phase_local confined Finset.inter_subset_left focus sweep subset cover
      have keepMid : U.state \ C ⊆ mid := by
        intro a ha
        exact phaseKeep (Finset.mem_sdiff.mpr ⟨keep ha, (Finset.mem_sdiff.mp ha).2⟩)
      obtain ⟨localCleanup, keepNext⟩ := p1218_component_cleanup_local outsideDegree
        initialTerminal (Finset.inter_subset_left.trans Finset.inter_subset_left)
        cleanup (phaseSubset.trans subset) keepMid
      have cleanupCuts := p1218_component_cleanup_cuts localCleanup
      obtain ⟨restCuts, finalKeep⟩ := ih keepNext
      refine ⟨?_, finalKeep⟩
      intro sa entry
      rcases List.mem_append.mp entry with entry | entry
      · rcases List.mem_append.mp entry with entry | entry
        · exact phaseCuts sa entry
        · exact cleanupCuts sa entry
      · exact restCuts sa entry

/-- One actual source cycle: a new selected region, its complete initial
phase and cleanup, the successive-region continuation, and finally current
single-three components in the fixed original large carrier. -/
inductive proposition1218StageTwoRegionCycleTrace (M : RawIncidence)
    (U : M.proposition1217UD) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | mk {S A B : Finset M.Atom} {n : M.Atom}
      {P I Q D : M.proposition1217Run} {cuts : List M.Atom}
      (subset : S ⊆ U.state)
      (selection : M.proposition1218StageTwoInitialSelection (U.restrictTo S subset) A n)
      (inH : A ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower)
      (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
      (first : M.proposition1218StageTwoFirstCut (U.restrictTo S subset) n B)
      (pstart : P.start = S) (head : P.steps.head? = some (S, B))
      (sweep : M.proposition1218StageTwoPhaseTrace (U.lower ∩ S)
        (M.proposition1218StageTwoLiveFocus S (U.lower ∩ S) n)
        S P.steps P.remaining)
      (exhausted : M.proposition1218StageTwoLiveFocus S (U.lower ∩ S) n ∩ P.remaining = ∅)
      (cleanup : M.Section15MaintrDegreeTwoRun ((U.lower ∩ S) ∩ P.remaining)
        P.remaining cuts I.remaining)
      (istart : I.start = S)
      (isteps : I.steps = P.steps ++ M.proposition1218DegreeTwoSteps P.remaining cuts)
      (initialTerminal : ∀ a ∈ (U.lower ∩ S) ∩ I.remaining, M.degreeIn I.remaining a ≠ 2)
      (qstart : Q.start = I.remaining)
      (regions : M.proposition1218StageTwoRegionTrace (U.restrictTo S subset)
        A I.remaining Q.steps Q.remaining)
      (regionDone : A ∩ Q.remaining = ∅)
      (regionTerminal : ∀ a ∈ U.lower ∩ Q.remaining, M.degreeIn Q.remaining a ≠ 2)
      (dstart : D.start = Q.remaining)
      (singles : M.proposition1218StageTwoSingleComponentsTrace U
        (M.proposition1218StageTwoLargeCarrier U.state U.lower)
        Q.remaining D.steps D.remaining) :
      proposition1218StageTwoRegionCycleTrace M U S
        ((I.steps ++ Q.steps) ++ D.steps) D.remaining

/-- Execute the new region cycle from current local conditions. The
original large carrier stays fixed even though the working UD partition is
restricted to the current state. The caller supplies no execution or output
certificate, and no current canonicality is assumed. -/
theorem proposition1218_stageTwo_region_cycle_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (S : Finset M.Atom) (subset : S ⊆ U.state)
    (noBottom : M.NoCBottomFixedEndIn S (U.lower ∩ S))
    (terminal : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
    {A : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection (U.restrictTo S subset) A n)
    (inH : A ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    ∃ R : M.proposition1217Run,
      R.start = S ∧ R.remaining ⊆ S ∧ A ∩ R.remaining = ∅ ∧ n ∉ R.remaining ∧
      M.proposition1218StageTwoRegionCycleTrace U S R.steps R.remaining ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) ∧
      M.NoCBottomFixedEndIn R.remaining (U.lower ∩ R.remaining) ∧
      (∀ a ∈ U.lower ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      M.proposition1218StageTwoNoSingleComponents R.remaining (U.lower ∩ R.remaining)
        (M.proposition1218StageTwoLargeCarrier U.state U.lower) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  let W := U.restrictTo S subset
  let C := M.proposition1218StageTwoLowerComponent W.state W.lower n
  have currentNoReverse := p1218_noReverse_restrictTo subset hno
  have aLower : A ⊆ W.lower := selection.region.subsetLarge.trans
    (p1218_componentHull_subset W.state W.lower _)
  have inComponent : A ⊆ C := p1218_initialSelection_subset_component selection
  have componentLower : C ⊆ W.lower := p1218_lowerComponent_subset _ _ _
  have componentH : C ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower :=
    p1218_currentComponent_subset_largeCarrier subset (inH selection.anchor_mem)
  have confined : ∀ {V : Finset M.Atom}, V ⊆ W.state → ∀ {m k : M.Atom},
      m ∈ C → k ∈ W.lower →
      (M.OvParentIn V k m ∨ M.OvParentIn V m k) → k ∈ C := by
    intro V smaller m k member partner adjacent
    exact p1218_component_ovNeighbour hpath currentNoReverse smaller member partner adjacent.symm
  have outsideDegree : ∀ {V : Finset M.Atom}, V ⊆ W.state → W.state \ C ⊆ V →
      ∀ {a : M.Atom}, a ∈ W.lower \ C → M.degreeIn V a = M.degreeIn W.state a := by
    intro V smaller keep a member
    exact p1218_component_outside_degree hpath currentNoReverse smaller keep member
  have anchor := p1218_nextAnchor_of_initialSelection selection
  obtain ⟨B, cut⟩ := p1218_firstCut_exists W n
  obtain ⟨P, I, cuts, pstart, head, sweep, exhausted, cleanup, istart, isteps,
    isubset, anchorCut, initialTerminal, initialNoBottom, ishapes, _, _, _⟩ :=
    proposition1218_stageTwo_next_phase hpath hacyclic hreg htop hbottom hnoTwo
      currentNoReverse noBottom anchor cut
  have focus : M.proposition1218StageTwoLiveFocus W.state W.lower n ⊆ C :=
    selection.focus_subset.trans inComponent
  obtain ⟨_, phaseCuts, phaseSubset, phaseKeep⟩ := p1218_component_phase_local
    confined (Finset.Subset.refl W.lower) focus sweep (Finset.Subset.refl W.state)
      (fun _ ha => componentLower (Finset.mem_inter.mp ha).1)
  obtain ⟨localCleanup, keepInitial⟩ := p1218_component_cleanup_local outsideDegree
    terminal Finset.inter_subset_left cleanup phaseSubset phaseKeep
  have initialCuts : ∀ sa ∈ I.steps, sa.2 ⊆ C := by
    intro sa entry
    rw [isteps] at entry
    rcases List.mem_append.mp entry with entry | entry
    · exact phaseCuts sa entry
    · exact p1218_component_cleanup_cuts localCleanup sa entry
  have removed : (A \ I.remaining).Nonempty :=
    ⟨n, Finset.mem_sdiff.mpr ⟨selection.anchor_mem, anchorCut⟩⟩
  obtain ⟨Q, qstart, regions, qsubset, regionDone, regionNoBottom, regionTerminal,
    qshapes, _, _⟩ := proposition1218_stageTwo_region_continue_exists
      hpath hacyclic hreg htop hbottom hnoTwo W currentNoReverse aLower
      selection.region.connected selection.region.parentClosed
      I.remaining isubset initialNoBottom initialTerminal removed
  obtain ⟨regionCuts, _⟩ := p1218_regionTrace_component_local componentLower inComponent
    confined outsideDegree terminal regions keepInitial
  have qsubsetS : Q.remaining ⊆ S := qsubset.trans isubset
  have lowerEq : W.lower ∩ Q.remaining = U.lower ∩ Q.remaining := by
    change (U.lower ∩ S) ∩ Q.remaining = _
    ext a
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, qsubsetS h.2⟩, h.2⟩⟩
  rw [lowerEq] at regionNoBottom regionTerminal
  obtain ⟨D, dstart, dsubset, singles, dcuts, _, finalNoBottom, finalTerminal,
    finalDone, dshapes, _, _⟩ := proposition1218_stageTwo_single_components_exists
      hpath hacyclic hreg htop hbottom hnoTwo U hno Q.remaining
      (qsubsetS.trans subset) regionNoBottom regionTerminal
  let J := I.appendRun Q qstart
  have jremaining : J.remaining = Q.remaining := I.appendRun_remaining Q qstart
  have compatible : D.start = J.remaining := dstart.trans jremaining.symm
  let R := J.appendRun D compatible
  have rest : R.remaining = D.remaining := J.appendRun_remaining D compatible
  have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa entry
    change sa ∈ (I.steps ++ Q.steps) ++ D.steps at entry
    rcases List.mem_append.mp entry with entry | entry
    · rcases List.mem_append.mp entry with entry | entry
      · exact ishapes sa entry
      · exact qshapes sa entry
    · exact dshapes sa entry
  refine ⟨R, istart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, allShapes,
    p1218_phase_run_counts R allShapes⟩
  · rw [rest]
    exact dsubset.trans qsubsetS
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have bad := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1,
      dsubset (rest ▸ (Finset.mem_inter.mp ha).2)⟩
    rw [regionDone] at bad
    exact Finset.notMem_empty a bad
  · intro member
    exact anchorCut (qsubset (dsubset (rest ▸ member)))
  · rw [rest]
    change M.proposition1218StageTwoRegionCycleTrace U S
      ((I.steps ++ Q.steps) ++ D.steps) D.remaining
    exact .mk subset selection inH terminal cut pstart head sweep exhausted cleanup
      istart isteps initialTerminal qstart regions regionDone regionTerminal dstart singles
  · intro sa entry
    change sa ∈ (I.steps ++ Q.steps) ++ D.steps at entry
    rcases List.mem_append.mp entry with entry | entry
    · rcases List.mem_append.mp entry with entry | entry
      · exact (initialCuts sa entry).trans componentH
      · exact (regionCuts sa entry).trans componentH
    · exact dcuts sa entry
  · simpa only [rest] using finalNoBottom
  · simpa only [rest] using finalTerminal
  · simpa only [rest] using finalDone

end Boltzmann.Molecule.RawIncidence
