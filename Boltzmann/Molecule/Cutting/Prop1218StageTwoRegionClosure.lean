module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionLoop
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoGoodClosure
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoClosureBarrier

/-!
# The exact good closure removed before single-component DOWN

The supplied phase and region traces determine every intermediate whole
state. Their first cuts enter the local MONO invariant, their fixed focuses
are then exhausted, and their actual degree-two cleanup lists preserve
lower no-bottom. No property is inferred backwards from later component
DOWN. Confinement and terminal absorption identify the endpoint of this
same prefix, before Definition 13.6(5).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The anchor data itself recovers no-bottom on the whole entry lower
layer: every omitted focus atom has degree four and hence no fixed port. -/
theorem p1218_nextAnchor_noBottom
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD} {A : Finset M.Atom} {n : M.Atom}
    (anchor : M.proposition1218StageTwoNextAnchor U A n) :
    M.NoCBottomFixedEndIn U.state U.lower := by
  classical
  intro p hp kind side fixed
  by_cases focus : M.portAtom p ∈
      M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n}
  · have degree := anchor.others_four _ focus
    have total := M.degreeIn_add_card_fixedPortsIn htop hbottom U.state (M.portAtom p)
    have empty : M.fixedPortsIn U.state (M.portAtom p) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have member := (M.mem_fixedPortsIn U.state (M.portAtom p) p).mpr ⟨rfl, fixed⟩
    rw [empty] at member
    exact Finset.notMem_empty p member
  · exact anchor.outside_noBottom p (Finset.mem_sdiff.mpr ⟨hp, focus⟩) kind side fixed

/-- Preserve the local invariant along the supplied sweep, keeping its
original focus fixed. The terminal empty-focus fact is part of that trace. -/
theorem p1218_phaseTrace_final_invariant
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {L F S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoPhaseTrace L F S steps T) :
    M.proposition1218StageTwoPhaseInvariant S (L ∩ S) (F ∩ S) →
      M.proposition1218StageTwoPhaseInvariant T (L ∩ T) (F ∩ T) ∧
        F ∩ T = ∅ ∧ T ⊆ S := by
  induction trace with
  | nil empty =>
      intro inv
      exact ⟨inv, empty, Finset.Subset.refl _⟩
  | cons step tail ih =>
      intro inv
      have next := p1218_phaseStep_invariant hpath hreg htop hbottom inv step
      rw [p1218_phase_inter_cut, p1218_phase_inter_cut] at next
      obtain ⟨finalInv, empty, subset⟩ := ih next
      exact ⟨finalInv, empty, subset.trans Finset.sdiff_subset⟩

/-- Peel the actual recorded first cut, then recover no-bottom at the end
of that very sweep. No new execution or terminal-state witness is chosen. -/
theorem p1218_phaseTrace_noBottom
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {A B T : Finset M.Atom} {n : M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (anchor : M.proposition1218StageTwoNextAnchor U A n)
    (first : M.proposition1218StageTwoFirstCut U n B)
    (head : steps.head? = some (U.state, B))
    (trace : M.proposition1218StageTwoPhaseTrace U.lower
      (M.proposition1218StageTwoLiveFocus U.state U.lower n) U.state steps T) :
    T ⊆ U.state ∧ M.NoCBottomFixedEndIn T (U.lower ∩ T) := by
  classical
  have inv := p1218_nextAnchor_firstCut_invariant hpath hacyclic hreg htop hbottom
    hno (p1218_nextAnchor_noBottom htop hbottom anchor) anchor first
  have focusSubset : M.proposition1218StageTwoLiveFocus U.state U.lower n ⊆ U.state :=
    fun _ member => proposition1217_lower_subset_state U (Finset.mem_filter.mp member).1
  have lowerEq := p1218_phase_inter_cut_of_subset (proposition1217_lower_subset_state U) B
  have focusEq := p1218_phase_inter_cut_of_subset focusSubset B
  rw [← lowerEq, ← focusEq] at inv
  cases trace with
  | nil _ => simp at head
  | @cons _ _ C rest _ tail =>
      have equal : C = B := congrArg Prod.snd (Option.some.inj head)
      subst C
      obtain ⟨finalInv, empty, subset⟩ :=
        p1218_phaseTrace_final_invariant hpath hreg htop hbottom tail inv
      exact ⟨subset.trans Finset.sdiff_subset, finalInv.noBottom_of_focus_empty empty⟩

/-- Read no-bottom from the replay of the same actual cleanup list. -/
theorem p1218_cleanupTrace_noBottom
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {L S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun (L ∩ S) S cuts T)
    (noBottom : M.NoCBottomFixedEndIn S (L ∩ S)) :
    M.NoCBottomFixedEndIn T (L ∩ T) := by
  have initial : M.NoCBottomFixedEndIn S ((L ∩ S) ∩ S) := by
    simpa only [Finset.inter_assoc, Finset.inter_self] using noBottom
  obtain ⟨_, _, _, _, _, finalNoBottom⟩ :=
    p1218_cleanup_trace_replay hpath hacyclic hreg htop hbottom trace initial
  have lowerEq : (L ∩ S) ∩ T = L ∩ T := by
    ext a
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, trace.remaining_subset h.2⟩, h.2⟩⟩
  rw [lowerEq] at finalNoBottom
  exact finalNoBottom

/-- Continue confinement and recover no-bottom along the supplied region
trace. Each new focus is contained in the surviving original A, whereas
its degree-three partner search still ranges over the actual lower layer. -/
theorem p1218_regionTrace_closureBarrier
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A B : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hB : B ⊆ U.lower) (hBne : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    (boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B,
      M.degreeIn U.state q = 4)
    (oldThree : ∀ q ∈ U.lower, 3 ≤ M.degreeIn U.state q)
    (hA : A ⊆ B) {S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoRegionTrace U A S steps T) :
    S ⊆ U.state → U.state \ B ⊆ S →
      M.NoCBottomFixedEndIn S (U.lower ∩ S) →
      (∀ sa ∈ steps, sa.2 ⊆ B) ∧ T ⊆ S ∧ U.state \ B ⊆ T ∧
        M.NoCBottomFixedEndIn T (U.lower ∩ T) := by
  induction trace with
  | nil _ =>
      intro _ keep noBottom
      exact ⟨by simp, Finset.Subset.refl _, keep, noBottom⟩
  | @cons S mid next T cut n phaseSteps rest cuts subset anchor first head sweep
      _ cleanup _ tail ih =>
      intro _ keep _
      have focus : M.proposition1218StageTwoLiveFocus S (U.lower ∩ S) n ⊆ B :=
        fun _ member => hA (Finset.mem_inter.mp (anchor.focus_subset member)).1
      obtain ⟨phaseCuts, midSubset, midKeep⟩ := p1218_closureBarrier_phaseTrace
        hpath hreg hnoTwo hbond forest hno hB hBne connected boundaryFour
        Finset.inter_subset_left focus sweep subset keep
      obtain ⟨cleanCuts, nextSubset, nextKeep⟩ := p1218_closureBarrier_cleanup
        hpath hacyclic hreg hnoTwo hbond forest hno hB hBne connected boundaryFour
        oldThree (Finset.inter_subset_left.trans Finset.inter_subset_left)
        cleanup (midSubset.trans subset) midKeep
      have phaseNoBottom := (p1218_phaseTrace_noBottom hpath hacyclic hreg htop hbottom
        (p1218_noReverse_restrictTo subset hno) anchor first head sweep).2
      have nextNoBottom := p1218_cleanupTrace_noBottom hpath hacyclic hreg htop hbottom
        cleanup phaseNoBottom
      have lowerEq : (U.lower ∩ S) ∩ next = U.lower ∩ next := by
        ext a
        simp only [Finset.mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩,
          fun h => ⟨⟨h.1, midSubset (nextSubset h.2)⟩, h.2⟩⟩
      change M.NoCBottomFixedEndIn next ((U.lower ∩ S) ∩ next) at nextNoBottom
      rw [lowerEq] at nextNoBottom
      obtain ⟨restCuts, finalSubset, finalKeep, finalNoBottom⟩ :=
        ih (nextSubset.trans (midSubset.trans subset)) nextKeep nextNoBottom
      refine ⟨?_, finalSubset.trans (nextSubset.trans midSubset), finalKeep, finalNoBottom⟩
      intro sa member
      rcases List.mem_append.mp member with member | member
      · rcases List.mem_append.mp member with member | member
        · exact phaseCuts sa member
        · exact cleanCuts sa member
      · exact restCuts sa member

/-- The already recorded first phase, its cleanup, and the already
recorded region continuation remove exactly the original good closure.
This endpoint is before single-component DOWN; every cut and both sides
of the equality refer to the same cycle-entry whole state and lower layer. -/
theorem p1218_region_prefix_closure
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A B : Finset M.Atom} {n : M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (ready : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    (first : M.proposition1218StageTwoFirstCut U n B)
    {P I Q : M.proposition1217Run} {cuts : List M.Atom}
    (head : P.steps.head? = some (U.state, B))
    (sweep : M.proposition1218StageTwoPhaseTrace U.lower
      (M.proposition1218StageTwoLiveFocus U.state U.lower n)
      U.state P.steps P.remaining)
    (cleanup : M.Section15MaintrDegreeTwoRun (U.lower ∩ P.remaining)
      P.remaining cuts I.remaining)
    (isteps : I.steps = P.steps ++ M.proposition1218DegreeTwoSteps P.remaining cuts)
    (regions : M.proposition1218StageTwoRegionTrace U A I.remaining Q.steps Q.remaining)
    (regionDone : A ∩ Q.remaining = ∅)
    (regionTerminal : ∀ a ∈ U.lower ∩ Q.remaining, M.degreeIn Q.remaining a ≠ 2) :
    Q.remaining = U.state \ M.proposition1218StageTwoGoodClosure U.state U.lower A ∧
      (∀ sa ∈ I.steps ++ Q.steps,
        sa.2 ⊆ M.proposition1218StageTwoGoodClosure U.state U.lower A) ∧
      M.NoCBottomFixedEndIn Q.remaining (U.lower ∩ Q.remaining) := by
  classical
  let K := M.proposition1218StageTwoGoodClosure U.state U.lower A
  have anchor := p1218_nextAnchor_of_initialSelection selection
  have noBottom := p1218_nextAnchor_noBottom htop hbottom anchor
  have aLower : A ⊆ U.lower := selection.region.subsetLarge.trans
    (p1218_componentHull_subset U.state U.lower _)
  have nonempty : A.Nonempty := ⟨n, selection.anchor_mem⟩
  have closureLower : K ⊆ U.lower := p1218_goodClosure_subset aLower
  have closureNonempty : K.Nonempty := p1218_goodClosure_nonempty nonempty
  have closureConnected : ∀ x y : M.AtomIn K,
      M.proposition1218SameOvComponentWithin U.state K x y :=
    p1218_goodClosure_connected hpath selection.region.connected
  have boundaryFour : ∀ q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower K,
      M.degreeIn U.state q = 4 := by
    intro q member
    exact p1218_goodClosure_boundary_degree_four hpath hacyclic hreg htop hbottom
      (proposition1217_lower_subset_state U) noBottom ready member
  have oldThree : ∀ q ∈ U.lower, 3 ≤ M.degreeIn U.state q := by
    intro q member
    have lowerBound := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
      (proposition1217_lower_subset_state U member) member noBottom
    have notTwo := ready q member
    omega
  have aClosure : A ⊆ K := p1218_subset_goodClosure U.state U.lower A
  obtain ⟨phaseCuts, phaseSubset, phaseKeep⟩ := p1218_closureBarrier_phaseTrace
    hpath hreg hnoTwo hbond forest hno closureLower closureNonempty
    closureConnected boundaryFour (Finset.Subset.refl U.lower)
    (selection.focus_subset.trans aClosure) sweep
    (Finset.Subset.refl U.state) Finset.sdiff_subset
  obtain ⟨initialCuts, initialSubset, initialKeep⟩ := p1218_closureBarrier_cleanup
    hpath hacyclic hreg hnoTwo hbond forest hno closureLower closureNonempty
    closureConnected boundaryFour oldThree Finset.inter_subset_left cleanup phaseSubset phaseKeep
  have phaseNoBottom := (p1218_phaseTrace_noBottom hpath hacyclic hreg htop hbottom
    hno anchor first head sweep).2
  have initialNoBottom := p1218_cleanupTrace_noBottom hpath hacyclic hreg htop hbottom
    cleanup phaseNoBottom
  obtain ⟨regionCuts, finalSubset, finalKeep, finalNoBottom⟩ := p1218_regionTrace_closureBarrier
    hpath hacyclic hreg htop hbottom hnoTwo hbond forest hno closureLower closureNonempty
    closureConnected boundaryFour oldThree aClosure regions
    (initialSubset.trans phaseSubset) initialKeep initialNoBottom
  have totalSubset := finalSubset.trans (initialSubset.trans phaseSubset)
  have absorbed : K ∩ Q.remaining = ∅ := p1218_goodClosure_absorbed
    hpath hacyclic hreg htop hbottom totalSubset regionDone finalNoBottom regionTerminal
  refine ⟨Finset.Subset.antisymm ?_ finalKeep, ?_, finalNoBottom⟩
  · intro a member
    refine Finset.mem_sdiff.mpr ⟨totalSubset member, ?_⟩
    intro inClosure
    have impossible := Finset.mem_inter.mpr ⟨inClosure, member⟩
    rw [absorbed] at impossible
    exact Finset.notMem_empty a impossible
  · intro sa member
    rcases List.mem_append.mp member with member | member
    · rw [isteps] at member
      rcases List.mem_append.mp member with member | member
      · exact phaseCuts sa member
      · exact initialCuts sa member
    · exact regionCuts sa member

end Boltzmann.Molecule.RawIncidence
