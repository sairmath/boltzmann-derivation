module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoCycleClosure

/-!
# Actual region actions and the first cut meeting a whole segment

The region action retains the selected atom, the current lower partner
search and its negative singleton test. Cleanup remains a separate source
branch. The action is read from the supplied phase and region traces on
exactly their recorded whole states.

First touch is defined on every atom of the specified set, including all
intermediate O atoms of a maximal segment. The chronological decomposition
uses the original partial Run and creates no replacement execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A chain first meets a finite atom set at a genuine recorded cut.
Before that cut, every member of the set present initially still survives. -/
theorem p1218_firstTouch_of_chain (K : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) (start : Finset M.Atom)
    (chain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = start)
    (hit : (K ∩ (start \ M.proposition1217Remaining start steps)).Nonempty) :
    ∃ before sa after, steps = before ++ sa :: after ∧
      (sa.2 ∩ K).Nonempty ∧ (∀ sb ∈ before, Disjoint sb.2 K) ∧
      sa.1 = M.proposition1217Remaining start before ∧ K ∩ start ⊆ sa.1 := by
  classical
  induction steps generalizing start with
  | nil => simp [proposition1217Remaining] at hit
  | cons sa rest ih =>
      have state : sa.1 = start := head sa (by simp)
      by_cases touch : (sa.2 ∩ K).Nonempty
      · refine ⟨[], sa, rest, rfl, touch, by simp, state, ?_⟩
        simpa only [state] using (Finset.inter_subset_right : K ∩ start ⊆ start)
      · have disjoint : Disjoint sa.2 K := by
          apply Finset.disjoint_left.mpr
          intro a cut member
          exact touch ⟨a, Finset.mem_inter.mpr ⟨cut, member⟩⟩
        obtain ⟨link, tailChain⟩ := List.isChain_cons.mp chain
        have tailHead : ∀ sb ∈ rest.head?, sb.1 = start \ sa.2 := by
          intro sb member
          exact (link sb member).trans (congrArg (fun X => X \ sa.2) state)
        have tailHit : (K ∩ ((start \ sa.2) \
            M.proposition1217Remaining (start \ sa.2) rest)).Nonempty := by
          obtain ⟨a, member⟩ := hit
          obtain ⟨inK, survives⟩ := Finset.mem_inter.mp member
          obtain ⟨inStart, removed⟩ := Finset.mem_sdiff.mp survives
          refine ⟨a, Finset.mem_inter.mpr ⟨inK, Finset.mem_sdiff.mpr ⟨?_, removed⟩⟩⟩
          exact Finset.mem_sdiff.mpr ⟨inStart,
            fun cut => Finset.disjoint_left.mp disjoint cut inK⟩
        obtain ⟨before, sb, after, equal, meeting, prior, preState, survive⟩ :=
          ih (start \ sa.2) tailChain tailHead tailHit
        refine ⟨sa :: before, sb, after, ?_, meeting, ?_, preState, ?_⟩
        · simp only [List.cons_append, equal]
        · intro sc member
          rcases List.mem_cons.mp member with rfl | member
          · exact disjoint
          · exact prior sc member
        · intro a member
          obtain ⟨inK, inStart⟩ := Finset.mem_inter.mp member
          exact survive (Finset.mem_inter.mpr ⟨inK,
            Finset.mem_sdiff.mpr ⟨inStart,
              fun cut => Finset.disjoint_left.mp disjoint cut inK⟩⟩)

/-- First touch for an arbitrary partial original Run, at its own start. -/
theorem p1218_run_firstTouch (R : M.proposition1217Run) (K : Finset M.Atom)
    (hit : (K ∩ (R.start \ R.remaining)).Nonempty) :
    ∃ before sa after, R.steps = before ++ sa :: after ∧
      (sa.2 ∩ K).Nonempty ∧ (∀ sb ∈ before, Disjoint sb.2 K) ∧
      sa.1 = M.proposition1217Remaining R.start before ∧ K ∩ R.start ⊆ sa.1 :=
  p1218_firstTouch_of_chain K R.steps R.start R.chain R.head hit

/-- The whole original maximal segment is still intact at its first cut,
not merely the two atoms used to name that segment. -/
theorem p1218_run_segment_firstTouch (R : M.proposition1217Run) {e : M.Edge}
    (intact : M.SegmentIntact R.start e)
    (hit : (M.segmentAtoms e ∩ (R.start \ R.remaining)).Nonempty) :
    ∃ before sa after, R.steps = before ++ sa :: after ∧
      (sa.2 ∩ M.segmentAtoms e).Nonempty ∧
      (∀ sb ∈ before, Disjoint sb.2 (M.segmentAtoms e)) ∧
      sa.1 = M.proposition1217Remaining R.start before ∧ M.SegmentIntact sa.1 e := by
  obtain ⟨before, sa, after, equal, meeting, prior, state, survive⟩ :=
    p1218_run_firstTouch R (M.segmentAtoms e) hit
  exact ⟨before, sa, after, equal, meeting, prior, state,
    fun a member => survive (Finset.mem_inter.mpr ⟨member, intact member⟩)⟩

/-- The source branch of a region-prefix cut. The selected phase atom lies
in A, but its partner is searched for throughout the current lower layer. -/
inductive proposition1218StageTwoRegionAction (M : RawIncidence)
    (L A S : Finset M.Atom) : Finset M.Atom → Prop
  | single {m : M.Atom} (selected : m ∈ A) (member : m ∈ L ∩ S)
      (degree : M.degreeIn S m = 2 ∨ M.degreeIn S m = 3)
      (noPair : ¬ M.proposition1218StageTwoPhasePairable S (L ∩ S) m)
      (shape : M.PieceIsTwo S {m} ∨ M.PieceIsThree S {m}) :
      proposition1218StageTwoRegionAction M L A S {m}
  | pair {m k : M.Atom} (selected : m ∈ A) (member : m ∈ L ∩ S)
      (partner : k ∈ L ∩ S) (ne : k ≠ m)
      (degree : M.degreeIn S m = 3) (partnerDegree : M.degreeIn S k = 3)
      (adjacent : M.OvParentIn S k m ∨ M.OvParentIn S m k)
      (shape : M.PieceIsThirtyThreeA S {m, k}) :
      proposition1218StageTwoRegionAction M L A S {m, k}
  | cleanup {m : M.Atom} (member : m ∈ L ∩ S) (degree : M.degreeIn S m = 2)
      (shape : M.PieceIsTwo S {m}) :
      proposition1218StageTwoRegionAction M L A S {m}

/-- Enlarging the original selected carrier and identifying the same
current lower layer preserve the actual branch and its negative test. -/
theorem p1218_regionAction_transport {L L' A A' S B : Finset M.Atom}
    (lower : L ∩ S = L' ∩ S) (region : A ⊆ A')
    (action : M.proposition1218StageTwoRegionAction L A S B) :
    M.proposition1218StageTwoRegionAction L' A' S B := by
  cases action with
  | single selected member degree noPair shape =>
      rw [lower] at member noPair
      exact .single (region selected) member degree noPair shape
  | pair selected member partner ne degree partnerDegree adjacent shape =>
      rw [lower] at member partner
      exact .pair (region selected) member partner ne degree partnerDegree adjacent shape
  | cleanup member degree shape =>
      rw [lower] at member
      exact .cleanup member degree shape

/-- Every action removes only surviving atoms in the same lower layer. -/
theorem p1218_regionAction_subset {L A S B : Finset M.Atom}
    (action : M.proposition1218StageTwoRegionAction L A S B) : B ⊆ L ∩ S := by
  cases action with
  | single _ member _ _ _ => exact Finset.singleton_subset_iff.mpr member
  | pair _ member partner _ _ _ _ _ =>
      exact Finset.insert_subset_iff.mpr ⟨member, Finset.singleton_subset_iff.mpr partner⟩
  | cleanup member _ _ => exact Finset.singleton_subset_iff.mpr member

/-- The actual first branch supplies its region action directly. -/
theorem p1218_firstCut_regionAction
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD} {A B : Finset M.Atom} {n : M.Atom}
    (anchor : M.proposition1218StageTwoNextAnchor U A n)
    (first : M.proposition1218StageTwoFirstCut U n B) :
    M.proposition1218StageTwoRegionAction U.lower A U.state B := by
  have lower : n ∈ U.lower := (Finset.mem_filter.mp anchor.anchor_focus).1
  have member : n ∈ U.lower ∩ U.state := Finset.mem_inter.mpr
    ⟨lower, proposition1217_lower_subset_state U lower⟩
  have noBottom := p1218_nextAnchor_noBottom htop hbottom anchor
  cases first with
  | singleton noNeighbour =>
      refine .single anchor.anchor_mem member (Or.inr anchor.anchor_degree) ?_
        (Or.inr (M.pieceIsThree_of_degreeIn_eq_three hpath hreg anchor.anchor_degree))
      rintro ⟨_, k, hk, ne, degree, adjacent⟩
      exact noNeighbour ⟨k, (Finset.mem_inter.mp hk).1, ne, degree, adjacent⟩
  | @pair k partner ne degree adjacent =>
      have shape : M.PieceIsThirtyThreeA U.state {n, k} := by
        rcases adjacent with parent | child
        · have result := p1218_pieceIsThirtyThreeA_of_lower_ovParent hpath hacyclic
            hreg hnoTwo noBottom lower degree anchor.anchor_degree parent
          simpa only [Finset.pair_comm] using result
        · exact p1218_pieceIsThirtyThreeA_of_lower_ovParent hpath hacyclic hreg
            hnoTwo noBottom partner anchor.anchor_degree degree child
      exact .pair anchor.anchor_mem member
        (Finset.mem_inter.mpr ⟨partner, proposition1217_lower_subset_state U partner⟩)
        ne anchor.anchor_degree degree adjacent shape

/-- Every later step in a fixed-focus sweep retains its actual pair test. -/
theorem p1218_phaseStep_regionAction
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD} {A S B : Finset M.Atom} {n : M.Atom}
    (focus : M.proposition1218StageTwoLiveFocus U.state U.lower n ⊆ A)
    (anchorCut : n ∉ S)
    (inv : M.proposition1218StageTwoPhaseInvariant S (U.lower ∩ S)
      (M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ S))
    (step : M.proposition1218StageTwoPhaseStep S (U.lower ∩ S)
      (M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ S) B) :
    M.proposition1218StageTwoRegionAction U.lower A S B := by
  cases step with
  | @single m lowest noPair =>
      have member := inv.focus_subset lowest.1
      have lower := p1218_phase_two_le_degree hpath hacyclic hreg htop hbottom inv member
      have upper := p1218_phase_lowest_degree_le_three hpath htop hbottom anchorCut lowest
      have degree : M.degreeIn S m = 2 ∨ M.degreeIn S m = 3 := by omega
      refine .single (focus (Finset.mem_inter.mp lowest.1).1) member degree noPair ?_
      rcases degree with two | three
      · exact Or.inl (p1218_phase_singleton_two hpath hacyclic hreg inv member two)
      · exact Or.inr (M.pieceIsThree_of_degreeIn_eq_three hpath hreg three)
  | pair lowest degree partner ne partnerDegree adjacent =>
      exact .pair (focus (Finset.mem_inter.mp lowest.1).1) (inv.focus_subset lowest.1)
        partner ne degree partnerDegree adjacent
        (p1218_phase_pair_shape hpath hacyclic hreg hnoTwo inv lowest
          degree partner ne partnerDegree adjacent)

/-- The supplied tail is read without changing its original frozen focus. -/
theorem p1218_phaseTail_steps_action
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD} {A S T : Finset M.Atom} {n : M.Atom}
    (focus : M.proposition1218StageTwoLiveFocus U.state U.lower n ⊆ A)
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoPhaseTrace U.lower
      (M.proposition1218StageTwoLiveFocus U.state U.lower n) S steps T) :
    n ∉ S → M.proposition1218StageTwoPhaseInvariant S (U.lower ∩ S)
      (M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ S) →
      ∀ sa ∈ steps, M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2 := by
  induction trace with
  | nil _ => simp
  | cons step tail ih =>
      intro anchorCut inv
      have next := p1218_phaseStep_invariant hpath hreg htop hbottom inv step
      rw [p1218_phase_inter_cut, p1218_phase_inter_cut] at next
      have rest := ih (fun member => anchorCut (Finset.mem_sdiff.mp member).1) next
      intro sa member
      rcases List.mem_cons.mp member with rfl | member
      · exact p1218_phaseStep_regionAction hpath hacyclic hreg htop hbottom hnoTwo
          focus anchorCut inv step
      · exact rest sa member

/-- Recorded pre-states of a phase are subsets of that phase's actual entry. -/
theorem p1218_phaseTrace_states_subset {L F S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoPhaseTrace L F S steps T) :
    ∀ sa ∈ steps, sa.1 ⊆ S := by
  induction trace with
  | nil _ => simp
  | cons _ _ ih =>
      intro sa member
      rcases List.mem_cons.mp member with rfl | member
      · exact Finset.Subset.refl _
      · exact (ih sa member).trans Finset.sdiff_subset

/-- Peel the exact first recorded cut and retain the action of every later
step in that same sweep. -/
theorem p1218_phaseSweep_steps_action
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {A B T : Finset M.Atom} {n : M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (anchor : M.proposition1218StageTwoNextAnchor U A n)
    (first : M.proposition1218StageTwoFirstCut U n B)
    (head : steps.head? = some (U.state, B))
    (trace : M.proposition1218StageTwoPhaseTrace U.lower
      (M.proposition1218StageTwoLiveFocus U.state U.lower n) U.state steps T) :
    ∀ sa ∈ steps, M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2 := by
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
      have anchorCut : n ∉ U.state \ B :=
        fun member => (Finset.mem_sdiff.mp member).2 (p1218_firstCut_anchor_mem first)
      have tailActions := p1218_phaseTail_steps_action hpath hacyclic hreg htop hbottom
        hnoTwo anchor.focus_subset tail anchorCut inv
      intro sa member
      rcases List.mem_cons.mp member with rfl | member
      · exact p1218_firstCut_regionAction hpath hacyclic hreg htop hbottom hnoTwo anchor first
      · exact tailActions sa member

/-- Each recorded cleanup cut is its actual current degree-two singleton. -/
theorem p1218_cleanupSteps_regionAction
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {L A C S T : Finset M.Atom} (lower : C ⊆ L) {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun C S cuts T) :
    M.NoCBottomFixedEndIn S (C ∩ S) →
      ∀ sa ∈ M.proposition1218DegreeTwoSteps S cuts,
        M.proposition1218StageTwoRegionAction L A sa.1 sa.2 := by
  induction trace with
  | nil _ => simp [proposition1218DegreeTwoSteps]
  | @cons S T n rest member degree tail ih =>
      intro noBottom
      have next := p1218_cleanup_noBottom_step hpath hacyclic hreg htop hbottom
        noBottom member degree
      have actions := ih next
      intro sa entry
      change sa ∈ (S, {n}) :: M.proposition1218DegreeTwoSteps (S \ {n}) rest at entry
      rcases List.mem_cons.mp entry with rfl | entry
      · exact .cleanup
          (Finset.mem_inter.mpr ⟨lower (Finset.mem_inter.mp member).1,
            (Finset.mem_inter.mp member).2⟩) degree
          (p1218_noBottom_singleton_two hpath hacyclic hreg noBottom
            (Finset.mem_inter.mp member).2 member degree)
      · exact actions sa entry

/-- All later phases and cleanups retain the original A and current whole
state in their action records; only the phase-entry lower intersection is
transported along its proved chronological containment. -/
theorem p1218_regionTrace_steps_action
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {A S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoRegionTrace U A S steps T) :
    ∀ sa ∈ steps, M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2 := by
  induction trace with
  | nil _ => simp
  | @cons S mid next T B n phaseSteps rest cuts subset anchor first head sweep
      _ cleanup _ tail ih =>
      have phaseActions := p1218_phaseSweep_steps_action hpath hacyclic hreg htop hbottom
        hnoTwo (p1218_noReverse_restrictTo subset hno) anchor first head sweep
      have phaseNoBottom := (p1218_phaseTrace_noBottom hpath hacyclic hreg htop hbottom
        (p1218_noReverse_restrictTo subset hno) anchor first head sweep).2
      have cleanInitial : M.NoCBottomFixedEndIn mid (((U.lower ∩ S) ∩ mid) ∩ mid) := by
        simpa only [p1218_restrictTo_lower, Finset.inter_assoc, Finset.inter_self]
          using phaseNoBottom
      have cleanupActions := p1218_cleanupSteps_regionAction hpath hacyclic hreg htop hbottom
        (A := A) (Finset.inter_subset_left.trans Finset.inter_subset_left) cleanup cleanInitial
      intro sa member
      rcases List.mem_append.mp member with member | member
      · rcases List.mem_append.mp member with member | member
        · have currentSubset := p1218_phaseTrace_states_subset sweep sa member
          have lowerEq : (U.lower ∩ S) ∩ sa.1 = U.lower ∩ sa.1 := by
            ext a
            simp only [Finset.mem_inter]
            exact ⟨fun h => ⟨h.1.1, h.2⟩,
              fun h => ⟨⟨h.1, currentSubset h.2⟩, h.2⟩⟩
          exact p1218_regionAction_transport lowerEq Finset.inter_subset_left
            (phaseActions sa member)
        · exact cleanupActions sa member
      · exact ih sa member

/-- The literal original I followed by Q, with every cut's actual source
branch. The theorem reads the existing records and constructs no new run. -/
theorem p1218_region_prefix_steps_action
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {A B : Finset M.Atom} {n : M.Atom}
    (anchor : M.proposition1218StageTwoNextAnchor U A n)
    (first : M.proposition1218StageTwoFirstCut U n B)
    {P I Q : M.proposition1217Run} {cuts : List M.Atom}
    (head : P.steps.head? = some (U.state, B))
    (sweep : M.proposition1218StageTwoPhaseTrace U.lower
      (M.proposition1218StageTwoLiveFocus U.state U.lower n)
      U.state P.steps P.remaining)
    (cleanup : M.Section15MaintrDegreeTwoRun (U.lower ∩ P.remaining)
      P.remaining cuts I.remaining)
    (isteps : I.steps = P.steps ++ M.proposition1218DegreeTwoSteps P.remaining cuts)
    (regions : M.proposition1218StageTwoRegionTrace U A I.remaining Q.steps Q.remaining) :
    ∀ sa ∈ I.steps ++ Q.steps,
      M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2 := by
  have phaseActions := p1218_phaseSweep_steps_action hpath hacyclic hreg htop hbottom
    hnoTwo hno anchor first head sweep
  have phaseNoBottom := (p1218_phaseTrace_noBottom hpath hacyclic hreg htop hbottom
    hno anchor first head sweep).2
  have cleanInitial : M.NoCBottomFixedEndIn P.remaining
      ((U.lower ∩ P.remaining) ∩ P.remaining) := by
    simpa only [Finset.inter_assoc, Finset.inter_self] using phaseNoBottom
  have cleanupActions := p1218_cleanupSteps_regionAction hpath hacyclic hreg htop hbottom
    (A := A) Finset.inter_subset_left cleanup cleanInitial
  have regionActions := p1218_regionTrace_steps_action hpath hacyclic hreg htop hbottom
    hnoTwo hno regions
  intro sa member
  rcases List.mem_append.mp member with member | member
  · rw [isteps] at member
    rcases List.mem_append.mp member with member | member
    · exact phaseActions sa member
    · exact cleanupActions sa member
  · exact regionActions sa member

end Boltzmann.Molecule.RawIncidence
