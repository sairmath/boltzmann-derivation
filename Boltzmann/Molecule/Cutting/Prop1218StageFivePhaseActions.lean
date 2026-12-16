module

public import Boltzmann.Molecule.Cutting.Prop1218StageFivePhaseComplete
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFirstTouch

/-!
# The actual upper sweep supplies direction-independent region actions

The existing action relation records selected atoms, whole-state degrees,
the actual negative pair test and piece shapes. It imposes no choice order
or boundary orientation. The highest-first upper trace supplies those same
facts directly, while its own invariant proves the terminal no-C-top.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A later upper step retains its real whole-state partner test. -/
theorem p1218_stageFive_phaseStep_regionAction
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {L A S₀ S B : Finset M.Atom} {n : M.Atom}
    (subset : S ⊆ L) (focus : M.proposition1218StageFiveLiveFocus S₀ n ⊆ A)
    (anchorCut : n ∉ S)
    (inv : M.proposition1218StageFivePhaseInvariant S
      (M.proposition1218StageFiveLiveFocus S₀ n ∩ S))
    (step : M.proposition1218StageFivePhaseStep S
      (M.proposition1218StageFiveLiveFocus S₀ n ∩ S) B) :
    M.proposition1218StageTwoRegionAction L A S B := by
  classical
  cases step with
  | @single m highest noPair =>
      have alive := (Finset.mem_inter.mp highest.1).2
      have lower := p1218_stageFive_phase_two_le_degree path acyclic regular top bottom
        inv highest.1
      have upper := p1218_stageFive_phase_highest_degree_le_three path top bottom
        anchorCut highest
      refine .single (focus (Finset.mem_inter.mp highest.1).1)
        (Finset.mem_inter.mpr ⟨subset alive, alive⟩) (by omega) ?_ ?_
      · rintro ⟨degree, k, member, ne, partnerDegree, adjacent⟩
        exact noPair ⟨degree, k, (Finset.mem_inter.mp member).2, ne, partnerDegree, adjacent⟩
      · by_cases two : M.degreeIn S m = 2
        · exact Or.inl (p1218_stageFive_phase_singleton_two path acyclic regular inv highest.1 two)
        · exact Or.inr (M.pieceIsThree_of_degreeIn_eq_three path regular (by omega))
  | @pair m k highest degree alive ne partnerDegree adjacent =>
      have selectedAlive := (Finset.mem_inter.mp highest.1).2
      exact .pair (focus (Finset.mem_inter.mp highest.1).1)
        (Finset.mem_inter.mpr ⟨subset selectedAlive, selectedAlive⟩)
        (Finset.mem_inter.mpr ⟨subset alive, alive⟩) ne degree partnerDegree adjacent
        (p1218_stageFive_phase_pair_shape path acyclic regular noTwo
          inv highest degree alive partnerDegree adjacent)

/-- Replay the given tail, preserving both its actions and its upper invariant. -/
theorem p1218_stageFive_phaseTail_regionActions
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {L A S₀ S T : Finset M.Atom} {n : M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (focus : M.proposition1218StageFiveLiveFocus S₀ n ⊆ A)
    (trace : M.proposition1218StageFivePhaseTrace
      (M.proposition1218StageFiveLiveFocus S₀ n) S steps T)
    (subset : S ⊆ L) (anchorCut : n ∉ S)
    (inv : M.proposition1218StageFivePhaseInvariant S
      (M.proposition1218StageFiveLiveFocus S₀ n ∩ S)) :
    (∀ sa ∈ steps, M.proposition1218StageTwoRegionAction L A sa.1 sa.2) ∧
      T ⊆ S ∧ M.NoCTopFixedEndIn T T := by
  classical
  induction trace with
  | nil empty => exact ⟨by simp, Finset.Subset.refl _, inv.noTop_of_focus_empty empty⟩
  | @cons S T B steps step tail ih =>
      have nextInv := p1218_stageFive_phaseStep_invariant path regular top bottom inv step
      rw [p1218_phase_inter_cut] at nextInv
      obtain ⟨actions, remaining, noTop⟩ := ih (Finset.sdiff_subset.trans subset)
        (fun member => anchorCut (Finset.mem_sdiff.mp member).1) nextInv
      refine ⟨?_, remaining.trans Finset.sdiff_subset, noTop⟩
      intro sa member
      rcases List.mem_cons.mp member with rfl | member
      · exact p1218_stageFive_phaseStep_regionAction path acyclic regular top bottom noTwo
          subset focus anchorCut inv step
      · exact actions sa member

/-- The recorded first upper cut supplies the same action without changing
its chosen partner or its singleton negative test. -/
theorem p1218_stageFive_firstCut_regionAction
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {L A S B : Finset M.Atom} {n : M.Atom}
    (subset : S ⊆ L) (selected : n ∈ A) (alive : n ∈ S)
    (noTop : M.NoCTopFixedEndIn S S) (degree : M.degreeIn S n = 3)
    (cut : M.proposition1218StageFiveFirstCut S n B) :
    M.proposition1218StageTwoRegionAction L A S B := by
  classical
  cases cut with
  | single noNeighbour =>
      refine .single selected (Finset.mem_inter.mpr ⟨subset alive, alive⟩) (Or.inr degree) ?_
        (Or.inr (M.pieceIsThree_of_degreeIn_eq_three path regular degree))
      rintro ⟨_, k, member, ne, partnerDegree, adjacent⟩
      exact noNeighbour ⟨k, (Finset.mem_inter.mp member).2, ne, partnerDegree, adjacent⟩
  | @pair k member ne partnerDegree adjacent =>
      refine .pair selected (Finset.mem_inter.mpr ⟨subset alive, alive⟩)
        (Finset.mem_inter.mpr ⟨subset member, member⟩) ne degree partnerDegree adjacent ?_
      rcases adjacent with parent | child
      · rw [Finset.pair_comm]
        exact p1218_pieceIsThirtyThreeA_of_upper_ovParent path acyclic regular noTwo
          noTop partnerDegree degree parent
      · exact p1218_pieceIsThirtyThreeA_of_upper_ovParent path acyclic regular noTwo
          noTop degree partnerDegree child

/-- Read the existing first-cut head and sweep; construct no replacement Run. -/
theorem p1218_stageFive_phase_regionActions
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {L A S T B : Finset M.Atom} {n : M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (subset : S ⊆ L) (selected : n ∈ A) (alive : n ∈ S)
    (focus : M.proposition1218StageFiveLiveFocus S n ⊆ A)
    (noTop : M.NoCTopFixedEndIn S S) (degree : M.degreeIn S n = 3)
    (fullFocus : ∀ m ∈ M.proposition1218StageFiveLiveFocus S n \ {n}, M.degreeIn S m = 4)
    (cut : M.proposition1218StageFiveFirstCut S n B)
    (head : steps.head? = some (S, B))
    (trace : M.proposition1218StageFivePhaseTrace
      (M.proposition1218StageFiveLiveFocus S n) S steps T) :
    (∀ sa ∈ steps, M.proposition1218StageTwoRegionAction L A sa.1 sa.2) ∧
      T ⊆ S ∧ M.NoCTopFixedEndIn T T := by
  classical
  cases trace with
  | nil _ => simp at head
  | @cons S T B' rest step tail =>
      have same : B' = B := by simpa only [List.head?_cons, Option.some.injEq, Prod.mk.injEq,
        true_and] using head
      subst B'
      have inside : M.proposition1218StageFiveLiveFocus S n ⊆ S :=
        fun a member => (Finset.mem_filter.mp member).1
      have nCut : n ∈ B := by cases cut <;> simp
      have anchorCut : n ∉ S \ B := fun member => (Finset.mem_sdiff.mp member).2 nCut
      have inv : M.proposition1218StageFivePhaseInvariant (S \ B)
          (M.proposition1218StageFiveLiveFocus S n ∩ (S \ B)) := by
        rw [p1218_phase_inter_cut_of_subset inside]
        exact p1218_stageFive_phaseInvariant_after_firstCut path acyclic regular top bottom
          noTop alive fullFocus cut
      obtain ⟨actions, remaining, finalNoTop⟩ := p1218_stageFive_phaseTail_regionActions
        path acyclic regular top bottom noTwo focus tail
        (Finset.sdiff_subset.trans subset) anchorCut inv
      refine ⟨?_, remaining.trans Finset.sdiff_subset, finalNoTop⟩
      intro sa member
      rcases List.mem_cons.mp member with rfl | member
      · exact p1218_stageFive_firstCut_regionAction path acyclic regular noTwo
          subset selected alive noTop degree cut
      · exact actions sa member

end Boltzmann.Molecule.RawIncidence
