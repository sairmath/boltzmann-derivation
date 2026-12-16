module

public import Boltzmann.Molecule.Cutting.Prop1218StageFivePhaseMono
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseRun

/-!
# Finite fixed-focus upper sweep in the original whole-state Run

At each step choose a highest surviving member of the original live focus.
When it and a current whole-state ov-neighbour both have degree three,
cut that pair; otherwise cut the singleton. The local geometry proves
all shapes and each next invariant. Cardinal descent produces the finite
trace and Run, with no assumed selector, termination or output counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- An actual step tests the selected degree and whole-state neighbours. -/
inductive proposition1218StageFivePhaseStep (M : RawIncidence)
    (S F : Finset M.Atom) : Finset M.Atom → Prop
  | single {m : M.Atom} (highest : M.IsHighestIn F m)
      (noPair : ¬ (M.degreeIn S m = 3 ∧ M.HasDegThreeOvNeighbour S m)) :
      proposition1218StageFivePhaseStep M S F {m}
  | pair {m k : M.Atom} (highest : M.IsHighestIn F m)
      (degree : M.degreeIn S m = 3) (member : k ∈ S) (ne : k ≠ m)
      (partnerDegree : M.degreeIn S k = 3)
      (adjacent : M.OvParentIn S k m ∨ M.OvParentIn S m k) :
      proposition1218StageFivePhaseStep M S F {m, k}

/-- The initial focus stays fixed and is intersected with each whole state. -/
inductive proposition1218StageFivePhaseTrace (M : RawIncidence)
    (F : Finset M.Atom) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom} (empty : F ∩ S = ∅) :
      proposition1218StageFivePhaseTrace M F S [] S
  | cons {S T B : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
      (step : M.proposition1218StageFivePhaseStep S (F ∩ S) B)
      (tail : proposition1218StageFivePhaseTrace M F (S \ B) steps T) :
      proposition1218StageFivePhaseTrace M F S ((S, B) :: steps) T

/-- Both pair orientations have exact 33A shape in the whole current state. -/
theorem p1218_stageFive_phase_pair_shape
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {S F : Finset M.Atom} (inv : M.proposition1218StageFivePhaseInvariant S F)
    {m k : M.Atom} (highest : M.IsHighestIn F m)
    (degree : M.degreeIn S m = 3) (alive : k ∈ S)
    (partnerDegree : M.degreeIn S k = 3)
    (adjacent : M.OvParentIn S k m ∨ M.OvParentIn S m k) :
    M.PieceIsThirtyThreeA S {m, k} := by
  classical
  rcases adjacent with parent | child
  · have outside : k ∉ F := fun member => highest.2 k member
      (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent))
    rw [Finset.pair_comm]
    exact p1218_pieceIsThirtyThreeA_of_upper_ovParent_in path acyclic regular noTwo
      inv.noTop (Finset.mem_sdiff.mpr ⟨alive, outside⟩) partnerDegree degree parent
  · exact p1218_pieceIsThirtyThreeA_of_lower_ovParent path acyclic regular noTwo
      inv.noBottom (inv.closed m highest.1 k alive child) degree partnerDegree child

/-- Every step removes at least one current atom. -/
theorem p1218_stageFive_phaseStep_subset_nonempty {S F B : Finset M.Atom}
    (inside : F ⊆ S) (step : M.proposition1218StageFivePhaseStep S F B) :
    B ⊆ S ∧ B.Nonempty := by
  classical
  cases step with
  | @single m highest _ =>
      exact ⟨Finset.singleton_subset_iff.mpr (inside highest.1), by simp⟩
  | @pair m k highest _ member _ _ _ =>
      exact ⟨Finset.insert_subset_iff.mpr
        ⟨inside highest.1, Finset.singleton_subset_iff.mpr member⟩, by simp⟩

/-- Acyclicity and the current pair test supply a next source step. -/
theorem p1218_stageFive_phaseStep_exists (acyclic : M.ParentAcyclic)
    (S F : Finset M.Atom) (nonempty : F.Nonempty) :
    ∃ B, M.proposition1218StageFivePhaseStep S F B := by
  classical
  obtain ⟨m, highest⟩ := M.exists_isHighestIn acyclic nonempty
  by_cases pairable : M.degreeIn S m = 3 ∧ M.HasDegThreeOvNeighbour S m
  · obtain ⟨degree, k, member, ne, partnerDegree, adjacent⟩ := pairable
    exact ⟨{m, k}, .pair highest degree member ne partnerDegree adjacent⟩
  · exact ⟨{m}, .single highest pairable⟩

/-- Each actual source step preserves the geometric invariant. -/
theorem p1218_stageFive_phaseStep_invariant
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S F B : Finset M.Atom} (inv : M.proposition1218StageFivePhaseInvariant S F)
    (step : M.proposition1218StageFivePhaseStep S F B) :
    M.proposition1218StageFivePhaseInvariant (S \ B) (F \ B) := by
  apply inv.after_cut
  cases step with
  | single highest _ => exact p1218_stageFive_phase_singleton_mono path inv highest
  | pair highest _ member _ degree adjacent =>
      exact p1218_stageFive_phase_pair_mono path regular top bottom inv highest member degree adjacent

/-- Original live paths exclude Four after the anchor is removed. -/
theorem p1218_stageFive_phaseStep_shape
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {S₀ S B : Finset M.Atom} {n : M.Atom} (anchorCut : n ∉ S)
    (inv : M.proposition1218StageFivePhaseInvariant S
      (M.proposition1218StageFiveLiveFocus S₀ n ∩ S))
    (step : M.proposition1218StageFivePhaseStep S
      (M.proposition1218StageFiveLiveFocus S₀ n ∩ S) B) :
    M.PieceIsTwo S B ∨ M.PieceIsThree S B ∨ M.PieceIsThirtyThreeA S B := by
  classical
  cases step with
  | @single m highest _ =>
      have lower := p1218_stageFive_phase_two_le_degree path acyclic regular top bottom inv highest.1
      have upper := p1218_stageFive_phase_highest_degree_le_three path top bottom anchorCut highest
      by_cases two : M.degreeIn S m = 2
      · exact Or.inl (p1218_stageFive_phase_singleton_two path acyclic regular inv highest.1 two)
      · exact Or.inr (Or.inl (M.pieceIsThree_of_degreeIn_eq_three path regular (by omega)))
  | pair highest degree member _ partnerDegree adjacent =>
      exact Or.inr (Or.inr (p1218_stageFive_phase_pair_shape path acyclic regular noTwo
        inv highest degree member partnerDegree adjacent))

/-- A highest ambient choice is permitted in the current live order. -/
theorem p1218_stageFive_phase_highest_live {S F : Finset M.Atom} {m : M.Atom}
    (highest : M.IsHighestIn F m) :
    ∀ a ∈ F, ¬ Relation.TransGen (M.proposition1218LiveParent S) a m := by
  intro a member live
  exact highest.2 a member (p1218_precedes_of_liveDown live)

/-- Strict descent on the actual remaining state constructs the complete
frozen-focus tail, together with its terminal geometry and original counts. -/
theorem proposition1218_stageFive_phase_tail_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (S₀ : Finset M.Atom) (n : M.Atom) (S : Finset M.Atom) (anchorCut : n ∉ S)
    (inv : M.proposition1218StageFivePhaseInvariant S
      (M.proposition1218StageFiveLiveFocus S₀ n ∩ S)) :
    ∃ R : M.proposition1217Run,
      R.start = S ∧
      M.proposition1218StageFivePhaseTrace (M.proposition1218StageFiveLiveFocus S₀ n)
        S R.steps R.remaining ∧
      R.remaining ⊆ S ∧
      M.proposition1218StageFivePhaseInvariant R.remaining
        (M.proposition1218StageFiveLiveFocus S₀ n ∩ R.remaining) ∧
      M.proposition1218StageFiveLiveFocus S₀ n ∩ R.remaining = ∅ ∧
      M.NoCTopFixedEndIn R.remaining R.remaining ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  suffices construction : ∃ R : M.proposition1217Run,
      R.start = S ∧
      M.proposition1218StageFivePhaseTrace (M.proposition1218StageFiveLiveFocus S₀ n)
        S R.steps R.remaining ∧ R.remaining ⊆ S ∧
      M.proposition1218StageFivePhaseInvariant R.remaining
        (M.proposition1218StageFiveLiveFocus S₀ n ∩ R.remaining) ∧
      M.proposition1218StageFiveLiveFocus S₀ n ∩ R.remaining = ∅ ∧
      ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2 by
    obtain ⟨R, start, trace, subset, finalInv, empty, shapes⟩ := construction
    exact ⟨R, start, trace, subset, finalInv, empty, finalInv.noTop_of_focus_empty empty,
      shapes, p1218_phase_run_counts R shapes⟩
  induction bound : S.card using Nat.strong_induction_on generalizing S with
  | h bound ih =>
      by_cases empty : M.proposition1218StageFiveLiveFocus S₀ n ∩ S = ∅
      · exact ⟨M.p1218_emptyRun S, rfl, .nil empty, Finset.Subset.refl S,
          inv, empty, by simp [p1218_emptyRun]⟩
      · obtain ⟨B, step⟩ := p1218_stageFive_phaseStep_exists acyclic S
          (M.proposition1218StageFiveLiveFocus S₀ n ∩ S) (Finset.nonempty_iff_ne_empty.mpr empty)
        obtain ⟨inside, nonempty⟩ := p1218_stageFive_phaseStep_subset_nonempty inv.focus_subset step
        have smaller : (S \ B).card < S.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
          obtain ⟨a, member⟩ := nonempty
          exact ⟨a, inside member, fun h => (Finset.mem_sdiff.mp h).2 member⟩
        have nextInv := p1218_stageFive_phaseStep_invariant path regular top bottom inv step
        rw [p1218_phase_inter_cut] at nextInv
        obtain ⟨Q, start, trace, subset, finalInv, exhausted, shapes⟩ :=
          ih (S \ B).card (by omega) (S \ B)
            (fun member => anchorCut (Finset.mem_sdiff.mp member).1) nextInv rfl
        have shape := p1218_stageFive_phaseStep_shape path acyclic regular top bottom noTwo
          anchorCut inv step
        have elementary := p1218_phase_shape_elementary shape
        let R := M.p1218_prependPiece S B Q start inside elementary
        have rest : R.remaining = Q.remaining :=
          p1218_prependPiece_remaining S B Q start inside elementary
        refine ⟨R, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [rest]
          exact .cons step trace
        · rw [rest]
          exact fun a member => (Finset.mem_sdiff.mp (subset member)).1
        · simpa only [rest] using finalInv
        · simpa only [rest] using exhausted
        · intro sa member
          change sa ∈ (S, B) :: Q.steps at member
          rcases List.mem_cons.mp member with rfl | member
          · exact shape
          · exact shapes sa member

end Boltzmann.Molecule.RawIncidence
