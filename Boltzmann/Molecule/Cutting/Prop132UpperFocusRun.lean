module

public import Boltzmann.Molecule.Cutting.Prop132UpperCutGeometry
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseRun

/-!
# Actual finite 2CONNUP frozen-focus sweep

The source connection set and original upper descendant focus remain
fixed. Each recorded choice is highest among the surviving focus atoms
and uses the prescribed current-state pair test. Cardinal descent produces
the original elementary Run and the literal terminal UD partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Literal chronological steps of Definition13.1(4), with its focus frozen
and its original connection set unchanged throughout the trace. -/
inductive proposition132UpperFocusTrace (M : RawIncidence)
    (source : M.proposition1217UD) (F : Finset M.Atom) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom} (empty : F ∩ S = ∅) :
      proposition132UpperFocusTrace M source F S [] S
  | cons {S T B : Finset M.Atom} {m : M.Atom}
      {steps : List (Finset M.Atom × Finset M.Atom)}
      (highest : M.IsHighestIn (F ∩ S) m)
      (cut : M.proposition132UpperCut source S m B)
      (tail : proposition132UpperFocusTrace M source F (S \ B) steps T) :
      proposition132UpperFocusTrace M source F S ((S, B) :: steps) T

/-- Once the anchor is cut, the actual frozen-focus selection cannot
produce Four. The other possibilities retain their exact current shapes. -/
theorem p132_upper_focus_tail_shape
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {source base current : M.proposition1217UD} {n m : M.Atom} {B : Finset M.Atom}
    (baseNoReverse : ∀ a ∈ base.lower, ∀ b ∈ base.upper, ¬ M.Parent a b)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    (lower : current.lower = source.lower ∩ current.state)
    (anchorCut : n ∉ current.state)
    (inv : M.proposition132UpperPhaseGeometry current (M.proposition132UpperFocus base n ∩ current.state))
    (highest : M.IsHighestIn (M.proposition132UpperFocus base n ∩ current.state) m)
    (cut : M.proposition132UpperCut source current.state m B) :
    M.PieceIsTwo current.state B ∨ M.PieceIsThree current.state B ∨ M.PieceIsThirtyThreeA current.state B := by
  have member := inv.focus_subset highest.1
  have shape := p132_upper_cut_pieceShape path acyclic regular noTwo top bottom
    lower noReverse inv.lowerNoBottom inv.monoProperty member cut
  rcases shape with two | three | four | pair
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · have different : m ≠ n := fun equal => anchorCut
      (equal ▸ (Finset.mem_inter.mp highest.1).2)
    have bound := p132_highest_nonanchor_degree_le_three path top bottom baseNoReverse different highest
    cases cut with
    | single _ =>
        obtain ⟨a, singleton, degree⟩ := four
        have equal : a = m := Finset.singleton_inj.mp singleton.symm
        subst a
        rw [M.pieceDegree_eq_degreeIn path regular (Finset.mem_singleton_self m)] at degree
        omega
    | @pair k _ partner _ _ =>
        have kLower := p132_connection_lower_of_retained lower partner
        have different : m ≠ k := fun equal =>
          Finset.disjoint_left.mp current.disjoint_parts (equal ▸ member) kLower
        have count := M.card_eq_one_of_pieceIsFour four
        rw [Finset.card_pair different] at count
        omega
  · exact Or.inr (Or.inr pair)

/-- Cardinal descent constructs the entire tail, its original Run and
its exact final carriers. No terminal trace or numerical output is assumed. -/
theorem p132_upper_focus_tail_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (source base : M.proposition1217UD) (n : M.Atom)
    (baseNoReverse : ∀ a ∈ base.lower, ∀ b ∈ base.upper, ¬ M.Parent a b)
    (current : M.proposition1217UD)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    (lower : current.lower = source.lower ∩ current.state)
    (anchorCut : n ∉ current.state)
    (inv : M.proposition132UpperPhaseGeometry current (M.proposition132UpperFocus base n ∩ current.state)) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = current.state ∧ R.remaining = V.state ∧
      M.proposition132UpperFocusTrace source (M.proposition132UpperFocus base n) current.state R.steps V.state ∧
      V.state ⊆ current.state ∧ V.upper = current.upper ∩ V.state ∧ V.lower = current.lower ∩ V.state ∧
      M.proposition132UpperPhaseGeometry V (M.proposition132UpperFocus base n ∩ V.state) ∧
      M.proposition132UpperFocus base n ∩ V.state = ∅ ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount = 0 ∧ R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  suffices construction : ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = current.state ∧ R.remaining = V.state ∧
      M.proposition132UpperFocusTrace source (M.proposition132UpperFocus base n) current.state R.steps V.state ∧
      V.state ⊆ current.state ∧ V.upper = current.upper ∩ V.state ∧ V.lower = current.lower ∩ V.state ∧
      M.proposition132UpperPhaseGeometry V (M.proposition132UpperFocus base n ∩ V.state) ∧
      M.proposition132UpperFocus base n ∩ V.state = ∅ ∧
      ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 by
    obtain ⟨R, V, start, remaining, trace, subset, upper, lower, finalInv, empty, shapes⟩ := construction
    exact ⟨R, V, start, remaining, trace, subset, upper, lower, finalInv, empty, shapes,
      p1218_phase_run_counts R shapes⟩
  induction bound : current.state.card using Nat.strong_induction_on generalizing current with
  | h bound ih =>
      by_cases empty : M.proposition132UpperFocus base n ∩ current.state = ∅
      · refine ⟨M.p1218_emptyRun current.state, current, rfl, rfl, .nil empty,
          Finset.Subset.refl _, ?_, ?_, inv, empty, ?_⟩
        · exact (Finset.inter_eq_left.mpr (proposition1217_upper_subset_state current)).symm
        · exact (Finset.inter_eq_left.mpr (proposition1217_lower_subset_state current)).symm
        · simp [p1218_emptyRun]
      · obtain ⟨m, highest⟩ := M.exists_isHighestIn acyclic (Finset.nonempty_iff_ne_empty.mpr empty)
        obtain ⟨B, cut⟩ := p132_upper_cut_exists source current.state m
        have alive := (Finset.mem_inter.mp highest.1).2
        obtain ⟨mCut, inside⟩ := p132_upper_cut_members alive cut
        let next := current.afterFreeCut B
        have smaller : next.state.card < current.state.card := by
          change (current.state \ B).card < current.state.card
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
          exact ⟨m, alive, fun member => (Finset.mem_sdiff.mp member).2 mCut⟩
        have nextNoReverse : ∀ a ∈ next.lower, ∀ b ∈ next.upper, ¬ M.Parent a b := by
          intro a ha b hb
          exact noReverse a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
        have nextLower : next.lower = source.lower ∩ next.state := by
          change current.lower ∩ (current.state \ B) = source.lower ∩ (current.state \ B)
          rw [lower, Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.sdiff_subset]
        have nextInv := inv.after_upper_cut path acyclic regular noTwo top bottom lower noReverse highest cut
        rw [p1218_phase_inter_cut] at nextInv
        obtain ⟨Q, V, start, remaining, trace, subset, upper, lowerFinal, finalInv, exhausted, shapes⟩ :=
          ih next.state.card (by omega) next nextNoReverse nextLower
            (fun member => anchorCut (Finset.mem_sdiff.mp member).1) nextInv rfl
        have shape := p132_upper_focus_tail_shape path acyclic regular noTwo top bottom
          baseNoReverse noReverse lower anchorCut inv highest cut
        have elementary := p1218_phase_shape_elementary shape
        let R := M.p1218_prependPiece current.state B Q start inside elementary
        have rest : R.remaining = Q.remaining :=
          p1218_prependPiece_remaining current.state B Q start inside elementary
        refine ⟨R, V, rfl, rest.trans remaining, .cons highest cut trace,
          subset.trans Finset.sdiff_subset, ?_, ?_, finalInv, exhausted, ?_⟩
        · calc V.upper = (current.upper ∩ next.state) ∩ V.state := upper
            _ = current.upper ∩ V.state := by rw [Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
        · calc V.lower = (current.lower ∩ next.state) ∩ V.state := lowerFinal
            _ = current.lower ∩ V.state := by rw [Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
        · intro sa member
          change sa ∈ (current.state, B) :: Q.steps at member
          exact (List.mem_cons.mp member).elim (fun equal => equal ▸ shape) (shapes sa)

end Boltzmann.Molecule.RawIncidence
