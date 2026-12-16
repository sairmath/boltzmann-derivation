module

public import Boltzmann.Estimates.Prop1217ActualLinkedSegmentsGoodStep

/-!
# An already-cut linked partner supplies actual earlier history

The recorded chain orders states by inclusion. If a partner segment was
intact at entry but is broken at the current first cut, its actual first
cut strictly precedes the current step. That cut supplies a genuine live
port on the SAME tally. No shape assumption is made about this earlier
Option 1 piece; only the retained current first-cut shape is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem support_iff {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom)) (n : M.Atom) :
    n ∈ (q1217StepsCutTree M steps).support ↔ ∃ sa ∈ steps, n ∈ sa.2 := by
  induction steps with
  | nil => simp [q1217StepsCutTree]
  | cons sa rest ih => simp [q1217StepsCutTree, ih]

private theorem tree_order_pairwise {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom))
    (chain : steps.IsChain fun sa sb => sb.1 = sa.1 \ sa.2)
    (subset : ∀ sa ∈ steps, sa.2 ⊆ sa.1) :
    steps.Pairwise fun sa sb =>
      M.CutPrecedes (q1217StepsCutTree M steps) sa.2 sb.2 ∧ Disjoint sa.2 sb.1 ∧ sb.1 ⊆ sa.1 := by
  induction steps with
  | nil => exact List.Pairwise.nil
  | cons sa rest ih =>
    obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
    have subset' : ∀ sb ∈ rest, sb.2 ⊆ sb.1 :=
      fun sb member => subset sb (List.mem_cons_of_mem _ member)
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro sb member
      refine ⟨CutPrecedes.split (Finset.Subset.refl _) ?_, ?_, ?_⟩
      · intro n inPiece
        exact (support_iff rest n).mpr ⟨sb, member, inPiece⟩
      · rw [Finset.disjoint_left]
        intro n first second
        have alive := proposition1217_state_subset_of_mem tail subset' link member second
        exact (Finset.mem_sdiff.mp alive).2 first
      · exact (proposition1217_state_subset_of_mem tail subset' link member).trans Finset.sdiff_subset
    · exact (ih tail subset').imp fun h => ⟨CutPrecedes.fixed h.1, h.2⟩

private theorem compare_of_pairwise {α : Type*} {R : α → α → Prop} {xs : List α}
    (pairwise : xs.Pairwise R) {a b : α} (first : a ∈ xs) (second : b ∈ xs)
    (different : a ≠ b) : R a b ∨ R b a := by
  induction xs with
  | nil => simp at first
  | cons x rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp pairwise
    rcases List.mem_cons.mp first with sameA | inA
    · subst x
      exact Or.inl (head b (List.mem_of_ne_of_mem (Ne.symm different) second))
    · rcases List.mem_cons.mp second with sameB | inB
      · subst x
        exact Or.inr (head a inA)
      · exact ih tail inA inB

/-- Distinct recorded steps have actual tree order and nested current states. -/
theorem q1217_tally_steps_compare_states {M : RawIncidence} (T : M.proposition1217Tally)
    {sa sb : Finset M.Atom × Finset M.Atom} (first : sa ∈ T.steps) (second : sb ∈ T.steps)
    (different : sa ≠ sb) :
    (M.CutPrecedes (q1217StepsCutTree M T.steps) sa.2 sb.2 ∧ Disjoint sa.2 sb.1 ∧ sb.1 ⊆ sa.1) ∨
    (M.CutPrecedes (q1217StepsCutTree M T.steps) sb.2 sa.2 ∧ Disjoint sb.2 sa.1 ∧ sa.1 ⊆ sb.1) :=
  compare_of_pairwise (tree_order_pairwise T.steps T.chain T.piece_subset) first second different

/-- Brokenness at an actual current step constructs a strictly earlier
first-cut port with its true free/bond form. Its elementary shape is unrestricted. -/
theorem q1217_actual_broken_segment_prior
    {M : RawIncidence} (path : M.LinePathWellFormed) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally)
    (sa : Finset M.Atom × Finset M.Atom) (current : sa ∈ T.steps)
    (e : M.Edge) (nonempty : (M.segmentAtoms e).Nonempty)
    (initial : M.SegmentIntact T.start e) (broken : ¬ M.SegmentIntact sa.1 e) :
    ∃ sb ∈ T.steps, ∃ q : M.Port,
      M.CutPrecedes (q1217StepsCutTree M T.steps) sb.2 sa.2 ∧
      M.portAtom q ∈ sb.2 ∧ M.SameMaximalOvSegment e (M.portEdge q) ∧
      (M.piecePortForm sb.1 sb.2 q = .bond ∨ M.piecePortForm sb.1 sb.2 q = .nonemptyEnd .free) := by
  obtain ⟨_pre, sb, _post, n, q, _recorded, member, inPiece, _onSegment, owner, same, intact,
    _earlier, live, _history⟩ := q1217_actual_first_segment_cut path full D T e nonempty initial
  have different : sa ≠ sb := by
    intro equal
    exact broken (equal.symm ▸ intact)
  rcases q1217_tally_steps_compare_states T current member different with
    ⟨_order, _apart, subset⟩ | ⟨order, _apart, _subset⟩
  · exact False.elim (broken (intact.mono subset))
  · exact ⟨sb, member, q, order, owner ▸ inPiece, same, live⟩

/-- A retained first segment linked to an already-cut original partner
makes the actual current step good. The partner's prior witness is derived
from brokenness, even if the earlier Option 1 piece was Two. -/
theorem q1217_actual_broken_partner_good_step
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (links : InitialLinkData M) (T : M.proposition1217Tally)
    (sa : Finset M.Atom × Finset M.Atom) (current : sa ∈ T.steps)
    (first second : M.Edge) (intact : M.SegmentIntact sa.1 first)
    (hit : (sa.2 ∩ M.segmentAtoms first).Nonempty)
    (secondNonempty : (M.segmentAtoms second).Nonempty)
    (secondInitial : M.SegmentIntact T.start second) (broken : ¬ M.SegmentIntact sa.1 second)
    (linked : LinksEdges links first second)
    (shape : M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    (reductionOne : ∀ H : Finset M.Atom, H ⊆ T.start → ∀ B : Finset M.Atom, B ⊆ H →
      M.PieceIsThirtyThreeA H B → M.IsGoodPiece H B D) :
    M.IsGoodPiece sa.1 sa.2
      (q1217_actual_tally_splittingData (q1217_inherited_link_splittingData D links) T) := by
  obtain ⟨n, hit⟩ := hit
  obtain ⟨inPiece, onSegment⟩ := Finset.mem_inter.mp hit
  obtain ⟨p, owner, same⟩ := (M.mem_segmentAtoms first n).mp onSegment
  have singleton : M.IsGoodPiece sa.1 sa.2
      (q1217_actual_tally_splittingData (q1217_inherited_link_splittingData D links) T) ∨
      sa.2 = {n} ∧ (M.pieceDegree sa.1 sa.2 n = 3 ∨ M.pieceDegree sa.1 sa.2 n = 4) := by
    rcases shape with ⟨m, single, degree⟩ | ⟨m, single, degree⟩ | pair
    · have equal : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
      subst m
      exact Or.inr ⟨single, Or.inl degree⟩
    · have equal : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
      subst m
      exact Or.inr ⟨single, Or.inr degree⟩
    · apply Or.inl
      have good := reductionOne sa.1
        (proposition1217_state_subset_of_mem T.chain T.piece_subset T.head current)
        sa.2 (T.piece_subset sa current) pair
      have goodA : M.GoodThirtyThreeA sa.1 sa.2 D := by
        by_contra absent
        exact M.not_isNormalPiece_of_isGoodPiece good (Or.inr (Or.inr ⟨pair, absent⟩))
      exact Or.inr (Or.inl goodA)
  rcases singleton with good | ⟨single, degree⟩
  · exact good
  obtain ⟨sb, prior, q, earlier, priorOwner, sameQ, live⟩ :=
    q1217_actual_broken_segment_prior path full D T sa current second secondNonempty secondInitial broken
  exact q1217_actual_earlier_link_singleton_good path acyclic top bottom full
    (q1217_inherited_link_splittingData D links) T sa sb current prior earlier n single p q owner
    ((M.segmentIntact_congr sa.1 same).mp intact) priorOwner live degree
    ((linked.congr_left same).congr_right sameQ)

end Boltzmann.HardSphere
