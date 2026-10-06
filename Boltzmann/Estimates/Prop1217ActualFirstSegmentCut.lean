module

public import Boltzmann.Estimates.Prop1217ActualTallyPhysicalHistory

/-!
# The actual first cut on a retained maximal ov-segment

Completeness and the recorded chain construct the first step meeting a
nonempty surviving set. Every atom of that set survives until this step.
For an intact original segment this proves its first-cut port is free or
a bond, and records exactly that port in the same tally's actual history.
Neither a cut-atom choice nor a history witness is supplied externally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem first_touch {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom)) (start A : Finset M.Atom)
    (chain : steps.IsChain fun sa sb => sb.1 = sa.1 \ sa.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = start)
    (complete : M.proposition1217Remaining start steps = ∅)
    (nonempty : A.Nonempty) (inside : A ⊆ start) :
    ∃ pre sa post, steps = pre ++ sa :: post ∧ A ⊆ sa.1 ∧
      (sa.2 ∩ A).Nonempty ∧ ∀ sb ∈ pre, Disjoint sb.2 A := by
  induction steps generalizing start with
  | nil =>
    have zero : start = ∅ := complete
    obtain ⟨a, member⟩ := nonempty
    exact False.elim (Finset.notMem_empty a (zero ▸ inside member))
  | cons sa rest ih =>
    have state : sa.1 = start := head sa (by simp)
    by_cases meet : (sa.2 ∩ A).Nonempty
    · exact ⟨[], sa, rest, rfl, state ▸ inside, meet, by simp⟩
    · have disjoint : Disjoint sa.2 A := by
        rw [Finset.disjoint_left]
        exact fun a first second => meet ⟨a, Finset.mem_inter.mpr ⟨first, second⟩⟩
      obtain ⟨link, tail⟩ := List.isChain_cons.mp chain
      have remaining : A ⊆ sa.1 \ sa.2 := by
        intro a member
        exact Finset.mem_sdiff.mpr ⟨state ▸ inside member,
          fun cut => Finset.disjoint_left.mp disjoint cut member⟩
      have done : M.proposition1217Remaining (sa.1 \ sa.2) rest = ∅ := by
        simpa only [state, proposition1217Remaining, List.foldl_cons] using complete
      obtain ⟨pre, sb, post, recorded, alive, hits, earlier⟩ :=
        ih (sa.1 \ sa.2) tail link done remaining
      refine ⟨sa :: pre, sb, post, ?_, alive, hits, ?_⟩
      · simp only [recorded, List.cons_append]
      · intro sc member
        rcases List.mem_cons.mp member with same | old
        · exact same ▸ disjoint
        · exact earlier sc old

/-- The first step on any nonempty retained atom set is an actual list
position, before which the entire set survives and no earlier piece meets it. -/
theorem q1217_tally_first_touch {M : RawIncidence} (T : M.proposition1217Tally)
    (A : Finset M.Atom) (nonempty : A.Nonempty) (inside : A ⊆ T.start) :
    ∃ pre sa post, T.steps = pre ++ sa :: post ∧ A ⊆ sa.1 ∧
      (sa.2 ∩ A).Nonempty ∧ ∀ sb ∈ pre, Disjoint sb.2 A :=
  first_touch T.steps T.start A T.chain T.head T.complete nonempty inside

private theorem intact_port_live {M : RawIncidence} (path : M.LinePathWellFormed)
    (full : M.IsFull) (S A : Finset M.Atom) (p : M.Port)
    (intact : M.SegmentIntact S (M.portEdge p)) :
    M.piecePortForm S A p = .bond ∨ M.piecePortForm S A p = .nonemptyEnd .free := by
  by_cases within : M.SegmentIntact A (M.portEdge p)
  · rw [M.piecePortForm_of_inside intact within]
    cases form : M.edgeForm (M.portEdge p) with
    | bond => exact Or.inl rfl
    | emptyEnd => exact False.elim (M.edgeForm_portEdge_ne_emptyEnd path p form)
    | nonemptyEnd status =>
      cases status with
      | free => exact Or.inr rfl
      | fixed => exact False.elim ((M.isFull_iff_no_fixedEnd.mp full) _ form)
  · by_cases next : ∃ target ∈ A, target ≠ M.portAtom p ∧ M.SeesAtom p target
    · exact Or.inl (M.piecePortForm_eq_bond intact within next)
    · exact Or.inr (M.piecePortForm_eq_free intact within next)

/-- On a full original source the first cut on an initially intact segment
has a genuine free/bond port on that segment, with its exact generated
history. The original segment and first atom are both retained as outputs. -/
theorem q1217_actual_first_segment_cut
    {M : RawIncidence} (path : M.LinePathWellFormed) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally)
    (e : M.Edge) (nonempty : (M.segmentAtoms e).Nonempty)
    (intact : M.SegmentIntact T.start e) :
    ∃ pre sa post n p, T.steps = pre ++ sa :: post ∧ sa ∈ T.steps ∧
      n ∈ sa.2 ∧ n ∈ M.segmentAtoms e ∧ M.portAtom p = n ∧
      M.SameMaximalOvSegment e (M.portEdge p) ∧ M.SegmentIntact sa.1 e ∧
      (∀ sb ∈ pre, Disjoint sb.2 (M.segmentAtoms e)) ∧
      (M.piecePortForm sa.1 sa.2 p = .bond ∨ M.piecePortForm sa.1 sa.2 p = .nonemptyEnd .free) ∧
      (q1217_actual_tally_splittingData D T).freeEndOrBondIn sa.2 p := by
  obtain ⟨pre, sa, post, recorded, alive, hits, earlier⟩ :=
    q1217_tally_first_touch T (M.segmentAtoms e) nonempty intact
  obtain ⟨n, hit⟩ := hits
  obtain ⟨inPiece, onSegment⟩ := Finset.mem_inter.mp hit
  obtain ⟨p, owner, same⟩ := (M.mem_segmentAtoms e n).mp onSegment
  have member : sa ∈ T.steps := by
    rw [recorded]
    exact List.mem_append_right _ List.mem_cons_self
  have portIntact : M.SegmentIntact sa.1 (M.portEdge p) :=
    (M.segmentIntact_congr sa.1 same).mp alive
  have live := intact_port_live path full sa.1 sa.2 p portIntact
  refine ⟨pre, sa, post, n, p, recorded, member, inPiece, onSegment, owner, same,
    alive, earlier, live, ?_⟩
  exact (q1217_actual_tally_port_history D T sa member p).mpr ⟨owner ▸ inPiece, live⟩

end Boltzmann.HardSphere
