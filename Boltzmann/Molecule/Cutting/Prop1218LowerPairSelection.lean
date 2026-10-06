module

public import Boltzmann.Molecule.Cutting.Prop1218LowerTripleRun

/-!
# The original fewest-bonds choice in Definition 13.12(4)

A current marked pair carries an actual nonrepeating oriented ov-segment
between its endpoints. Count its original bond edges, then minimize that
natural count over all current marked pairs and their actual segments.
This supplies the algorithm's source choice without an assumed selector.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The current adjacent marked-pair test of (4). -/
def proposition1218LowerMarkedPair (M : RawIncidence) (S : Finset M.Atom)
    (a b : M.Atom) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ M.proposition1218OvAdjacentIn S a b ∧
    M.degreeIn S a = 3 ∧ M.degreeIn S b = 3

/-- A literal oriented ov-segment between these endpoints in the current
whole state. Both possible parent/child orientations are retained. -/
def proposition1218LowerPairSegment (M : RawIncidence) (S : Finset M.Atom)
    (a b : M.Atom) (segment : M.OvSegment) : Prop :=
  M.SegmentIntact S segment.firstEdge ∧
    ((M.EdgeAtAtomOnSide a .bottom segment.lastEdge ∧
      M.EdgeAtAtomOnSide b .top segment.firstEdge) ∨
     (M.EdgeAtAtomOnSide b .bottom segment.lastEdge ∧
      M.EdgeAtAtomOnSide a .top segment.firstEdge))

private theorem reachable_tail {A : Type*} {rel : A → A → Prop}
    {head target : A} {tail : List A}
    (chain : (head :: tail).IsChain rel) (member : target ∈ tail) :
    Relation.TransGen rel head target := by
  induction tail generalizing head with
  | nil => simp at member
  | cons next rest ih =>
      have parts : rel head next ∧ (next :: rest).IsChain rel := by
        simpa only [List.isChain_cons_cons] using chain
      rcases List.mem_cons.mp member with rfl | member
      · exact Relation.TransGen.single parts.1
      · exact (Relation.TransGen.single parts.1).trans (ih parts.2 member)

private theorem serial_chain_nodup (path : M.LinePathWellFormed)
    {edges : List M.Edge} (chain : edges.IsChain M.OSerialNext) : edges.Nodup := by
  induction edges with
  | nil => simp
  | cons edge rest ih =>
      refine List.nodup_cons.mpr ⟨?_, ih chain.tail⟩
      intro member
      exact OvSegment.LinePathWellFormed.oSerialNext_transGen_irrefl path edge
        (reachable_tail chain member)

/-- Actual current adjacency supplies a source-facing ov-segment, with no
repeated edge identities and the correct literal endpoint incidences. -/
theorem p1218_lower_pair_segment_exists
    (path : M.LinePathWellFormed) {S : Finset M.Atom} {a b : M.Atom}
    (adjacent : M.proposition1218OvAdjacentIn S a b) :
    ∃ segment : M.OvSegment, M.proposition1218LowerPairSegment S a b segment := by
  have one {a b : M.Atom} (parent : M.OvParentIn S a b) :
      ∃ segment : M.OvSegment, M.SegmentIntact S segment.firstEdge ∧
        M.EdgeAtAtomOnSide a .bottom segment.lastEdge ∧
        M.EdgeAtAtomOnSide b .top segment.firstEdge := by
    obtain ⟨p, owner, side, intact, _, sees⟩ := parent
    rcases sees with ⟨_, low, lower, chain⟩ | ⟨top, _⟩
    · obtain ⟨edges, nonempty, serial, first, last⟩ :=
        List.exists_isChain_ne_nil_of_relationReflTransGen chain
      let segment : M.OvSegment := ⟨edges, nonempty, serial_chain_nodup path serial, serial⟩
      have start : segment.firstEdge = low := first
      have finish : segment.lastEdge = M.portEdge p := last
      have same : M.SameMaximalOvSegment low (M.portEdge p) :=
        Relation.ReflTransGen.mono (fun _ _ step => Or.inl step) _ _ chain
      refine ⟨segment, ?_, ?_, ?_⟩
      · rw [start]
        exact (M.segmentIntact_congr S same).mpr intact
      · rw [finish]
        exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, owner, side, rfl⟩
      · rw [start]
        exact lower
    · rw [side] at top
      exact False.elim (Side.noConfusion top)
  rcases adjacent with parent | child
  · obtain ⟨segment, intact, upper, lower⟩ := one parent
    exact ⟨segment, intact, Or.inl ⟨upper, lower⟩⟩
  · obtain ⟨segment, intact, upper, lower⟩ := one child
    exact ⟨segment, intact, Or.inr ⟨upper, lower⟩⟩

/-- Whenever (4) is possible, choose a marked pair whose actual connecting
ov-segment has the fewest original bond edges among all current candidates. -/
theorem p1218_lower_minimal_pair_exists
    (path : M.LinePathWellFormed) {S : Finset M.Atom}
    (available : ∃ a b, M.proposition1218LowerMarkedPair S a b) :
    ∃ (a b : M.Atom) (segment : M.OvSegment),
      M.proposition1218LowerMarkedPair S a b ∧
      M.proposition1218LowerPairSegment S a b segment ∧
      ∀ (x y : M.Atom) (other : M.OvSegment),
        M.proposition1218LowerMarkedPair S x y →
        M.proposition1218LowerPairSegment S x y other →
        segment.edges.countP (fun e => decide (M.edgeForm e = .bond)) ≤
          other.edges.countP (fun e => decide (M.edgeForm e = .bond)) := by
  classical
  let candidate (n : ℕ) : Prop := ∃ (a b : M.Atom) (segment : M.OvSegment),
    M.proposition1218LowerMarkedPair S a b ∧ M.proposition1218LowerPairSegment S a b segment ∧
      segment.edges.countP (fun e => decide (M.edgeForm e = .bond)) = n
  have existsCandidate : ∃ n, candidate n := by
    obtain ⟨a, b, pair⟩ := available
    obtain ⟨segment, witness⟩ := p1218_lower_pair_segment_exists path pair.2.2.2.1
    exact ⟨_, a, b, segment, pair, witness, rfl⟩
  obtain ⟨a, b, segment, pair, witness, count⟩ := Nat.find_spec existsCandidate
  refine ⟨a, b, segment, pair, witness, ?_⟩
  intro x y other pairOther witnessOther
  rw [count]
  exact Nat.find_min' existsCandidate ⟨x, y, other, pairOther, witnessOther, rfl⟩

end Boltzmann.Molecule.RawIncidence
