module

public import Boltzmann.Molecule.Cutting.Prop133DetachedUpperTerminal
public import Boltzmann.Molecule.Cutting.UpRunSequence
public import Boltzmann.Molecule.Cutting.Definition94Toy

/-!
# Exact elementary shapes with the untouched isolated complement retained

A cut inside a segment-closed carrier has exactly the same port geometry
when the disjoint untouched complement is retained in its recorded state.
This supplies literal chronological replay of the preprocessing UP tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Retaining a disjoint context changes no intact segment through the
isolated selected carrier. -/
theorem p133_isolated_context_segmentIntact
    {A S X : Finset M.Atom} (closed : M.SegmentClosed A) (disjoint : Disjoint A X)
    {a : M.Atom} {e : M.Edge} (member : a ∈ A) (onSegment : a ∈ M.segmentAtoms e) :
    M.SegmentIntact (S ∪ X) e ↔ M.SegmentIntact S e := by
  constructor
  · intro intact b other
    rcases Finset.mem_union.mp (intact other) with retained | context
    · exact retained
    · exact False.elim (Finset.disjoint_left.mp disjoint (closed e a onSegment member other) context)
  · exact fun intact => intact.mono Finset.subset_union_left

/-- The free piece in the actual whole state is equivalent to that same
piece inside the isolated carrier, with original atom and port identities. -/
theorem p133_isolated_context_piece_equiv
    {A S X B : Finset M.Atom} (closed : M.SegmentClosed A) (disjoint : Disjoint A X)
    (inside : B ⊆ A) :
    ((CutComponent.remainderOf M (S ∪ X)).piece B).Equiv
      ((CutComponent.remainderOf M S).piece B) := by
  refine ⟨rfl, fun p member => ?_⟩
  exact not_congr (p133_isolated_context_segmentIntact closed disjoint (inside member)
    (M.portAtom_mem_segmentAtoms p))

/-- All counters needed for the preprocessing cost, and elementary
legality itself, are exactly preserved in the actual retained context. -/
theorem p133_isolated_context_shapes
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    {A S X B : Finset M.Atom} (closed : M.SegmentClosed A) (disjoint : Disjoint A X)
    (inside : B ⊆ A) :
    (M.PieceIsFour (S ∪ X) B ↔ M.PieceIsFour S B) ∧
    (M.PieceIsThirtyThreeA (S ∪ X) B ↔ M.PieceIsThirtyThreeA S B) ∧
    (M.PieceIsThirtyThreeB (S ∪ X) B ↔ M.PieceIsThirtyThreeB S B) ∧
    (M.PieceIsFortyFour (S ∪ X) B ↔ M.PieceIsFortyFour S B) ∧
    (M.PieceIsElementary (S ∪ X) B ↔ M.PieceIsElementary S B) := by
  have same := p133_isolated_context_piece_equiv (S := S) closed disjoint inside
  have four := same.isFour_iff
  have pair := same.isThirtyThreeA_iff
  have both := same.isThirtyThree_iff
  have large := same.isFortyFour_iff
  have elementary := same.isElementary_iff
  rw [CutComponent.piece_remainderOf_isFour_iff M path acyclic regular,
    CutComponent.piece_remainderOf_isFour_iff M path acyclic regular] at four
  rw [CutComponent.piece_remainderOf_isThirtyThreeA_iff M path acyclic regular,
    CutComponent.piece_remainderOf_isThirtyThreeA_iff M path acyclic regular] at pair
  rw [CutComponent.piece_remainderOf_isThirtyThree_iff M path acyclic regular,
    CutComponent.piece_remainderOf_isThirtyThree_iff M path acyclic regular] at both
  rw [CutComponent.piece_remainderOf_isFortyFour_iff M path acyclic regular,
    CutComponent.piece_remainderOf_isFortyFour_iff M path acyclic regular] at large
  rw [CutComponent.piece_remainderOf_isElementary_iff M path acyclic regular,
    CutComponent.piece_remainderOf_isElementary_iff M path acyclic regular] at elementary
  exact ⟨four, pair, by simp only [PieceIsThirtyThreeB, both, pair], large, elementary⟩

end Boltzmann.Molecule.RawIncidence
