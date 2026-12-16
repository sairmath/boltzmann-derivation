module

public import Boltzmann.Molecule.Cutting.Prop133ActualComponentGeometry
public import Boltzmann.Molecule.Cutting.Prop133IsolatedContextShapes

/-!
# Exact replay geometry with other post-cut components retained

An actual component need not be closed under ambient broken segments.
Only segments intact in the displayed source state must stay inside it.
That proved relative closure suffices to retain every piece shape while
adding any untouched subset of the other actual components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Keeping other components of the displayed source state cannot alter
any intact segment through the selected actual component. -/
theorem p133_component_context_segmentIntact
    (path : M.LinePathWellFormed) {S V X : Finset M.Atom} {a n : M.Atom} {e : M.Edge}
    (inside : V ⊆ M.proposition1218StageTwoLowerComponent S S a)
    (context : X ⊆ S \ M.proposition1218StageTwoLowerComponent S S a)
    (member : n ∈ M.proposition1218StageTwoLowerComponent S S a)
    (onSegment : n ∈ M.segmentAtoms e) :
    M.SegmentIntact (V ∪ X) e ↔ M.SegmentIntact V e := by
  have source : V ∪ X ⊆ S := Finset.union_subset
    (inside.trans (p1218_lowerComponent_subset S S a)) (context.trans Finset.sdiff_subset)
  constructor
  · intro intact
    have contained := (p133_actual_component_segmentIntact path member onSegment).mpr (intact.mono source)
    intro b other
    rcases Finset.mem_union.mp (intact other) with retained | inContext
    · exact retained
    · exact False.elim ((Finset.mem_sdiff.mp (context inContext)).2 (contained other))
  · exact fun intact => intact.mono Finset.subset_union_left

/-- The piece with all original atom/port identities is equivalent with
or without the untouched other actual components in the current state. -/
theorem p133_component_context_piece_equiv
    (path : M.LinePathWellFormed) {S V X B : Finset M.Atom} {a : M.Atom}
    (inside : V ⊆ M.proposition1218StageTwoLowerComponent S S a)
    (context : X ⊆ S \ M.proposition1218StageTwoLowerComponent S S a)
    (piece : B ⊆ M.proposition1218StageTwoLowerComponent S S a) :
    ((CutComponent.remainderOf M (V ∪ X)).piece B).Equiv
      ((CutComponent.remainderOf M V).piece B) := by
  refine ⟨rfl, fun p member => ?_⟩
  exact not_congr (p133_component_context_segmentIntact path inside context (piece member)
    (M.portAtom_mem_segmentAtoms p))

/-- Elementary legality and Four/33A/33B/44 shapes are preserved exactly
when retaining untouched components of the same displayed source state. -/
theorem p133_component_context_shapes
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    {S V X B : Finset M.Atom} {a : M.Atom}
    (inside : V ⊆ M.proposition1218StageTwoLowerComponent S S a)
    (context : X ⊆ S \ M.proposition1218StageTwoLowerComponent S S a)
    (piece : B ⊆ M.proposition1218StageTwoLowerComponent S S a) :
    (M.PieceIsFour (V ∪ X) B ↔ M.PieceIsFour V B) ∧
    (M.PieceIsThirtyThreeA (V ∪ X) B ↔ M.PieceIsThirtyThreeA V B) ∧
    (M.PieceIsThirtyThreeB (V ∪ X) B ↔ M.PieceIsThirtyThreeB V B) ∧
    (M.PieceIsFortyFour (V ∪ X) B ↔ M.PieceIsFortyFour V B) ∧
    (M.PieceIsElementary (V ∪ X) B ↔ M.PieceIsElementary V B) := by
  have same := p133_component_context_piece_equiv path inside context piece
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
