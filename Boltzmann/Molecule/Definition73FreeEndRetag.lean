module

public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.OvSegment

/-!
# Free-end retagging on unchanged raw molecular carriers

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.2 and 3.8,
printed pages 25--28. This is an explicit construction of a NEW molecule
with altered end decorations, not an equivalence of associated operators.

The fixed/free decoration of a nonempty end is changed to free; bonds and
empty ends are retained. All five finite carriers, atom kinds, port maps,
port sides and line owners are literal. This creates a new full raw object
and does not modify the original molecule or identify its fixed-edge
integration carrier with the new one.

The exact end equivalence includes empty ends. Oriented traversals are
rebuilt with the same edge and atom lists, and the complete existing
LinePathWellFormed predicate is proved. Serial connectivity and maximal
ov-segments do not read end status and remain definitionally unchanged.
This is not RawIncidenceIso, whose edgeForm_map must preserve end status.
Layer/link data, reduction transport and any associated integral are left
to subsequent consumers, not supplied as hypotheses here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

noncomputable section

/-- Free every nonempty end on the original identity carriers, retaining
every bond and empty end exactly. -/
def definition73FreeEndRetag (M : RawIncidence) : RawIncidence :=
  { M with edgeForm := fun edge =>
      match M.edgeForm edge with
      | .nonemptyEnd _ => .nonemptyEnd .free
      | form => form }

/-- The new raw object has no fixed end, for arbitrary original data. -/
theorem definition73FreeEndRetag_isFull (M : RawIncidence) :
    M.definition73FreeEndRetag.IsFull := by
  apply (M.definition73FreeEndRetag.isFull_iff_no_fixedEnd).mpr
  intro edge
  cases hform : M.edgeForm edge <;> simp [definition73FreeEndRetag, hform]

private theorem freeEndRetag_bond (M : RawIncidence) (edge : M.Edge) :
    M.definition73FreeEndRetag.edgeForm edge = .bond ↔ M.edgeForm edge = .bond := by
  cases hform : M.edgeForm edge <;> simp [definition73FreeEndRetag, hform]

private theorem freeEndRetag_empty (M : RawIncidence) (edge : M.Edge) :
    M.definition73FreeEndRetag.edgeForm edge = .emptyEnd ↔
      M.edgeForm edge = .emptyEnd := by
  cases hform : M.edgeForm edge <;> simp [definition73FreeEndRetag, hform]

/-- The same actual edges are ends on either side, including empty ends. -/
theorem definition73FreeEndRetag_isEndOnSide_iff
    (M : RawIncidence) (side : Side) (edge : M.Edge) :
    M.definition73FreeEndRetag.IsEndOnSide side edge ↔ M.IsEndOnSide side edge := by
  cases hform : M.edgeForm edge with
  | bond => simp [isEndOnSide_iff, definition73FreeEndRetag, hform]
  | nonemptyEnd status =>
      cases status <;> simp [isEndOnSide_iff, definition73FreeEndRetag, hform]
  | emptyEnd => simp [isEndOnSide_iff, definition73FreeEndRetag, hform]

private theorem freeEndRetag_sideEdges (M : RawIncidence) (side : Side) :
    M.definition73FreeEndRetag.endEdgesOnSide side = M.endEdgesOnSide side := by
  ext edge
  exact M.definition73FreeEndRetag_isEndOnSide_iff side edge

/-- The source-to-target bottom equivalence is literally identity on edges. -/
def definition73FreeEndRetagBottomEndEquiv (M : RawIncidence) :
    M.BottomEnd ≃ M.definition73FreeEndRetag.BottomEnd where
  toFun edge := ⟨edge.1, (M.definition73FreeEndRetag_isEndOnSide_iff .bottom edge.1).mpr edge.2⟩
  invFun edge := ⟨edge.1, (M.definition73FreeEndRetag_isEndOnSide_iff .bottom edge.1).mp edge.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem freeEndRetag_parentVia (M : RawIncidence) (edge : M.Edge)
    (parent child : M.Atom) :
    M.definition73FreeEndRetag.ParentVia edge parent child ↔ M.ParentVia edge parent child := by
  change (M.definition73FreeEndRetag.edgeForm edge = .bond ∧
      M.EdgeAtAtomOnSide parent .bottom edge ∧ M.EdgeAtAtomOnSide child .top edge) ↔ _
  exact and_congr (freeEndRetag_bond M edge) Iff.rfl

/-- Parent steps retain the same actual bond witness and orientation. -/
theorem definition73FreeEndRetag_parent_iff
    (M : RawIncidence) (parent child : M.Atom) :
    M.definition73FreeEndRetag.Parent parent child ↔ M.Parent parent child := by
  constructor <;> rintro ⟨edge, hedge⟩
  · exact ⟨edge, (freeEndRetag_parentVia M edge parent child).mp hedge⟩
  · exact ⟨edge, (freeEndRetag_parentVia M edge parent child).mpr hedge⟩

private theorem freeEndRetag_traversal {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom} (walk : M.LineTraversal incoming atom top) :
    ∃ transported : M.definition73FreeEndRetag.LineTraversal incoming atom top,
      transported.edges = walk.edges ∧ transported.atoms = walk.atoms := by
  induction walk with
  | finish serial => exact ⟨.finish serial, rfl, rfl⟩
  | @step incoming bond top child parent serial hparent rest ih =>
      rcases ih with ⟨transported, hedges, hatoms⟩
      refine ⟨.step serial ((freeEndRetag_parentVia M bond parent child).mpr hparent)
        transported, ?_, ?_⟩
      · exact congrArg (List.cons incoming) hedges
      · exact congrArg (List.cons child) hatoms

private theorem freeEndRetag_lineEnds {M : RawIncidence} (ends : M.LineEndWellFormed) :
    M.definition73FreeEndRetag.LineEndWellFormed where
  bottomEnd_card line := by
    change ((M.definition73FreeEndRetag.endEdgesOnSide .bottom).filter
      (fun edge ↦ M.lineOfEdge edge = line)).card = 1
    rw [freeEndRetag_sideEdges]
    exact ends.bottomEnd_card line
  topEnd_card line := by
    change ((M.definition73FreeEndRetag.endEdgesOnSide .top).filter
      (fun edge ↦ M.lineOfEdge edge = line)).card = 1
    rw [freeEndRetag_sideEdges]
    exact ends.topEnd_card line

private theorem freeEndRetag_endReaders {M : RawIncidence} (ends : M.LineEndWellFormed)
    (line : M.Line) :
    ((freeEndRetag_lineEnds ends).bottomEndOf line).1 = (ends.bottomEndOf line).1 ∧
      ((freeEndRetag_lineEnds ends).topEndOf line).1 = (ends.topEndOf line).1 := by
  constructor
  · apply (ends.existsUnique_bottomEnd line).unique
    · exact ⟨(M.definition73FreeEndRetag_isEndOnSide_iff .bottom _).mp
        ((freeEndRetag_lineEnds ends).bottomEndOf line).2,
        (freeEndRetag_lineEnds ends).lineOfEdge_bottomEndOf line⟩
    · exact ⟨(ends.bottomEndOf line).2, ends.lineOfEdge_bottomEndOf line⟩
  · apply (ends.existsUnique_topEnd line).unique
    · exact ⟨(M.definition73FreeEndRetag_isEndOnSide_iff .top _).mp
        ((freeEndRetag_lineEnds ends).topEndOf line).2,
        (freeEndRetag_lineEnds ends).lineOfEdge_topEndOf line⟩
    · exact ⟨(ends.topEndOf line).2, ends.lineOfEdge_topEndOf line⟩

/-- Free-end retagging preserves the complete actual oriented-line
certificate, including empty lines, both unique ends, and the literal
nodup edge/atom lists of every nonempty line traversal. -/
theorem LinePathWellFormed.definition73FreeEndRetag
    {M : RawIncidence} (h : M.LinePathWellFormed) :
    M.definition73FreeEndRetag.LinePathWellFormed := by
  let ends := freeEndRetag_lineEnds h.lineEnds
  refine
    { bondOrientation :=
        { bottomPort_card := fun edge hedge ↦
            h.bondOrientation.bottomPort_card edge ((freeEndRetag_bond M edge).mp hedge)
          topPort_card := fun edge hedge ↦
            h.bondOrientation.topPort_card edge ((freeEndRetag_bond M edge).mp hedge) }
      nonemptyEndArity := ?_
      emptyEndArity := fun edge hedge ↦ h.emptyEndArity edge ((freeEndRetag_empty M edge).mp hedge)
      lineEnds := ends
      formsPath := ?_ }
  · intro edge status hedge
    change (match M.edgeForm edge with
      | .nonemptyEnd _ => EdgeForm.nonemptyEnd .free
      | form => form) = .nonemptyEnd status at hedge
    cases hform : M.edgeForm edge with
    | bond =>
        rw [hform] at hedge
        cases hedge
    | nonemptyEnd originalStatus => exact h.nonemptyEndArity edge originalStatus hform
    | emptyEnd =>
        rw [hform] at hedge
        cases hedge
  · intro line
    have hpath := h.formsPath line
    have hreaders := freeEndRetag_endReaders h.lineEnds line
    unfold FormsOrientedLinePath at hpath ⊢
    rw [hreaders.1, hreaders.2]
    rcases hpath with hempty | ⟨hbottom, htop, start, walk, hedges, hatoms, hfiber⟩
    · exact Or.inl ⟨(freeEndRetag_empty M _).mpr hempty.1, hempty.2⟩
    · rcases freeEndRetag_traversal walk with ⟨transported, hedgeList, hatomList⟩
      refine Or.inr ⟨fun hempty ↦ hbottom ((freeEndRetag_empty M _).mp hempty),
        fun hempty ↦ htop ((freeEndRetag_empty M _).mp hempty),
        start, transported, ?_, ?_, ?_⟩
      · rwa [hedgeList]
      · rwa [hatomList]
      · rw [hedgeList]
        exact hfiber

end

end Boltzmann.Molecule.RawIncidence
