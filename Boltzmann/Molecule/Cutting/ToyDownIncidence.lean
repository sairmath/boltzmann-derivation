module

public import Boltzmann.Molecule.Cutting.ToyUpCriterion

/-!
# Actual direction reversal for the toy DOWN algorithm

Locked source: arXiv:2408.07818v3, Definition 11.10 and Proposition 11.12,
printed pages 108--110.  Every incidence carrier and ownership map is
retained literally; only the local top / bottom side is exchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

/-- Exchanging the two local incidence directions. -/
def Side.toyReverse : Side → Side
  | .bottom => .top
  | .top => .bottom

@[simp] theorem Side.toyReverse_twice (s : Side) : s.toyReverse.toyReverse = s := by
  cases s <;> rfl

@[simp] theorem Side.toyReverse_eq_bottom (s : Side) :
    s.toyReverse = .bottom ↔ s = .top := by cases s <;> simp [toyReverse]

@[simp] theorem Side.toyReverse_eq_top (s : Side) :
    s.toyReverse = .top ↔ s = .bottom := by cases s <;> simp [toyReverse]

namespace RawIncidence

attribute [local instance] Classical.propDecidable

/-- The literal direction reversal: all five identity carriers, atom kinds,
edge forms, incidence maps, and line ownership remain the original data. -/
abbrev toyReverse (M : RawIncidence) : RawIncidence :=
  { M with portSide := fun p => (M.portSide p).toyReverse }

theorem toyReverse_twice (M : RawIncidence) : M.toyReverse.toyReverse = M := by
  cases M
  simp only [toyReverse, Side.toyReverse_twice]

@[simp] theorem toyReverse_edgeAtAtomOnSide (M : RawIncidence) (a : M.Atom)
    (s : Side) (e : M.Edge) :
    M.toyReverse.EdgeAtAtomOnSide a s e ↔ M.EdgeAtAtomOnSide a s.toyReverse e := by
  rw [M.toyReverse.edgeAtAtomOnSide_iff, M.edgeAtAtomOnSide_iff]
  change (∃ p, M.portAtom p = a ∧ (M.portSide p).toyReverse = s ∧
    M.portEdge p = e) ↔ ∃ p, M.portAtom p = a ∧ M.portSide p = s.toyReverse ∧
    M.portEdge p = e
  cases s <;> simp only [Side.toyReverse_eq_bottom, Side.toyReverse_eq_top] <;> rfl

@[simp] theorem toyReverse_parentVia (M : RawIncidence)
    (e : M.Edge) (a b : M.Atom) :
    M.toyReverse.ParentVia e a b ↔ M.ParentVia e b a := by
  simp only [ParentVia, toyReverse_edgeAtAtomOnSide, Side.toyReverse]
  tauto

@[simp] theorem toyReverse_parent (M : RawIncidence) (a b : M.Atom) :
    M.toyReverse.Parent a b ↔ M.Parent b a := by
  simp only [Parent, toyReverse_parentVia]

@[simp] theorem toyReverse_serialAt (M : RawIncidence) (a : M.Atom)
    (e f : M.Edge) : M.toyReverse.SerialAt a e f ↔ M.SerialAt a f e := by
  simp only [SerialAt, toyReverse_edgeAtAtomOnSide, Side.toyReverse]
  tauto

/-- A traversal's actual last atom. -/
def LineTraversal.toyLastAtom {M : RawIncidence}
    {incoming top : M.Edge} {a : M.Atom} : M.LineTraversal incoming a top → M.Atom
  | .finish _ => a
  | .step _ _ rest => rest.toyLastAtom

/-- Append one actual parent bond and serial passage to a traversal. -/
def LineTraversal.toyAppend {M : RawIncidence}
    {incoming last top : M.Edge} {a b : M.Atom}
    (walk : M.LineTraversal incoming a last)
    (via : M.ParentVia last b walk.toyLastAtom)
    (serial : M.SerialAt b last top) : M.LineTraversal incoming a top :=
  match walk with
  | .finish hs => .step hs via (.finish serial)
  | .step hs hp rest => .step hs hp (rest.toyAppend via serial)

@[simp] theorem LineTraversal.toyAppend_edges {M : RawIncidence}
    {incoming last top : M.Edge} {a b : M.Atom}
    (walk : M.LineTraversal incoming a last)
    (via : M.ParentVia last b walk.toyLastAtom)
    (serial : M.SerialAt b last top) :
    (walk.toyAppend via serial).edges = walk.edges ++ [top] := by
  induction walk with
  | finish => rfl
  | step _ _ _ ih => simp [toyAppend, ih]

@[simp] theorem LineTraversal.toyAppend_atoms {M : RawIncidence}
    {incoming last top : M.Edge} {a b : M.Atom}
    (walk : M.LineTraversal incoming a last)
    (via : M.ParentVia last b walk.toyLastAtom)
    (serial : M.SerialAt b last top) :
    (walk.toyAppend via serial).atoms = walk.atoms ++ [b] := by
  induction walk with
  | finish => rfl
  | step _ _ _ ih => simp [toyAppend, ih]

@[simp] theorem LineTraversal.toyAppend_lastAtom {M : RawIncidence}
    {incoming last top : M.Edge} {a b : M.Atom}
    (walk : M.LineTraversal incoming a last)
    (via : M.ParentVia last b walk.toyLastAtom)
    (serial : M.SerialAt b last top) :
    (walk.toyAppend via serial).toyLastAtom = b := by
  induction walk with
  | finish => rfl
  | step _ _ _ ih => exact ih via serial

/-- A reversed traversal with exact edge and atom order, plus its endpoint.
This transports the actual ordered lists, never just their cardinalities. -/
noncomputable def LineTraversal.toyReverseData {M : RawIncidence}
    {incoming top : M.Edge} {a : M.Atom} (walk : M.LineTraversal incoming a top) :
    { rev : M.toyReverse.LineTraversal top walk.toyLastAtom incoming //
      rev.edges = walk.edges.reverse ∧ rev.atoms = walk.atoms.reverse ∧
        rev.toyLastAtom = a } := by
  induction walk with
  | @finish incoming top a hs =>
      exact ⟨.finish ((M.toyReverse_serialAt a top incoming).mpr hs),
        rfl, rfl, rfl⟩
  | @step incoming bond top child parent serial via rest ih =>
      obtain ⟨rev, hedges, hatoms, hlast⟩ := ih
      have hvia : M.toyReverse.ParentVia bond child rev.toyLastAtom := by
        rw [hlast]
        exact (M.toyReverse_parentVia bond child parent).mpr via
      refine ⟨rev.toyAppend hvia ((M.toyReverse_serialAt child bond incoming).mpr
        serial), ?_, ?_, ?_⟩
      · change (rev.toyAppend hvia _).edges = _
        rw [LineTraversal.toyAppend_edges, hedges]
        simp only [LineTraversal.edges, List.reverse_cons]
      · change (rev.toyAppend hvia _).atoms = _
        rw [LineTraversal.toyAppend_atoms, hatoms]
        simp only [LineTraversal.atoms, List.reverse_cons]
      · exact LineTraversal.toyAppend_lastAtom _ _ _

theorem toyReverse_portsOfEdgeOnSide (M : RawIncidence) (e : M.Edge) (s : Side) :
    M.toyReverse.portsOfEdgeOnSide e s = M.portsOfEdgeOnSide e s.toyReverse := by
  ext p
  rw [M.toyReverse.mem_portsOfEdgeOnSide, M.mem_portsOfEdgeOnSide]
  change (M.portEdge p = e ∧ (M.portSide p).toyReverse = s) ↔
    (M.portEdge p = e ∧ M.portSide p = s.toyReverse)
  cases s <;> simp only [Side.toyReverse_eq_top, Side.toyReverse_eq_bottom] <;> rfl

theorem toyReverse_endEdgesOnSide (M : RawIncidence) (s : Side) :
    M.toyReverse.endEdgesOnSide s = M.endEdgesOnSide s.toyReverse := by
  ext e
  rw [M.toyReverse.mem_endEdgesOnSide, M.mem_endEdgesOnSide]
  change (e ∈ M.endEdges ∧ (M.edgeForm e = .emptyEnd ∨
    ∃ p ∈ M.portsOfEdge e, (M.portSide p).toyReverse = s)) ↔
    (e ∈ M.endEdges ∧ (M.edgeForm e = .emptyEnd ∨
      ∃ p ∈ M.portsOfEdge e, M.portSide p = s.toyReverse))
  cases s <;> simp only [Side.toyReverse_eq_top, Side.toyReverse_eq_bottom] <;> rfl

@[simp] theorem toyReverse_bottomEndEdges (M : RawIncidence) :
    M.toyReverse.bottomEndEdges = M.topEndEdges := M.toyReverse_endEdgesOnSide .bottom

@[simp] theorem toyReverse_topEndEdges (M : RawIncidence) :
    M.toyReverse.topEndEdges = M.bottomEndEdges := M.toyReverse_endEdgesOnSide .top

theorem toyReverse_bottomEndsOfLine (M : RawIncidence) (line : M.Line) :
    M.toyReverse.bottomEndsOfLine line = M.topEndsOfLine line := by
  unfold bottomEndsOfLine topEndsOfLine
  rw [M.toyReverse_bottomEndEdges]

theorem toyReverse_topEndsOfLine (M : RawIncidence) (line : M.Line) :
    M.toyReverse.topEndsOfLine line = M.bottomEndsOfLine line := by
  unfold bottomEndsOfLine topEndsOfLine
  rw [M.toyReverse_topEndEdges]

/-- The reversed orientation certificate uses the original opposite-side
port, not a new endpoint chosen from its cardinality. -/
theorem toyReverse_bondOrientation (M : RawIncidence)
    (h : M.BondOrientationWellFormed) : M.toyReverse.BondOrientationWellFormed where
  bottomPort_card e he := by
    rw [M.toyReverse_portsOfEdgeOnSide]
    exact h.topPort_card e he
  topPort_card e he := by
    rw [M.toyReverse_portsOfEdgeOnSide]
    exact h.bottomPort_card e he

/-- Original line ends with their directions interchanged. -/
theorem toyReverse_lineEnds (M : RawIncidence) (h : M.LineEndWellFormed) :
    M.toyReverse.LineEndWellFormed where
  bottomEnd_card line := by rw [M.toyReverse_bottomEndsOfLine]; exact h.topEnd_card line
  topEnd_card line := by rw [M.toyReverse_topEndsOfLine]; exact h.bottomEnd_card line

theorem toyReverse_bottomEndOf (M : RawIncidence) (h : M.LineEndWellFormed)
    (line : M.Line) : ((M.toyReverse_lineEnds h).bottomEndOf line).1 =
      (h.topEndOf line).1 := by
  let e : M.toyReverse.bottomEndEdges := ⟨(h.topEndOf line).1, by
    rw [M.toyReverse_bottomEndEdges]
    exact (h.topEndOf line).2⟩
  have he := congrArg Subtype.val ((M.toyReverse_lineEnds h).bottomEndOf_lineOfEdge e)
  have hline : M.toyReverse.lineOfEdge e.1 = line := h.lineOfEdge_topEndOf line
  rw [hline] at he
  exact he

theorem toyReverse_topEndOf (M : RawIncidence) (h : M.LineEndWellFormed)
    (line : M.Line) : ((M.toyReverse_lineEnds h).topEndOf line).1 =
      (h.bottomEndOf line).1 := by
  let e : M.toyReverse.topEndEdges := ⟨(h.bottomEndOf line).1, by
    rw [M.toyReverse_topEndEdges]
    exact (h.bottomEndOf line).2⟩
  have he := congrArg Subtype.val ((M.toyReverse_lineEnds h).topEndOf_lineOfEdge e)
  have hline : M.toyReverse.lineOfEdge e.1 = line := h.lineOfEdge_bottomEndOf line
  rw [hline] at he
  exact he

/-- Reversal preserves the full ordered particle-line path certificate.
The nonempty case reverses the actual edge and atom lists. -/
theorem toyReverse_linePath (M : RawIncidence) (h : M.LinePathWellFormed) :
    M.toyReverse.LinePathWellFormed where
  bondOrientation := M.toyReverse_bondOrientation h.bondOrientation
  nonemptyEndArity := h.nonemptyEndArity
  emptyEndArity := h.emptyEndArity
  lineEnds := M.toyReverse_lineEnds h.lineEnds
  formsPath line := by
    unfold FormsOrientedLinePath
    rw [M.toyReverse_bottomEndOf h.lineEnds, M.toyReverse_topEndOf h.lineEnds]
    rcases h.formsPath line with hempty | ⟨hbottom, htop, start, walk, he, ha, hcover⟩
    · have heq := h.lineEnds.bottomEndOf_eq_topEndOf_of_emptyEnd line hempty.1
      apply Or.inl
      change M.edgeForm (h.lineEnds.topEndOf line).1 = .emptyEnd ∧
        M.edgesOfLine line = {(h.lineEnds.topEndOf line).1}
      rw [← heq]
      exact hempty
    · refine Or.inr ⟨htop, hbottom, walk.toyLastAtom, walk.toyReverseData.1, ?_, ?_, ?_⟩
      · rw [walk.toyReverseData.2.1]
        exact List.nodup_reverse.mpr he
      · rw [walk.toyReverseData.2.2.1]
        exact List.nodup_reverse.mpr ha
      · rw [walk.toyReverseData.2.1, List.toFinset_reverse]
        exact hcover

end RawIncidence
end Boltzmann.Molecule
