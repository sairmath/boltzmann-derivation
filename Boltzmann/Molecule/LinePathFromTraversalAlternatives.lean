module

public import Boltzmann.Molecule.LineTraversalEndFibers

/-!
# Actual line-path certificates from exact traversal alternatives

For each actual line, either its complete edge ownership fiber is one
actual empty end, or an actual nodup traversal has the complete ownership
fiber and genuine nonempty bottom/top boundary ends. These transparent
alternatives first determine both complete end fibers as singletons.

The resulting LineEndWellFormed certificate supplies actual unique ends.
The existing traversal is reindexed to those exact ends, without changing
its atoms or edges, to prove the original FormsOrientedLinePath clause.
Together with the supplied edge arities and bond orientation this gives
the actual LinePathWellFormed structure. No line-end or path certificate
is assumed in the input, and no new boundary structure is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- A complete one-empty-edge ownership fiber has that very same edge as
both its complete bottom-end fiber and its complete top-end fiber. -/
theorem endFibers_eq_singleton_of_empty_ownership (M : RawIncidence)
    (line : M.Line) (edge : M.Edge) (empty : M.edgeForm edge = .emptyEnd)
    (coverage : M.edgesOfLine line = {edge}) :
    M.bottomEndsOfLine line = {edge} ∧ M.topEndsOfLine line = {edge} := by
  have owner : M.lineOfEdge edge = line := by
    apply (M.mem_edgesOfLine line edge).mp
    rw [coverage]
    exact Finset.mem_singleton_self edge
  constructor
  · ext other
    rw [M.mem_bottomEndsOfLine, Finset.mem_singleton]
    constructor
    · rintro ⟨_, otherOwner⟩
      have member := (M.mem_edgesOfLine line other).mpr otherOwner
      rw [coverage, Finset.mem_singleton] at member
      exact member
    · rintro rfl
      exact ⟨M.isBottomEnd_of_emptyEnd empty, owner⟩
  · ext other
    rw [M.mem_topEndsOfLine, Finset.mem_singleton]
    constructor
    · rintro ⟨_, otherOwner⟩
      have member := (M.mem_edgesOfLine line other).mpr otherOwner
      rw [coverage, Finset.mem_singleton] at member
      exact member
    · rintro rfl
      exact ⟨M.isTopEnd_of_emptyEnd empty, owner⟩

/-- Exact empty/nonempty traversal alternatives construct the actual
unique-end certificate, rather than assuming either end uniqueness. -/
theorem lineEndWellFormed_of_traversalAlternatives (M : RawIncidence)
    (oneArity : M.NonemptyEndsHaveOnePort)
    (alternatives : ∀ line : M.Line,
      (∃ edge : M.Edge, M.edgeForm edge = .emptyEnd ∧ M.edgesOfLine line = {edge}) ∨
      (∃ (lower upper : M.Edge) (start : M.Atom)
          (walk : M.LineTraversal lower start upper),
        M.IsBottomEnd lower ∧ M.IsTopEnd upper ∧
        M.edgeForm lower ≠ .emptyEnd ∧ M.edgeForm upper ≠ .emptyEnd ∧
        walk.edges.Nodup ∧ walk.atoms.Nodup ∧ walk.edges.toFinset = M.edgesOfLine line)) :
    M.LineEndWellFormed := by
  have cards (line : M.Line) :
      (M.bottomEndsOfLine line).card = 1 ∧ (M.topEndsOfLine line).card = 1 := by
    rcases alternatives line with emptyBranch | nonemptyBranch
    · rcases emptyBranch with ⟨edge, empty, coverage⟩
      rcases M.endFibers_eq_singleton_of_empty_ownership line edge empty coverage with
        ⟨bottomFiber, topFiber⟩
      simp only [bottomFiber, topFiber, Finset.card_singleton, and_self]
    · rcases nonemptyBranch with
        ⟨lower, upper, start, walk, bottom, top, lowerNonempty, upperNonempty, _, _, coverage⟩
      rw [walk.bottomEndsOfLine_eq_singleton oneArity line coverage bottom top upperNonempty,
        walk.topEndsOfLine_eq_singleton oneArity line coverage bottom top lowerNonempty]
      simp only [Finset.card_singleton, and_self]
  exact ⟨fun line => (cards line).1, fun line => (cards line).2⟩

/-- The transparent exact empty/nonempty alternatives construct the FULL
actual line-path certificate. Existing traversals are reindexed to the
derived unique ends, retaining their original exact lists and nodup. -/
theorem linePathWellFormed_of_traversalAlternatives (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed)
    (oneArity : M.NonemptyEndsHaveOnePort) (emptyArity : M.EmptyEndsHaveNoPorts)
    (alternatives : ∀ line : M.Line,
      (∃ edge : M.Edge, M.edgeForm edge = .emptyEnd ∧ M.edgesOfLine line = {edge}) ∨
      (∃ (lower upper : M.Edge) (start : M.Atom)
          (walk : M.LineTraversal lower start upper),
        M.IsBottomEnd lower ∧ M.IsTopEnd upper ∧
        M.edgeForm lower ≠ .emptyEnd ∧ M.edgeForm upper ≠ .emptyEnd ∧
        walk.edges.Nodup ∧ walk.atoms.Nodup ∧ walk.edges.toFinset = M.edgesOfLine line)) :
    M.LinePathWellFormed := by
  let ends := M.lineEndWellFormed_of_traversalAlternatives oneArity alternatives
  refine ⟨orientation, oneArity, emptyArity, ends, ?_⟩
  intro line
  unfold FormsOrientedLinePath
  rcases alternatives line with emptyBranch | nonemptyBranch
  · rcases emptyBranch with ⟨edge, empty, coverage⟩
    have bottomEq : (ends.bottomEndOf line).1 = edge := by
      have member := (M.mem_edgesOfLine line (ends.bottomEndOf line).1).mpr
        (ends.lineOfEdge_bottomEndOf line)
      rw [coverage, Finset.mem_singleton] at member
      exact member
    rw [bottomEq]
    exact Or.inl ⟨empty, coverage⟩
  · rcases nonemptyBranch with
      ⟨lower, upper, start, walk, bottom, top, lowerNonempty, upperNonempty,
        edgeNodup, atomNodup, coverage⟩
    have bottomEq : (ends.bottomEndOf line).1 = lower := by
      have member := (M.mem_bottomEndsOfLine line (ends.bottomEndOf line).1).mpr
        ⟨(ends.bottomEndOf line).2, ends.lineOfEdge_bottomEndOf line⟩
      rw [walk.bottomEndsOfLine_eq_singleton oneArity line coverage
        bottom top upperNonempty, Finset.mem_singleton] at member
      exact member
    have topEq : (ends.topEndOf line).1 = upper := by
      have member := (M.mem_topEndsOfLine line (ends.topEndOf line).1).mpr
        ⟨(ends.topEndOf line).2, ends.lineOfEdge_topEndOf line⟩
      rw [walk.topEndsOfLine_eq_singleton oneArity line coverage
        bottom top lowerNonempty, Finset.mem_singleton] at member
      exact member
    rw [bottomEq, topEq]
    exact Or.inr ⟨lowerNonempty, upperNonempty, start, walk, edgeNodup, atomNodup, coverage⟩

end Boltzmann.Molecule.RawIncidence
