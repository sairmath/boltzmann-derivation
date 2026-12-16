module

public import Boltzmann.Molecule.LinePath

/-!
# Complete end fibers of an actual oriented traversal

Every recorded edge other than the two indexed boundaries is an actual
parent bond, directly from the traversal constructors. A nonempty end
cannot be both bottom and top: its complete one-port fiber identifies the
two proposed port witnesses, whose sides would then be equal.

An exact whole owned-edge fiber and actual boundary end facts therefore
determine both complete end fibers as their precise boundary singletons.
Each result only needs the opposite boundary to be nonempty. No nodup,
line-end/path well-formedness, acyclicity, or target uniqueness is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- Exact one-port arity excludes opposite end sides on one nonempty edge. -/
theorem not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd (M : RawIncidence)
    (arity : M.NonemptyEndsHaveOnePort) {edge : M.Edge}
    (nonempty : M.edgeForm edge ≠ .emptyEnd) :
    ¬(M.IsBottomEnd edge ∧ M.IsTopEnd edge) := by
  rintro ⟨bottom, top⟩
  rcases (M.isBottomEnd_iff edge).mp bottom with ⟨isEnd, empty | ⟨p, hp, pside⟩⟩
  · exact nonempty empty
  rcases (M.isTopEnd_iff edge).mp top with ⟨_, empty | ⟨q, hq, qside⟩⟩
  · exact nonempty empty
  have nonemptyForm : ∃ status, M.edgeForm edge = .nonemptyEnd status := by
    rcases (M.mem_endEdges edge).mp isEnd with free | fixed | empty
    · exact ⟨.free, free⟩
    · exact ⟨.fixed, fixed⟩
    · exact False.elim (nonempty empty)
  obtain ⟨status, form⟩ := nonemptyForm
  have uniquePort : ∃! port : M.Port, port ∈ M.portsOfEdge edge :=
    Finset.card_eq_one_iff_existsUnique.mp (arity edge status form)
  have equalPort : p = q := uniquePort.unique hp hq
  have equalSide : Side.bottom = Side.top :=
    pside.symm.trans ((congrArg M.portSide equalPort).trans qside)
  cases equalSide

namespace LineTraversal

/-- The complete constructor-level classification of every recorded edge:
it is one of the indexed boundaries or an actual parent bond. -/
theorem eq_incoming_or_eq_top_or_bond_of_mem_edges {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) {edge : M.Edge}
    (member : edge ∈ walk.edges) :
    edge = incoming ∨ edge = top ∨ M.edgeForm edge = .bond := by
  induction walk with
  | finish serial =>
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at member
      exact member.elim Or.inl (fun equal => Or.inr (Or.inl equal))
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [edges, List.mem_cons] at member
      rcases member with equal | member
      · exact Or.inl equal
      rcases ih member with equal | equal | form
      · exact Or.inr (Or.inr (equal ▸ parentVia.1))
      · exact Or.inr (Or.inl equal)
      · exact Or.inr (Or.inr form)

/-- Exact traversal coverage determines the complete bottom-end fiber;
only the opposite (top) boundary needs an explicit nonempty premise. -/
theorem bottomEndsOfLine_eq_singleton {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (arity : M.NonemptyEndsHaveOnePort) (line : M.Line)
    (coverage : walk.edges.toFinset = M.edgesOfLine line)
    (bottomEnd : M.IsBottomEnd incoming) (topEnd : M.IsTopEnd top)
    (topNonempty : M.edgeForm top ≠ .emptyEnd) :
    M.bottomEndsOfLine line = {incoming} := by
  have incomingOwner : M.lineOfEdge incoming = line := by
    apply (M.mem_edgesOfLine line incoming).mp
    rw [← coverage]
    exact List.mem_toFinset.mpr walk.incoming_mem_edges
  ext edge
  rw [M.mem_bottomEndsOfLine, Finset.mem_singleton]
  constructor
  · rintro ⟨isEnd, owner⟩
    have member : edge ∈ walk.edges := by
      apply List.mem_toFinset.mp
      rw [coverage]
      exact (M.mem_edgesOfLine line edge).mpr owner
    rcases walk.eq_incoming_or_eq_top_or_bond_of_mem_edges member with
      equal | equal | form
    · exact equal
    · exact False.elim (M.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
        arity topNonempty ⟨equal ▸ isEnd, topEnd⟩)
    · have endForm := ((M.isBottomEnd_iff edge).mp isEnd).1
      simp [form] at endForm
  · rintro rfl
    exact ⟨bottomEnd, incomingOwner⟩

/-- Exact traversal coverage determines the complete top-end fiber;
only the opposite (incoming) boundary needs an explicit nonempty premise. -/
theorem topEndsOfLine_eq_singleton {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (arity : M.NonemptyEndsHaveOnePort) (line : M.Line)
    (coverage : walk.edges.toFinset = M.edgesOfLine line)
    (bottomEnd : M.IsBottomEnd incoming) (topEnd : M.IsTopEnd top)
    (incomingNonempty : M.edgeForm incoming ≠ .emptyEnd) :
    M.topEndsOfLine line = {top} := by
  have topOwner : M.lineOfEdge top = line := by
    apply (M.mem_edgesOfLine line top).mp
    rw [← coverage]
    exact List.mem_toFinset.mpr walk.top_mem_edges
  ext edge
  rw [M.mem_topEndsOfLine, Finset.mem_singleton]
  constructor
  · rintro ⟨isEnd, owner⟩
    have member : edge ∈ walk.edges := by
      apply List.mem_toFinset.mp
      rw [coverage]
      exact (M.mem_edgesOfLine line edge).mpr owner
    rcases walk.eq_incoming_or_eq_top_or_bond_of_mem_edges member with
      equal | equal | form
    · exact False.elim (M.not_isBottomEnd_and_isTopEnd_of_ne_emptyEnd
        arity incomingNonempty ⟨bottomEnd, equal ▸ isEnd⟩)
    · exact equal
    · have endForm := ((M.isTopEnd_iff edge).mp isEnd).1
      simp [form] at endForm
  · rintro rfl
    exact ⟨topEnd, topOwner⟩

end LineTraversal

end Boltzmann.Molecule.RawIncidence
