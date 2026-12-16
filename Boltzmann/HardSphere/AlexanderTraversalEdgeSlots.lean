module

public import Boltzmann.Molecule.LineTraversalBoundaryEnds

/-!
# Literal edge slots and their unique oriented endpoints

The traversal constructors assign every actual edge either to a boundary
or to a consecutive child/parent pair. This is an identity of named edges,
not a count-based assignment. Nonempty-end arity and bond side arity then
give exactly the endpoint uniqueness needed by physical flight assembly.
No target path certificate, event map or physical realization is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- A nonempty end has one actual atom and one actual temporal side. -/
theorem alexander_nonemptyEnd_incidence_unique {M : RawIncidence}
    (arity : M.NonemptyEndsHaveOnePort) {edge : M.Edge} {status : EndStatus}
    (form : M.edgeForm edge = .nonemptyEnd status) {a b : M.Atom} {s t : Side}
    (first : M.EdgeAtAtomOnSide a s edge) (second : M.EdgeAtAtomOnSide b t edge) :
    a = b ∧ s = t := by
  obtain ⟨p, pa, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp first
  obtain ⟨q, qa, qs, qe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp second
  have unique := Finset.card_eq_one_iff_existsUnique.mp (arity edge status form)
  have equal : p = q := unique.unique
    ((M.mem_portsOfEdge _ _).mpr pe) ((M.mem_portsOfEdge _ _).mpr qe)
  exact ⟨pa.symm.trans ((congrArg M.portAtom equal).trans qa),
    ps.symm.trans ((congrArg M.portSide equal).trans qs)⟩

/-- An oriented bond has one actual atom on each fixed temporal side. -/
theorem alexander_bond_incidence_unique {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed) {edge : M.Edge}
    (form : M.edgeForm edge = .bond) {a b : M.Atom} {side : Side}
    (first : M.EdgeAtAtomOnSide a side edge) (second : M.EdgeAtAtomOnSide b side edge) :
    a = b := by
  obtain ⟨p, pa, ps, pe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp first
  obtain ⟨q, qa, qs, qe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp second
  have card : (M.portsOfEdgeOnSide edge side).card = 1 := by
    cases side with
    | bottom => exact orientation.bottomPort_card edge form
    | top => exact orientation.topPort_card edge form
  have equal : p = q := (Finset.card_eq_one_iff_existsUnique.mp card).unique
    ((M.mem_portsOfEdgeOnSide _ _ _).mpr ⟨pe, ps⟩)
    ((M.mem_portsOfEdgeOnSide _ _ _).mpr ⟨qe, qs⟩)
  exact pa.symm.trans ((congrArg M.portAtom equal).trans qa)

/-- Every nonempty-form edge has a literal atomic incidence. -/
theorem alexander_exists_incidence_of_ne_emptyEnd {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed) (arity : M.NonemptyEndsHaveOnePort)
    {edge : M.Edge} (nonempty : M.edgeForm edge ≠ .emptyEnd) :
    ∃ atom side, M.EdgeAtAtomOnSide atom side edge := by
  cases form : M.edgeForm edge with
  | emptyEnd => exact False.elim (nonempty form)
  | bond =>
      let bond : M.BondEdge := ⟨edge, form⟩
      let port := orientation.portOnSide bond .bottom
      exact ⟨M.portAtom port, .bottom, (M.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨port, rfl, orientation.portSide_portOnSide bond .bottom,
          orientation.portEdge_portOnSide bond .bottom⟩⟩
  | nonemptyEnd status =>
      obtain ⟨port, member, _⟩ := Finset.card_eq_one_iff_existsUnique.mp (arity edge status form)
      exact ⟨M.portAtom port, M.portSide port, (M.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨port, rfl, rfl, (M.mem_portsOfEdge _ _).mp member⟩⟩

namespace LineTraversal

/-- The finish constructor is literally last in the recorded atom list. -/
theorem alexander_atoms_eq_append_last {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom} (walk : M.LineTraversal incoming start top) :
    ∃ before, walk.atoms = before ++ [walk.lastAtom] := by
  induction walk with
  | finish => exact ⟨[], rfl⟩
  | @step incoming bond top child parent serial parentVia rest ih =>
      obtain ⟨before, split⟩ := ih
      exact ⟨child :: before, by simp only [atoms, lastAtom, split, List.cons_append]⟩

/-- Every actual edge is a boundary or the named bond between consecutive
atoms, with the original parent/child direction retained. -/
theorem alexander_edge_slot {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom} (walk : M.LineTraversal incoming start top)
    {edge : M.Edge} (member : edge ∈ walk.edges) :
    edge = incoming ∨ edge = top ∨
      ∃ before after first second,
        walk.atoms = before ++ first :: second :: after ∧ M.ParentVia edge second first := by
  induction walk with
  | finish serial =>
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with first | last
      · exact Or.inl first
      · exact Or.inr (Or.inl last)
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [edges, List.mem_cons] at member
      rcases member with rfl | member
      · exact Or.inl rfl
      · rcases ih member with rfl | rfl | ⟨before, after, first, second, split, endpoints⟩
        · obtain ⟨after, split⟩ := rest.exists_atoms_tail
          exact Or.inr (Or.inr ⟨[], after, child, parent, by simp only [atoms, split,
            List.nil_append], parentVia⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨child :: before, after, first, second,
            by simp only [atoms, split, List.cons_append], endpoints⟩)

end LineTraversal
end Boltzmann.Molecule.RawIncidence
