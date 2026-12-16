module

public import Boltzmann.Molecule.DeletedClusterGraphComponents

/-!
# Actual incidence coverage in a source line traversal

Every recorded atom has a recorded serial transition, and every recorded
edge has an actual port at a recorded atom. Conversely, every actual port
at a recorded atom whose original edge has the traversal's line owner
belongs to the traversal. The converse uses the original line-path
certificate's same-atom, same-line serial-pair uniqueness.

The traversal may be a proper part of the full original line. Neither
equality with the complete edgesOfLine fiber, atom valence, layer data,
aggregate counts, nor a target molecule is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

/-- Every listed atom occurs at an actual recorded serial transition. -/
theorem exists_transition_of_mem_atoms {M : RawIncidence}
    {incoming top : M.Edge} {start atom : M.Atom}
    (walk : M.LineTraversal incoming start top) (member : atom ∈ walk.atoms) :
    ∃ lower upper : M.Edge, (lower, atom, upper) ∈ walk.transitions := by
  induction walk with
  | @finish incoming top start serial =>
      simp only [atoms, List.mem_singleton] at member
      subst atom
      exact ⟨incoming, top, by simp⟩
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [atoms, List.mem_cons] at member
      rcases member with rfl | member
      · exact ⟨incoming, bond, by simp⟩
      · rcases ih member with ⟨lower, upper, transition⟩
        exact ⟨lower, upper, by simp [transition]⟩

/-- Both original edge identities of a recorded transition occur in the walk. -/
theorem edges_mem_of_mem_transitions {M : RawIncidence}
    {incoming top lower upper : M.Edge} {start atom : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (member : (lower, atom, upper) ∈ walk.transitions) :
    lower ∈ walk.edges ∧ upper ∈ walk.edges := by
  induction walk with
  | finish =>
      simp only [transitions, List.mem_singleton, Prod.mk.injEq] at member
      rcases member with ⟨rfl, rfl, rfl⟩
      simp
  | step serial parentVia rest ih =>
      simp only [transitions, List.mem_cons] at member
      rcases member with head | tail
      · rcases head with ⟨rfl, rfl, rfl⟩
        simp
      · exact ⟨by simp [ih tail], by simp [ih tail]⟩

/-- Every listed edge has an actual original port at some listed atom.
The witness is an incidence from a recorded serial transition. -/
theorem exists_atom_port_of_mem_edges {M : RawIncidence}
    {incoming top edge : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (member : edge ∈ walk.edges) :
    ∃ atom ∈ walk.atoms, ∃ port : M.Port,
      M.portAtom port = atom ∧ M.portEdge port = edge := by
  induction walk with
  | @finish incoming top start serial =>
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · rcases (M.edgeAtAtomOnSide_iff start .bottom edge).mp serial.1 with
          ⟨port, atomEq, _, edgeEq⟩
        exact ⟨start, by simp, port, atomEq, edgeEq⟩
      · rcases (M.edgeAtAtomOnSide_iff start .top edge).mp serial.2.1 with
          ⟨port, atomEq, _, edgeEq⟩
        exact ⟨start, by simp, port, atomEq, edgeEq⟩
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [edges, List.mem_cons] at member
      rcases member with rfl | member
      · rcases (M.edgeAtAtomOnSide_iff child .bottom edge).mp serial.1 with
          ⟨port, atomEq, _, edgeEq⟩
        exact ⟨child, by simp, port, atomEq, edgeEq⟩
      · rcases ih member with ⟨atom, atomMem, port, atomEq, edgeEq⟩
        exact ⟨atom, by simp [atomMem], port, atomEq, edgeEq⟩

/-- Every listed atom lies on the actual owner of the incoming edge. -/
theorem atomOnLine_of_mem_atoms {M : RawIncidence}
    {incoming top : M.Edge} {start atom : M.Atom} {line : M.Line}
    (walk : M.LineTraversal incoming start top)
    (owner : M.lineOfEdge incoming = line) (member : atom ∈ walk.atoms) :
    M.AtomOnLine atom line := by
  rcases walk.exists_transition_of_mem_atoms member with ⟨lower, upper, transition⟩
  have serial := walk.serialAt_of_mem_transitions transition
  rcases (M.edgeAtAtomOnSide_iff atom .bottom lower).mp serial.1 with
    ⟨port, atomEq, _, edgeEq⟩
  refine ⟨port, atomEq, ?_⟩
  rw [edgeEq]
  exact walk.lineOfEdge_eq_of_mem_edges owner
    (walk.edges_mem_of_mem_transitions transition).1

/-- Every actual port at a listed atom is covered when its original edge
has this walk's owner. Other particle-line branches at the atom are excluded
by the explicit owner equality, not by a count argument. -/
theorem portEdge_mem_edges_of_atom_mem {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom} {line : M.Line}
    (walk : M.LineTraversal incoming start top) (hpath : M.LinePathWellFormed)
    (owner : M.lineOfEdge incoming = line) (port : M.Port)
    (atomMem : M.portAtom port ∈ walk.atoms)
    (portOwner : M.lineOfEdge (M.portEdge port) = line) :
    M.portEdge port ∈ walk.edges := by
  rcases walk.exists_transition_of_mem_atoms atomMem with
    ⟨lower, upper, transition⟩
  have walkSerial := walk.serialAt_of_mem_transitions transition
  have walkEdges := walk.edges_mem_of_mem_transitions transition
  have walkOwner := walk.lineOfEdge_eq_of_mem_edges owner walkEdges.1
  have incidence : M.EdgeAtAtomOnSide (M.portAtom port) (M.portSide port)
      (M.portEdge port) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, rfl⟩
  rcases hpath.exists_serialAt_of_incidence incidence with
    ⟨sourceLower, sourceUpper, sourceSerial, sourceEdge⟩
  have sourceOwner : M.lineOfEdge sourceLower = line := by
    rcases sourceEdge with equal | equal
    · exact (congrArg M.lineOfEdge equal).symm.trans portOwner
    · exact sourceSerial.2.2.trans
        ((congrArg M.lineOfEdge equal).symm.trans portOwner)
  have same := M.serialAt_edges_eq_of_same_atom_line hpath
    sourceOwner walkOwner sourceSerial walkSerial
  rcases sourceEdge with equal | equal
  · rw [equal, same.1]
    exact walkEdges.1
  · rw [equal, same.2]
    exact walkEdges.2

/-- For an edge of the actual walk owner, membership is exactly incidence
to a listed atom, retaining the actual original port witness. -/
theorem mem_edges_iff_exists_atom_port {M : RawIncidence}
    {incoming top edge : M.Edge} {start : M.Atom} {line : M.Line}
    (walk : M.LineTraversal incoming start top) (hpath : M.LinePathWellFormed)
    (owner : M.lineOfEdge incoming = line) (edgeOwner : M.lineOfEdge edge = line) :
    edge ∈ walk.edges ↔ ∃ atom ∈ walk.atoms, ∃ port : M.Port,
      M.portAtom port = atom ∧ M.portEdge port = edge := by
  constructor
  · exact walk.exists_atom_port_of_mem_edges
  · rintro ⟨atom, atomMem, port, atomEq, edgeEq⟩
    have portMem := walk.portEdge_mem_edges_of_atom_mem hpath owner port
      (atomEq ▸ atomMem) ((congrArg M.lineOfEdge edgeEq).trans edgeOwner)
    simpa only [edgeEq] using portMem

end Boltzmann.Molecule.RawIncidence.LineTraversal
