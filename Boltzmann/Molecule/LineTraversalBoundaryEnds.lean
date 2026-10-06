module

public import Boltzmann.Molecule.LineTraversalAtomOrder

/-!
# Actual nonempty boundary ends from parent acyclicity

An actual oriented traversal whose recorded atoms exhaust its owner's
atom fiber cannot have a bond at either boundary. Such a bond supplies
an opposite-side atom of the same owner, hence another recorded atom.
The actual ancestor order then closes a parent cycle. Empty-end arity
excludes an empty boundary because its recorded incidence has a real port.

Arity and a nodup edge list alone do not replace this acyclicity argument.
No line-end or line-path well-formedness certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- An actual atomic port excludes emptyEnd form under the empty-edge arity law. -/
theorem edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide (M : RawIncidence)
    (arity : M.EmptyEndsHaveNoPorts) {atom : M.Atom} {side : Side} {edge : M.Edge}
    (incidence : M.EdgeAtAtomOnSide atom side edge) : M.edgeForm edge ≠ .emptyEnd := by
  intro empty
  rcases (M.edgeAtAtomOnSide_iff atom side edge).mp incidence with
    ⟨port, _, _, edgeEq⟩
  have member := (M.mem_portsOfEdge edge port).mpr edgeEq
  rw [M.portsOfEdge_eq_empty_of_emptyEnd arity empty] at member
  exact Finset.notMem_empty port member

namespace LineTraversal

/-- An incoming boundary bond would close a real parent cycle through
the COMPLETE recorded atom fiber of the same owner. -/
theorem incoming_ne_bond_of_acyclic_atom_coverage {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (orientation : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (line : M.Line) (owner : M.lineOfEdge incoming = line)
    (atomsComplete : ∀ atom : M.Atom, M.AtomOnLine atom line → atom ∈ walk.atoms) :
    M.edgeForm incoming ≠ .bond := by
  intro bondForm
  let bond : M.BondEdge := ⟨incoming, bondForm⟩
  let port := orientation.portOnSide bond .top
  have edgeEq : M.portEdge port = incoming := orientation.portEdge_portOnSide bond .top
  have sideEq : M.portSide port = .top := orientation.portSide_portOnSide bond .top
  have onLine : M.AtomOnLine (M.portAtom port) line :=
    ⟨port, rfl, (congrArg M.lineOfEdge edgeEq).trans owner⟩
  have member := atomsComplete (M.portAtom port) onLine
  have ancestor := walk.isAncestor_start_of_mem_atoms member
  have parent : M.Parent start (M.portAtom port) :=
    ⟨incoming, bondForm, walk.edgeAtAtomOnSide_incoming,
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, sideEq, edgeEq⟩⟩
  rcases (M.isAncestor_iff_eq_or_precedes _ _).mp ancestor with equal | precedes
  · exact acyclic.parent_ne parent equal
  · exact acyclic.precedes_asymm (M.precedes_of_parent parent) precedes

/-- A top boundary bond would close the dual real parent cycle through
the actual final recorded atom and the COMPLETE same-owner atom fiber. -/
theorem top_ne_bond_of_acyclic_atom_coverage {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (orientation : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (line : M.Line) (owner : M.lineOfEdge incoming = line)
    (atomsComplete : ∀ atom : M.Atom, M.AtomOnLine atom line → atom ∈ walk.atoms) :
    M.edgeForm top ≠ .bond := by
  intro bondForm
  let bond : M.BondEdge := ⟨top, bondForm⟩
  let port := orientation.portOnSide bond .bottom
  have edgeEq : M.portEdge port = top := orientation.portEdge_portOnSide bond .bottom
  have sideEq : M.portSide port = .bottom := orientation.portSide_portOnSide bond .bottom
  have topOwner := walk.lineOfEdge_eq_of_mem_edges owner walk.top_mem_edges
  have onLine : M.AtomOnLine (M.portAtom port) line :=
    ⟨port, rfl, (congrArg M.lineOfEdge edgeEq).trans topOwner⟩
  have member := atomsComplete (M.portAtom port) onLine
  have ancestor := walk.lastAtom_isAncestor_of_mem_atoms member
  have parent : M.Parent (M.portAtom port) walk.lastAtom :=
    ⟨top, bondForm, (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, sideEq, edgeEq⟩,
      walk.edgeAtAtomOnSide_top_lastAtom⟩
  rcases (M.isAncestor_iff_eq_or_precedes _ _).mp ancestor with equal | precedes
  · exact acyclic.parent_ne parent equal
  · exact acyclic.precedes_asymm (M.precedes_of_parent parent) precedes

/-- The boundaries are actual bottom/top ends and neither is empty.
The free/fixed status is not overwritten or assumed. -/
theorem boundary_endFacts_of_acyclic_atom_coverage {M : RawIncidence}
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (orientation : M.BondOrientationWellFormed) (acyclic : M.ParentAcyclic)
    (emptyArity : M.EmptyEndsHaveNoPorts)
    (line : M.Line) (owner : M.lineOfEdge incoming = line)
    (atomsComplete : ∀ atom : M.Atom, M.AtomOnLine atom line → atom ∈ walk.atoms) :
    M.IsBottomEnd incoming ∧ M.IsTopEnd top ∧
      M.edgeForm incoming ≠ .emptyEnd ∧ M.edgeForm top ≠ .emptyEnd := by
  have incomingNotBond := walk.incoming_ne_bond_of_acyclic_atom_coverage
    orientation acyclic line owner atomsComplete
  have topNotBond := walk.top_ne_bond_of_acyclic_atom_coverage
    orientation acyclic line owner atomsComplete
  have lowerIncidence := walk.edgeAtAtomOnSide_incoming
  have upperIncidence := walk.edgeAtAtomOnSide_top_lastAtom
  have incomingNotEmpty := M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide
    emptyArity lowerIncidence
  have topNotEmpty := M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide emptyArity upperIncidence
  refine ⟨?_, ?_, incomingNotEmpty, topNotEmpty⟩
  · rw [M.isBottomEnd_iff]
    refine ⟨?_, Or.inr ?_⟩
    · cases form : M.edgeForm incoming with
      | bond => exact False.elim (incomingNotBond form)
      | emptyEnd => exact False.elim (incomingNotEmpty form)
      | nonemptyEnd status => cases status <;> simp [form]
    · rcases (M.edgeAtAtomOnSide_iff _ _ _).mp lowerIncidence with
        ⟨port, _, sideEq, edgeEq⟩
      exact ⟨port, (M.mem_portsOfEdge _ _).mpr edgeEq, sideEq⟩
  · rw [M.isTopEnd_iff]
    refine ⟨?_, Or.inr ?_⟩
    · cases form : M.edgeForm top with
      | bond => exact False.elim (topNotBond form)
      | emptyEnd => exact False.elim (topNotEmpty form)
      | nonemptyEnd status => cases status <;> simp [form]
    · rcases (M.edgeAtAtomOnSide_iff _ _ _).mp upperIncidence with
        ⟨port, _, sideEq, edgeEq⟩
      exact ⟨port, (M.mem_portsOfEdge _ _).mpr edgeEq, sideEq⟩

end LineTraversal

end Boltzmann.Molecule.RawIncidence
