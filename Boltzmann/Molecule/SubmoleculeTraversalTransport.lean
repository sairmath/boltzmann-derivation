module

public import Boltzmann.Molecule.Submolecule
public import Boltzmann.Molecule.LineTraversalTransport
public import Boltzmann.Molecule.LineTraversalIncidenceCoverage

/-!
# Exact original traversal transport through an induced realization

Original oriented parent bonds between retained atoms map to their actual
retained target edge, including its oriented endpoint ports. A selected
original traversal therefore transports constructor by constructor, with
its exact ordered edge and atom lists and both nodup certificates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AtomSubmoleculeRealization
open Classical
noncomputable section

variable {ambient target : MoleculeData} {selected : AtomSubmolecule ambient}
variable (realization : AtomSubmoleculeRealization ambient target selected)

/-- Every retained original side incidence maps through its actual port,
edge and atom equivalences, retaining the side. -/
theorem edgeAtAtomOnSide_map
    (atom : RetainedSubmoleculeAtom ambient selected) (side : Side)
    (edge : RetainedSubmoleculeEdge ambient selected)
    (incident : ambient.incidence.EdgeAtAtomOnSide atom.1 side edge.1) :
    target.incidence.EdgeAtAtomOnSide (realization.atomEquiv atom) side
      (realization.edgeEquiv edge).1 := by
  obtain ⟨port, portAtom, portSide, portEdge⟩ :=
    (ambient.incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
  let retained : RetainedSubmoleculePort ambient selected := ⟨port, portAtom ▸ atom.2⟩
  apply (target.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
  refine ⟨realization.portEquiv retained, ?_, ?_, ?_⟩
  · exact (realization.portAtom_map retained).trans
      (congrArg realization.atomEquiv (Subtype.ext portAtom))
  · exact (realization.portSide_map retained).trans portSide
  · exact (realization.portEdge_map retained).trans
      (congrArg (fun e => (realization.edgeEquiv e).1) (Subtype.ext portEdge))

/-- The actual original parent bond between two retained atoms maps to
that exact retained target edge, with both oriented incidences. Internality
is derived from ambient side-incidence uniqueness. -/
theorem parentVia_map
    (edge : RetainedSubmoleculeEdge ambient selected)
    (parent child : RetainedSubmoleculeAtom ambient selected)
    (original : ambient.incidence.ParentVia edge.1 parent.1 child.1) :
    target.incidence.ParentVia (realization.edgeEquiv edge).1
      (realization.atomEquiv parent) (realization.atomEquiv child) := by
  have internal : BondInternalToAtomSubmolecule ambient selected edge.1 := by
    refine ⟨original.1, ?_⟩
    intro port member
    have portEdge := (ambient.incidence.mem_portsOfEdge edge.1 port).mp member
    cases side : ambient.incidence.portSide port with
    | bottom =>
      have incident : ambient.incidence.EdgeAtAtomOnSide
          (ambient.incidence.portAtom port) .bottom edge.1 :=
        (ambient.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, portEdge⟩
      have same := realization.ambientWellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
        incident original.2.1
      exact same ▸ parent.2
    | top =>
      have incident : ambient.incidence.EdgeAtAtomOnSide
          (ambient.incidence.portAtom port) .top edge.1 :=
        (ambient.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, portEdge⟩
      have same := realization.ambientWellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
        incident original.2.2
      exact same ▸ child.2
  exact ⟨realization.internalBond_targetForm edge internal,
    realization.edgeAtAtomOnSide_map parent .bottom edge original.2.1,
    realization.edgeAtAtomOnSide_map child .top edge original.2.2⟩

/-- A wholly retained original traversal has a genuine target traversal
whose edge and atom lists are EXACTLY the mapped original lists. The total
maps read the true realization on every retained original carrier; their
values outside that carrier have no asserted geometric meaning. -/
theorem exists_mapped_traversal
    {incoming top : ambient.incidence.Edge} {start : ambient.incidence.Atom}
    (walk : ambient.incidence.LineTraversal incoming start top)
    (retainedAtoms : ∀ atom ∈ walk.atoms, atom ∈ selected) :
    ∃ (atomMap : ambient.incidence.Atom → target.incidence.Atom)
        (edgeMap : ambient.incidence.Edge → target.incidence.Edge),
      (∀ (atom : ambient.incidence.Atom) (member : atom ∈ selected),
        atomMap atom = realization.atomEquiv ⟨atom, member⟩) ∧
      (∀ (edge : ambient.incidence.Edge) (meets : EdgeMeetsAtomSubmolecule ambient selected edge),
        edgeMap edge = (realization.edgeEquiv ⟨edge, meets⟩).1) ∧
      ∃ mapped : target.incidence.LineTraversal (edgeMap incoming) (atomMap start) (edgeMap top),
        mapped.edges = walk.edges.map edgeMap ∧ mapped.atoms = walk.atoms.map atomMap ∧
        (walk.edges.Nodup → mapped.edges.Nodup) ∧
        (walk.atoms.Nodup → mapped.atoms.Nodup) := by
  have edgesMeet : ∀ edge ∈ walk.edges, EdgeMeetsAtomSubmolecule ambient selected edge := by
    intro edge member
    obtain ⟨atom, atomMember, port, portAtom, portEdge⟩ := walk.exists_atom_port_of_mem_edges member
    exact ⟨port, portEdge, portAtom ▸ retainedAtoms atom atomMember⟩
  let atomMap := fun atom : ambient.incidence.Atom =>
    if member : atom ∈ selected then realization.atomEquiv ⟨atom, member⟩
    else realization.atomEquiv ⟨start, retainedAtoms start walk.current_mem_atoms⟩
  let edgeMap := fun edge : ambient.incidence.Edge =>
    if meets : EdgeMeetsAtomSubmolecule ambient selected edge then
      (realization.edgeEquiv ⟨edge, meets⟩).1
    else (realization.edgeEquiv ⟨incoming, edgesMeet incoming walk.incoming_mem_edges⟩).1
  have atomRead (atom : ambient.incidence.Atom) (member : atom ∈ selected) :
      atomMap atom = realization.atomEquiv ⟨atom, member⟩ := by simp only [atomMap, dite_eq_left member]
  have edgeRead (edge : ambient.incidence.Edge) (meets : EdgeMeetsAtomSubmolecule ambient selected edge) :
      edgeMap edge = (realization.edgeEquiv ⟨edge, meets⟩).1 := by simp only [edgeMap, dite_eq_left meets]
  have serialMap : ∀ lower atom upper, (lower, atom, upper) ∈ walk.transitions →
      target.incidence.SerialAt (atomMap atom) (edgeMap lower) (edgeMap upper) := by
    intro lower atom upper member
    have atomMember := retainedAtoms atom (walk.atom_mem_atoms_of_mem_transitions member)
    have edgeMembers := walk.edges_mem_of_mem_transitions member
    rw [atomRead atom atomMember, edgeRead lower (edgesMeet lower edgeMembers.1),
      edgeRead upper (edgesMeet upper edgeMembers.2)]
    exact (realization.serialAt_map_iff _ _ _).mpr (walk.serialAt_of_mem_transitions member)
  have parentMap : ∀ bond parent child,
      bond ∈ walk.edges → parent ∈ walk.atoms → child ∈ walk.atoms →
      ambient.incidence.ParentVia bond parent child →
      target.incidence.ParentVia (edgeMap bond) (atomMap parent) (atomMap child) := by
    intro bond parent child bondMember parentMember childMember original
    rw [edgeRead bond (edgesMeet bond bondMember), atomRead parent (retainedAtoms parent parentMember),
      atomRead child (retainedAtoms child childMember)]
    exact realization.parentVia_map _ _ _ original
  refine ⟨atomMap, edgeMap, atomRead, edgeRead,
    walk.mapOfLocalRelations atomMap edgeMap serialMap parentMap,
    walk.mapOfLocalRelations_edges atomMap edgeMap serialMap parentMap,
    walk.mapOfLocalRelations_atoms atomMap edgeMap serialMap parentMap, ?_, ?_⟩
  · intro nodup
    apply walk.mapOfLocalRelations_edges_nodup atomMap edgeMap serialMap parentMap nodup
    intro first firstMember second secondMember equal
    rw [edgeRead first (edgesMeet first firstMember), edgeRead second (edgesMeet second secondMember)] at equal
    exact congrArg Subtype.val (realization.edgeEquiv.injective (Subtype.ext equal))
  · intro nodup
    apply walk.mapOfLocalRelations_atoms_nodup atomMap edgeMap serialMap parentMap nodup
    intro first firstMember second secondMember equal
    rw [atomRead first (retainedAtoms first firstMember), atomRead second (retainedAtoms second secondMember)] at equal
    exact congrArg Subtype.val (realization.atomEquiv.injective equal)

end
end Boltzmann.Molecule.AtomSubmoleculeRealization
