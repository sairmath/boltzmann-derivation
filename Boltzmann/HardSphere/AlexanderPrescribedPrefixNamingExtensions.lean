module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixIncidence
public import Boltzmann.Molecule.LineTraversalIncidenceCoverage

/-!
# Total naming extensions restricted to actual retained identities

A retained fallback makes a map total on the ambient carrier. On retained
atoms and edges it is exactly the existing carrier equivalence and is
injective there. Every edge of a retained-atom traversal has a retained
port witness, so no fallback value represents a missing traversal object.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}

/-- Total extension using an actual retained atom as a fallback outside
the retained domain; no such outside value is used in a retained walk. -/
def atomNamingExtension (fallback : RetainedSubmoleculeAtom data completed)
    (atom : data.incidence.Atom) : (incidence data completed).Atom :=
  if member : atom ∈ completed then atomNaming data completed ⟨atom, member⟩
  else atomNaming data completed fallback

/-- Every retained atom uses exactly its original finite naming. -/
theorem atomNamingExtension_of_mem (fallback : RetainedSubmoleculeAtom data completed)
    (atom : data.incidence.Atom) (member : atom ∈ completed) :
    atomNamingExtension fallback atom = atomNaming data completed ⟨atom, member⟩ := by
  simp [atomNamingExtension, member]

/-- The total extension is injective on all literal retained atoms. -/
theorem atomNamingExtension_injOn (fallback : RetainedSubmoleculeAtom data completed) :
    Set.InjOn (atomNamingExtension fallback) {atom | atom ∈ completed} := by
  intro first hfirst second hsecond equal
  rw [atomNamingExtension_of_mem fallback first hfirst,
    atomNamingExtension_of_mem fallback second hsecond] at equal
  exact congrArg Subtype.val ((atomNaming data completed).injective equal)

/-- Total extension of retained incident-edge naming. Synthetic vacant
edges are not used as substitutes for any original incident edge. -/
def edgeNamingExtension (fallback : RetainedSubmoleculeEdge data completed)
    (edge : data.incidence.Edge) : (incidence data completed).Edge :=
  if member : EdgeMeetsAtomSubmolecule data completed edge then
    edgeNaming data completed (.inl ⟨edge, member⟩)
  else edgeNaming data completed (.inl fallback)

/-- Every retained incident edge uses exactly its original finite naming. -/
theorem edgeNamingExtension_of_meets (fallback : RetainedSubmoleculeEdge data completed)
    (edge : data.incidence.Edge) (member : EdgeMeetsAtomSubmolecule data completed edge) :
    edgeNamingExtension fallback edge = edgeNaming data completed (.inl ⟨edge, member⟩) := by
  simp [edgeNamingExtension, member]

/-- The total edge extension is injective on the actual incident-edge
carrier, so parallel bonds and both boundary identities remain distinct. -/
theorem edgeNamingExtension_injOn (fallback : RetainedSubmoleculeEdge data completed) :
    Set.InjOn (edgeNamingExtension fallback)
      {edge | EdgeMeetsAtomSubmolecule data completed edge} := by
  intro first hfirst second hsecond equal
  rw [edgeNamingExtension_of_meets fallback first hfirst,
    edgeNamingExtension_of_meets fallback second hsecond] at equal
  exact congrArg Subtype.val (Sum.inl.inj ((edgeNaming data completed).injective equal))

/-- Every recorded edge has an actual port at a retained recorded atom.
This supplies the whole domain obligation before naming a target walk. -/
theorem traversal_edges_meet_of_atoms
    {lower upper : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal lower start upper)
    (atomsInside : ∀ atom ∈ walk.atoms, atom ∈ completed) :
    ∀ edge ∈ walk.edges, EdgeMeetsAtomSubmolecule data completed edge := by
  intro edge member
  obtain ⟨atom, atomMem, port, atomEq, edgeEq⟩ := walk.exists_atom_port_of_mem_edges member
  exact ⟨port, edgeEq, atomEq ▸ atomsInside atom atomMem⟩

end Boltzmann.Molecule.AlexanderPrescribedPrefix
