module

public import Boltzmann.Molecule.AllLineAtomPrefixRawIncidence
public import Boltzmann.Molecule.LineTraversalTransport
public import Boltzmann.Molecule.LineTraversalIncidenceCoverage

/-!
# Actual original walks in the all-line raw atom prefix

Locked source: arXiv:2408.07818v3, Definitions 3.1(1c),(2),(5),
3.5, 3.17 with Footnote 6, and 8.1(3), printed pages 25--27,
30 and 67--68. Every actual source walk whose recorded atoms are
selected transports to a genuine traversal in the literal all-line raw
prefix. Its exact atom and edge lists are the mapped original lists.

No seriality or parent-preservation map is an input. Actual source
seriality uses the exact retained-incidence bridge. For an original
parent bond with both endpoints selected, source side-arity uniqueness
shows that EVERY bond port is based at one of those endpoints. Its
source-determined induced form is therefore a bond, not a crossing end.

Total naming maps use the walk's own selected start atom and retained
incoming edge as defaults. They equal the fixed retained-carrier encoding
on every selected atom and every retained original edge, so no recorded
value uses a default. Injectivity on these actual domains proves nodup
transport without claiming global injectivity of the total maps.

All original lines remain those of the all-line raw construction. The
walk need not start or end at an end in the original molecule; in the
descendant-closed application the preceding prefix construction supplies
the original bottom end and exact retained edge fiber. No target end,
line-path, layer, link, realization or complete well-formedness certificate
is assumed here. No history oracle or prescribed dynamics is identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

private theorem edgeMeets_of_mem_selected_walk
    (data : MoleculeData) (selected : AtomSubmolecule data)
    {incoming top : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming start top)
    (selectedAtoms : ∀ atom ∈ walk.atoms, atom ∈ selected)
    (edge : data.incidence.Edge) (member : edge ∈ walk.edges) :
    EdgeMeetsAtomSubmolecule data selected edge := by
  obtain ⟨atom, atomMember, port, atomEq, edgeEq⟩ :=
    walk.exists_atom_port_of_mem_edges member
  refine ⟨port, edgeEq, ?_⟩
  rw [atomEq]
  exact selectedAtoms atom atomMember

/-- The actual selected start atom makes naming total; every retained
atom uses its own exact carrier encoding instead of this default. -/
def allLineAtomPrefixTraversalAtomMap (data : MoleculeData)
    (selected : AtomSubmolecule data)
    {incoming top : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming start top)
    (selectedAtoms : ∀ atom ∈ walk.atoms, atom ∈ selected)
    (atom : data.incidence.Atom) : (data.allLineAtomPrefixRawIncidence selected).Atom :=
  if member : atom ∈ selected then
    data.allLineAtomPrefixAtomEquivIdentity selected ⟨atom, member⟩
  else data.allLineAtomPrefixAtomEquivIdentity selected
    ⟨start, selectedAtoms start walk.current_mem_atoms⟩

/-- The walk's actual incoming edge makes edge naming total. No synthetic
empty edge is used as a substitute for a recorded original edge. -/
def allLineAtomPrefixTraversalEdgeMap (data : MoleculeData)
    (selected : AtomSubmolecule data)
    {incoming top : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming start top)
    (selectedAtoms : ∀ atom ∈ walk.atoms, atom ∈ selected)
    (edge : data.incidence.Edge) : (data.allLineAtomPrefixRawIncidence selected).Edge :=
  if member : EdgeMeetsAtomSubmolecule data selected edge then
    data.allLineAtomPrefixEdgeEquivIdentity selected (.inl ⟨edge, member⟩)
  else data.allLineAtomPrefixEdgeEquivIdentity selected
    (.inl ⟨incoming, edgeMeets_of_mem_selected_walk data selected walk selectedAtoms
      incoming walk.incoming_mem_edges⟩)

/-- Total atom naming is exact on the ENTIRE retained atom carrier. -/
theorem allLineAtomPrefixTraversalAtomMap_of_mem (data : MoleculeData)
    (selected : AtomSubmolecule data)
    {incoming top : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming start top)
    (selectedAtoms : ∀ atom ∈ walk.atoms, atom ∈ selected)
    (atom : data.incidence.Atom) (member : atom ∈ selected) :
    data.allLineAtomPrefixTraversalAtomMap selected walk selectedAtoms atom =
      data.allLineAtomPrefixAtomEquivIdentity selected ⟨atom, member⟩ := by
  simp only [allLineAtomPrefixTraversalAtomMap, dite_eq_left member]

/-- Total edge naming is exact on the ENTIRE retained original edge carrier. -/
theorem allLineAtomPrefixTraversalEdgeMap_of_meets (data : MoleculeData)
    (selected : AtomSubmolecule data)
    {incoming top : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming start top)
    (selectedAtoms : ∀ atom ∈ walk.atoms, atom ∈ selected)
    (edge : data.incidence.Edge) (member : EdgeMeetsAtomSubmolecule data selected edge) :
    data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms edge =
      data.allLineAtomPrefixEdgeEquivIdentity selected (.inl ⟨edge, member⟩) := by
  simp only [allLineAtomPrefixTraversalEdgeMap, dite_eq_left member]

/-- An actual original parent bond between selected atoms remains a parent
bond in the target. The proof derives all-port retention from original
side-arity uniqueness; internality is not an extra hypothesis. -/
theorem allLineAtomPrefixRawIncidence_parentVia_of_original (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (edge : RetainedSubmoleculeEdge data selected)
    (parent child : RetainedSubmoleculeAtom data selected)
    (original : data.incidence.ParentVia edge.1 parent.1 child.1) :
    (data.allLineAtomPrefixRawIncidence selected).ParentVia
      (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge))
      (data.allLineAtomPrefixAtomEquivIdentity selected parent)
      (data.allLineAtomPrefixAtomEquivIdentity selected child) := by
  have internal : BondInternalToAtomSubmolecule data selected edge.1 := by
    refine ⟨original.1, ?_⟩
    intro port portMember
    have portEdge := (data.incidence.mem_portsOfEdge edge.1 port).mp portMember
    cases side : data.incidence.portSide port with
    | bottom =>
        have incidence : data.incidence.EdgeAtAtomOnSide
            (data.incidence.portAtom port) .bottom edge.1 :=
          (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, portEdge⟩
        have atomEq := hWF.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
          incidence original.2.1
        rw [atomEq]
        exact parent.2
    | top =>
        have incidence : data.incidence.EdgeAtAtomOnSide
            (data.incidence.portAtom port) .top edge.1 :=
          (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, portEdge⟩
        have atomEq := hWF.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
          incidence original.2.2
        rw [atomEq]
        exact child.2
  refine ⟨?_,
    (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff selected parent .bottom edge).mpr
      original.2.1,
    (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff selected child .top edge).mpr
      original.2.2⟩
  rw [data.allLineAtomPrefixRawIncidence_edgeForm_naming selected (.inl edge)]
  exact (data.allLineAtomPrefixEdgeForm_retained selected edge).unique (.internalBond internal)

/-- Construct the genuine target walk with its exact mapped lists and
both nodup implications. All local transport facts are derived from the
original walk, retained carrier maps and source well-formedness. -/
theorem exists_allLineAtomPrefixTraversal (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    {incoming top : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming start top)
    (selectedAtoms : ∀ atom ∈ walk.atoms, atom ∈ selected) :
    ∃ target : (data.allLineAtomPrefixRawIncidence selected).LineTraversal
        (data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms incoming)
        (data.allLineAtomPrefixTraversalAtomMap selected walk selectedAtoms start)
        (data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms top),
      target.edges = walk.edges.map
          (data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms) ∧
        target.atoms = walk.atoms.map
          (data.allLineAtomPrefixTraversalAtomMap selected walk selectedAtoms) ∧
        (walk.edges.Nodup → target.edges.Nodup) ∧
        (walk.atoms.Nodup → target.atoms.Nodup) := by
  let atomMap := data.allLineAtomPrefixTraversalAtomMap selected walk selectedAtoms
  let edgeMap := data.allLineAtomPrefixTraversalEdgeMap selected walk selectedAtoms
  have edgesMeet := edgeMeets_of_mem_selected_walk data selected walk selectedAtoms
  have serialMap : ∀ lower atom upper, (lower, atom, upper) ∈ walk.transitions →
      (data.allLineAtomPrefixRawIncidence selected).SerialAt
        (atomMap atom) (edgeMap lower) (edgeMap upper) := by
    intro lower atom upper transition
    have atomMember := walk.atom_mem_atoms_of_mem_transitions transition
    have edgeMembers := walk.edges_mem_of_mem_transitions transition
    have retainedAtom := selectedAtoms atom atomMember
    have retainedLower := edgesMeet lower edgeMembers.1
    have retainedUpper := edgesMeet upper edgeMembers.2
    dsimp only [atomMap, edgeMap]
    rw [data.allLineAtomPrefixTraversalAtomMap_of_mem selected walk selectedAtoms atom retainedAtom,
      data.allLineAtomPrefixTraversalEdgeMap_of_meets selected walk selectedAtoms lower retainedLower,
      data.allLineAtomPrefixTraversalEdgeMap_of_meets selected walk selectedAtoms upper retainedUpper]
    exact (data.allLineAtomPrefixRawIncidence_serialAt_iff selected
      ⟨atom, retainedAtom⟩ ⟨lower, retainedLower⟩ ⟨upper, retainedUpper⟩).mpr
        (walk.serialAt_of_mem_transitions transition)
  have parentMap : ∀ bond parent child,
      bond ∈ walk.edges → parent ∈ walk.atoms → child ∈ walk.atoms →
        data.incidence.ParentVia bond parent child →
          (data.allLineAtomPrefixRawIncidence selected).ParentVia
            (edgeMap bond) (atomMap parent) (atomMap child) := by
    intro bond parent child bondMember parentMember childMember original
    have retainedBond := edgesMeet bond bondMember
    have retainedParent := selectedAtoms parent parentMember
    have retainedChild := selectedAtoms child childMember
    dsimp only [atomMap, edgeMap]
    rw [data.allLineAtomPrefixTraversalEdgeMap_of_meets selected walk selectedAtoms bond retainedBond,
      data.allLineAtomPrefixTraversalAtomMap_of_mem selected walk selectedAtoms parent retainedParent,
      data.allLineAtomPrefixTraversalAtomMap_of_mem selected walk selectedAtoms child retainedChild]
    exact data.allLineAtomPrefixRawIncidence_parentVia_of_original hWF selected
      ⟨bond, retainedBond⟩ ⟨parent, retainedParent⟩ ⟨child, retainedChild⟩ original
  have edgesInjective : Set.InjOn edgeMap {edge | edge ∈ walk.edges} := by
    intro first firstMember second secondMember equal
    dsimp only [edgeMap] at equal
    rw [data.allLineAtomPrefixTraversalEdgeMap_of_meets selected walk selectedAtoms
        first (edgesMeet first firstMember),
      data.allLineAtomPrefixTraversalEdgeMap_of_meets selected walk selectedAtoms
        second (edgesMeet second secondMember)] at equal
    exact congrArg Subtype.val (Sum.inl.inj
      ((data.allLineAtomPrefixEdgeEquivIdentity selected).injective equal))
  have atomsInjective : Set.InjOn atomMap {atom | atom ∈ walk.atoms} := by
    intro first firstMember second secondMember equal
    dsimp only [atomMap] at equal
    rw [data.allLineAtomPrefixTraversalAtomMap_of_mem selected walk selectedAtoms
        first (selectedAtoms first firstMember),
      data.allLineAtomPrefixTraversalAtomMap_of_mem selected walk selectedAtoms
        second (selectedAtoms second secondMember)] at equal
    exact congrArg Subtype.val
      ((data.allLineAtomPrefixAtomEquivIdentity selected).injective equal)
  exact ⟨walk.mapOfLocalRelations atomMap edgeMap serialMap parentMap,
    walk.mapOfLocalRelations_edges atomMap edgeMap serialMap parentMap,
    walk.mapOfLocalRelations_atoms atomMap edgeMap serialMap parentMap,
    fun nodup ↦ walk.mapOfLocalRelations_edges_nodup atomMap edgeMap serialMap parentMap
      nodup edgesInjective,
    fun nodup ↦ walk.mapOfLocalRelations_atoms_nodup atomMap edgeMap serialMap parentMap
      nodup atomsInjective⟩

end

end Boltzmann.Molecule.MoleculeData
