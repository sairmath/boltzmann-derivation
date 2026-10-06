module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixNamingExtensions
public import Boltzmann.HardSphere.AlexanderPrescribedPrefixParentTransport
public import Boltzmann.Molecule.LineTraversalTransport

/-!
# Constructor-level transport into the actual prescribed-prefix incidence

Every actual recorded serial transition and internal parent bond survives
under the fixed carrier maps. Total extensions are used only on retained
objects, and their proved injectivity transports both literal nodup lists.
No target path, end form, coverage or well-formedness premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}

/-- Construct the actual target traversal with exactly the named original
atom and edge lists. Retained witnesses justify every map application;
outside fallback values never occur in those lists. -/
theorem exists_mappedTraversal (orientation : data.incidence.BondOrientationWellFormed)
    (atomFallback : RetainedSubmoleculeAtom data completed)
    (edgeFallback : RetainedSubmoleculeEdge data completed)
    {lower upper : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal lower start upper)
    (atomsInside : ∀ atom ∈ walk.atoms, atom ∈ completed)
    (edgeNodup : walk.edges.Nodup) (atomNodup : walk.atoms.Nodup) :
    ∃ target : (incidence data completed).LineTraversal
        (edgeNamingExtension edgeFallback lower) (atomNamingExtension atomFallback start)
        (edgeNamingExtension edgeFallback upper),
      target.edges = walk.edges.map (edgeNamingExtension edgeFallback) ∧
      target.atoms = walk.atoms.map (atomNamingExtension atomFallback) ∧
      target.edges.Nodup ∧ target.atoms.Nodup := by
  have edgesMeet := traversal_edges_meet_of_atoms walk atomsInside
  let atomMap : data.incidence.Atom → (incidence data completed).Atom :=
    atomNamingExtension atomFallback
  let edgeMap : data.incidence.Edge → (incidence data completed).Edge :=
    edgeNamingExtension edgeFallback
  have serialMap : ∀ lower atom upper, (lower, atom, upper) ∈ walk.transitions →
      (incidence data completed).SerialAt (atomMap atom) (edgeMap lower) (edgeMap upper) := by
    intro lower atom upper transition
    have atomMem := walk.atom_mem_atoms_of_mem_transitions transition
    have edgeMems := walk.edges_mem_of_mem_transitions transition
    have hatom := atomsInside atom atomMem
    have hlower := edgesMeet lower edgeMems.1
    have hupper := edgesMeet upper edgeMems.2
    dsimp only [atomMap, edgeMap]
    rw [atomNamingExtension_of_mem atomFallback atom hatom,
      edgeNamingExtension_of_meets edgeFallback lower hlower,
      edgeNamingExtension_of_meets edgeFallback upper hupper]
    exact (serialAt_retained_iff ⟨atom, hatom⟩ ⟨lower, hlower⟩ ⟨upper, hupper⟩).mpr
      (walk.serialAt_of_mem_transitions transition)
  have parentMap : ∀ bond parent child,
      bond ∈ walk.edges → parent ∈ walk.atoms → child ∈ walk.atoms →
      data.incidence.ParentVia bond parent child →
      (incidence data completed).ParentVia (edgeMap bond) (atomMap parent) (atomMap child) := by
    intro bond parent child bondMem parentMem childMem parentVia
    have hbond := edgesMeet bond bondMem
    have hparent := atomsInside parent parentMem
    have hchild := atomsInside child childMem
    dsimp only [atomMap, edgeMap]
    rw [edgeNamingExtension_of_meets edgeFallback bond hbond,
      atomNamingExtension_of_mem atomFallback parent hparent,
      atomNamingExtension_of_mem atomFallback child hchild]
    exact (parentVia_naming_iff orientation ⟨bond, hbond⟩ ⟨parent, hparent⟩ ⟨child, hchild⟩).mpr
      parentVia
  have edgesInjective : Set.InjOn edgeMap {edge | edge ∈ walk.edges} := by
    intro first hfirst second hsecond equal
    exact edgeNamingExtension_injOn edgeFallback (edgesMeet first hfirst) (edgesMeet second hsecond)
      equal
  have atomsInjective : Set.InjOn atomMap {atom | atom ∈ walk.atoms} := by
    intro first hfirst second hsecond equal
    exact atomNamingExtension_injOn atomFallback (atomsInside first hfirst)
      (atomsInside second hsecond) equal
  exact ⟨walk.mapOfLocalRelations (N := incidence data completed) atomMap edgeMap serialMap parentMap,
    walk.mapOfLocalRelations_edges (N := incidence data completed) atomMap edgeMap serialMap parentMap,
    walk.mapOfLocalRelations_atoms (N := incidence data completed) atomMap edgeMap serialMap parentMap,
    walk.mapOfLocalRelations_edges_nodup (N := incidence data completed) atomMap edgeMap serialMap
      parentMap edgeNodup edgesInjective,
    walk.mapOfLocalRelations_atoms_nodup (N := incidence data completed) atomMap edgeMap serialMap
      parentMap atomNodup atomsInjective⟩

end Boltzmann.Molecule.AlexanderPrescribedPrefix
