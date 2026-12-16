module

public import Boltzmann.Molecule.LayerCutNamingExtensions
public import Boltzmann.Molecule.LayerCutRawRelations
public import Boltzmann.Molecule.LineTraversalTransport

/-!
# Genuine traversals in the actual finite-named temporal raw incidence

The local relation-preservation obligations of constructor transport are
discharged by actual layer incidences and the exact ParentVia bridge.
Total extensions agree with the fixed finite carrier naming at EVERY
recorded atom and edge. No target relation-preservation hypothesis,
target end form, line-end certificate, or target path certificate is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

set_option maxHeartbeats 1200000 in
/-- An actual same-layer source walk gives a genuine walk in the fixed raw
cut incidence, with the exact mapped lists and both nodup certificates.
Fallbacks affect no recorded atom or edge. -/
theorem exists_layerCutRawTraversal_withFallback (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (linkCount : ℕ)
    (atomFallback : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (edgeFallback : data.LayerIncidentEdge layer)
    {incoming top : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming start top)
    (atomsInLayer : ∀ atom ∈ walk.atoms, atom ∈ data.layers.atomsAt layer)
    (edgeNodup : walk.edges.Nodup) (atomNodup : walk.atoms.Nodup) :
    ∃ target : (data.layerCutRawIncidence h layer linkCount).LineTraversal
        (data.layerCutEdgeNamingExtension layer edgeFallback incoming)
        (data.layerCutAtomNamingExtension layer atomFallback start)
        (data.layerCutEdgeNamingExtension layer edgeFallback top),
      target.edges = walk.edges.map
        (data.layerCutEdgeNamingExtension layer edgeFallback) ∧
      target.atoms = walk.atoms.map
        (data.layerCutAtomNamingExtension layer atomFallback) ∧
      target.edges.Nodup ∧ target.atoms.Nodup := by
  have edgesMeet := data.traversal_edges_meet_layer_of_atoms layer walk atomsInLayer
  let atomMap : data.incidence.Atom → (data.layerCutRawIncidence h layer linkCount).Atom :=
    data.layerCutAtomNamingExtension layer atomFallback
  let edgeMap : data.incidence.Edge → (data.layerCutRawIncidence h layer linkCount).Edge :=
    data.layerCutEdgeNamingExtension layer edgeFallback
  have serialMap : ∀ lower atom upper, (lower, atom, upper) ∈ walk.transitions →
      (data.layerCutRawIncidence h layer linkCount).SerialAt
        (atomMap atom) (edgeMap lower) (edgeMap upper) := by
    intro lower atom upper transition
    have atomMem := walk.atom_mem_atoms_of_mem_transitions transition
    have edgeMems := walk.edges_mem_of_mem_transitions transition
    have hatom := atomsInLayer atom atomMem
    have hlower := edgesMeet lower edgeMems.1
    have hupper := edgesMeet upper edgeMems.2
    dsimp only [atomMap, edgeMap]
    rw [data.layerCutAtomNamingExtension_of_mem layer atomFallback atom hatom,
      data.layerCutEdgeNamingExtension_of_meets layer edgeFallback lower hlower,
      data.layerCutEdgeNamingExtension_of_meets layer edgeFallback upper hupper]
    exact (data.layerCutRawIncidence_serialAt_naming_iff h layer linkCount
      ⟨atom, hatom⟩ ⟨lower, hlower⟩ ⟨upper, hupper⟩).mpr
        (walk.serialAt_of_mem_transitions transition)
  have parentMap : ∀ bond parent child,
      bond ∈ walk.edges → parent ∈ walk.atoms → child ∈ walk.atoms →
      data.incidence.ParentVia bond parent child →
      (data.layerCutRawIncidence h layer linkCount).ParentVia
        (edgeMap bond) (atomMap parent) (atomMap child) := by
    intro bond parent child bondMem parentMem childMem parentVia
    have hbond := edgesMeet bond bondMem
    have hparent := atomsInLayer parent parentMem
    have hchild := atomsInLayer child childMem
    dsimp only [atomMap, edgeMap]
    rw [data.layerCutEdgeNamingExtension_of_meets layer edgeFallback bond hbond,
      data.layerCutAtomNamingExtension_of_mem layer atomFallback parent hparent,
      data.layerCutAtomNamingExtension_of_mem layer atomFallback child hchild]
    exact (data.layerCutRawIncidence_parentVia_naming_iff h layer linkCount
      ⟨bond, hbond⟩ ⟨parent, hparent⟩ ⟨child, hchild⟩).mpr parentVia
  have edgesInjective : Set.InjOn edgeMap {edge | edge ∈ walk.edges} := by
    intro first hfirst second hsecond equal
    exact data.layerCutEdgeNamingExtension_injOn layer edgeFallback
      (edgesMeet first hfirst) (edgesMeet second hsecond) equal
  have atomsInjective : Set.InjOn atomMap {atom | atom ∈ walk.atoms} := by
    intro first hfirst second hsecond equal
    exact data.layerCutAtomNamingExtension_injOn layer atomFallback
      (atomsInLayer first hfirst) (atomsInLayer second hsecond) equal
  exact ⟨walk.mapOfLocalRelations (N := data.layerCutRawIncidence h layer linkCount)
      atomMap edgeMap serialMap parentMap,
    walk.mapOfLocalRelations_edges (N := data.layerCutRawIncidence h layer linkCount)
      atomMap edgeMap serialMap parentMap,
    walk.mapOfLocalRelations_atoms (N := data.layerCutRawIncidence h layer linkCount)
      atomMap edgeMap serialMap parentMap,
    walk.mapOfLocalRelations_edges_nodup (N := data.layerCutRawIncidence h layer linkCount)
      atomMap edgeMap serialMap parentMap
      edgeNodup edgesInjective,
    walk.mapOfLocalRelations_atoms_nodup (N := data.layerCutRawIncidence h layer linkCount)
      atomMap edgeMap serialMap parentMap
      atomNodup atomsInjective⟩

end Boltzmann.Molecule.MoleculeData
