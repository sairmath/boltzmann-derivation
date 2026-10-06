module

public import Boltzmann.Molecule.LayerCutRawIncidence
public import Boltzmann.Molecule.LineTraversalIncidenceCoverage

/-!
# Explicit total extensions of exact temporal carrier naming

A literal retained fallback makes each naming map total on the original
carrier. On the actual retained domain it is EXACTLY the original finite
Equiv, and it is injective there. Outside values are implementation-only:
they are never used to represent a missing retained atom or edge.

Every edge of an actual traversal whose atoms lie in the layer meets
that layer by a real recorded port. This discharges the edge-domain
obligation before the total maps are used for a target traversal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- Extend literal atom naming using a supplied actual retained atom. -/
def layerCutAtomNamingExtension (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (fallback : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (atom : data.incidence.Atom) :
    Identity .atom (Fintype.card
      {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) :=
  if member : atom ∈ data.layers.atomsAt layer then
    data.layerCutAtomEquivIdentity layer ⟨atom, member⟩
  else data.layerCutAtomEquivIdentity layer fallback

/-- The total extension agrees exactly with the atom carrier Equiv on its domain. -/
theorem layerCutAtomNamingExtension_of_mem (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (fallback : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer})
    (atom : data.incidence.Atom) (member : atom ∈ data.layers.atomsAt layer) :
    data.layerCutAtomNamingExtension layer fallback atom =
      data.layerCutAtomEquivIdentity layer ⟨atom, member⟩ := by
  simp [layerCutAtomNamingExtension, member]

/-- Injectivity is required only on the complete retained atom domain. -/
theorem layerCutAtomNamingExtension_injOn (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    (fallback : {atom : data.incidence.Atom // atom ∈ data.layers.atomsAt layer}) :
    Set.InjOn (data.layerCutAtomNamingExtension layer fallback)
      {atom | atom ∈ data.layers.atomsAt layer} := by
  intro first hfirst second hsecond equal
  rw [data.layerCutAtomNamingExtension_of_mem layer fallback first hfirst,
    data.layerCutAtomNamingExtension_of_mem layer fallback second hsecond] at equal
  exact congrArg Subtype.val ((data.layerCutAtomEquivIdentity layer).injective equal)

/-- Extend retained edge naming using a supplied actual retained edge.
The synthetic empty branch is not used as a replacement for a missing edge. -/
def layerCutEdgeNamingExtension (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (fallback : data.LayerIncidentEdge layer)
    (edge : data.incidence.Edge) :
    Identity .edge (Fintype.card (data.LayerCutEdge layer)) := by
  classical
  exact if member : EdgeMeetsAtomSubmolecule data (data.layers.atomsAt layer) edge then
    data.layerCutEdgeEquivIdentity layer (Sum.inl ⟨edge, member⟩)
  else data.layerCutEdgeEquivIdentity layer (Sum.inl fallback)

/-- On every actual retained edge the total map is the exact original-edge encoding. -/
theorem layerCutEdgeNamingExtension_of_meets (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (fallback : data.LayerIncidentEdge layer)
    (edge : data.incidence.Edge)
    (member : EdgeMeetsAtomSubmolecule data (data.layers.atomsAt layer) edge) :
    data.layerCutEdgeNamingExtension layer fallback edge =
      data.layerCutEdgeEquivIdentity layer (Sum.inl ⟨edge, member⟩) := by
  simp [layerCutEdgeNamingExtension, member]

/-- Injectivity is proved on the complete retained original edge domain. -/
theorem layerCutEdgeNamingExtension_injOn (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (fallback : data.LayerIncidentEdge layer) :
    Set.InjOn (data.layerCutEdgeNamingExtension layer fallback)
      {edge | EdgeMeetsAtomSubmolecule data (data.layers.atomsAt layer) edge} := by
  intro first hfirst second hsecond equal
  rw [data.layerCutEdgeNamingExtension_of_meets layer fallback first hfirst,
    data.layerCutEdgeNamingExtension_of_meets layer fallback second hsecond] at equal
  exact congrArg Subtype.val (Sum.inl.inj
    ((data.layerCutEdgeEquivIdentity layer).injective equal))

/-- Every actual recorded edge meets the layer when all recorded atoms do.
This uses a recorded serial port witness, not an aggregate count. -/
theorem traversal_edges_meet_layer_of_atoms (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds)
    {incoming top : data.incidence.Edge} {start : data.incidence.Atom}
    (walk : data.incidence.LineTraversal incoming start top)
    (atomsInLayer : ∀ atom ∈ walk.atoms, atom ∈ data.layers.atomsAt layer) :
    ∀ edge ∈ walk.edges,
      EdgeMeetsAtomSubmolecule data (data.layers.atomsAt layer) edge := by
  intro edge member
  rcases walk.exists_atom_port_of_mem_edges member with
    ⟨atom, atomMem, port, atomEq, edgeEq⟩
  exact ⟨port, edgeEq, atomEq ▸ atomsInLayer atom atomMem⟩

end

end Boltzmann.Molecule.MoleculeData
