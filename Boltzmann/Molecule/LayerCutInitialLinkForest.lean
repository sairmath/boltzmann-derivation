module

public import Boltzmann.Molecule.LayerCutInitialLinkGraph

/-!
# Exact initial-link forest status at every temporal cut

Each actual retained link witnesses both selected physical layer one and
original lowest layer one. Thus links outside the original bottom cut are
impossible, while at the original bottom the complete literal multigraph
isomorphism transfers the forest predicate in both directions.

The empty-edge branches are proved by an actual ranked forest certificate
with all vertices retained. Isolated vertices are not discarded and no
claim follows from adjacency alone. No target forest certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.Combinatorics

private theorem forest_of_noEdges {Vertex Edge : Type*}
    [Fintype Vertex] [Fintype Edge] (graph : FiniteUndirectedMultigraph Vertex Edge)
    (noEdge : Edge → False) : graph.IsForest := by
  apply graph.isForest_of_rankedCertificate
  exact {
    rank := fun _ => 0
    edgeParent := fun edge => (noEdge edge).elim
    edgeChild := fun edge => (noEdge edge).elim
    connects := fun edge => (noEdge edge).elim
    rank_decreases := fun edge => (noEdge edge).elim
    edgeChild_injective := fun first _ _ => (noEdge first).elim }

/-- Every actual cut link forces the selected layer to be the original
bottom layer, through its two genuine physical-layer-one witnesses. -/
theorem layerCutInitialLink_layer_eq_bottom (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (link : (data.layerCutMoleculeData h layer).incidence.Link) :
    layer = data.layers.bounds.bottom := by
  let retained := (data.layerCutInitialLinkEquivIdentity layer).symm link
  apply Subtype.ext
  exact retained.2.trans (h.initialLinkWellFormed.ellLo_eq_one retained.1).symm

/-- Off physical layer one, the entire literal graph edge carrier is
empty and its actual graph is a forest, with every isolated vertex retained. -/
theorem layerCutBottomInitialLinkGraphIsForest_of_ne_one (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) (notOne : layer.1 ≠ 1) :
    (data.layerCutMoleculeData h layer).BottomInitialLinkGraphIsForest
      (data.layerCutMoleculeData_wellFormed h layer) := by
  apply forest_of_noEdges
  intro edge
  exact notOne ((data.layerCutInitialLinkEquivIdentity layer).symm edge.1).2

/-- Outside the original bottom layer, no actual cut graph edge exists;
the complete graph is a forest independently of original forest status. -/
theorem layerCutBottomInitialLinkGraphIsForest_of_ne_bottom (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (notBottom : layer ≠ data.layers.bounds.bottom) :
    (data.layerCutMoleculeData h layer).BottomInitialLinkGraphIsForest
      (data.layerCutMoleculeData_wellFormed h layer) := by
  apply forest_of_noEdges
  intro edge
  exact notBottom (data.layerCutInitialLink_layer_eq_bottom h layer edge.1)

/-- Exact forest status: only the original bottom cut can retain initial
links, and there its complete graph is isomorphic to the original graph. -/
theorem layerCutBottomInitialLinkGraphIsForest_atLayer_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    (data.layerCutMoleculeData h layer).BottomInitialLinkGraphIsForest
        (data.layerCutMoleculeData_wellFormed h layer) ↔
      layer ≠ data.layers.bounds.bottom ∨ data.BottomInitialLinkGraphIsForest h := by
  by_cases bottom : layer = data.layers.bounds.bottom
  · subst layer
    simpa only [ne_eq, not_true_eq_false, false_or] using
      (data.layerCutBottomInitialLinkGraphIsForest_iff h).symm
  · exact iff_of_true
      (data.layerCutBottomInitialLinkGraphIsForest_of_ne_bottom h layer bottom)
      (Or.inl bottom)

/-- A proved original bottom forest supplies the actual initial-link
forest of EVERY temporal cut; no lowest-layer or target-forest premise is added. -/
theorem layerCutBottomInitialLinkGraphIsForest_allLayers (data : MoleculeData)
    (h : data.WellFormed) (forest : data.BottomInitialLinkGraphIsForest h) :
    ∀ layer : AtomLayer data.layers.bounds,
      (data.layerCutMoleculeData h layer).BottomInitialLinkGraphIsForest
        (data.layerCutMoleculeData_wellFormed h layer) := by
  intro layer
  exact (data.layerCutBottomInitialLinkGraphIsForest_atLayer_iff h layer).mpr
    (Or.inr forest)

end Boltzmann.Molecule.MoleculeData
