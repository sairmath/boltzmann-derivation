module

public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# A literal spanning forest and exactly circuit-rank many remaining edges

Source application: Proposition 7.2, proof part 2, printed p.63. The
existing distance-decreasing map selects actual edge identities. Its image
is a forest on ALL original vertices. The complement has exactly the
original integral circuit rank, after its proved nonnegativity. Loops and
parallel edges are retained in this complement, rather than collapsed.
This supplies the actual forest/extra-edge split, not its plane encoding.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

open Classical
universe u v
variable {Vertex : Type u} {Edge : Type v} [Fintype Vertex] [Fintype Edge]
noncomputable section

/-- The literal edges chosen by the existing distance-decreasing map. -/
def spanningForestEdges (G : FiniteUndirectedMultigraph Vertex Edge) : Finset Edge := by
  classical
  exact Finset.univ.filter (fun edge => ∃ vertex, G.rootedForestMap vertex = Sum.inl edge)

@[simp] theorem mem_spanningForestEdges (G : FiniteUndirectedMultigraph Vertex Edge)
    (edge : Edge) :
    edge ∈ G.spanningForestEdges ↔ ∃ vertex, G.rootedForestMap vertex = Sum.inl edge := by
  classical
  simp [spanningForestEdges]

private theorem rootedForestMap_covers_components
    (G : FiniteUndirectedMultigraph Vertex Edge) (component : G.Component) :
    ∃ vertex, G.rootedForestMap vertex = Sum.inr component := by
  have belongs : G.componentOf (G.componentRepresentative component) = component :=
    Quotient.out_eq component
  refine ⟨G.componentRepresentative component, ?_⟩
  rw [G.rootedForestMap_of_representative _ (by
    unfold vertexComponentRepresentative
    rw [belongs]), belongs]

/-- Every original vertex accounts for one selected edge or one original
component. This exact equality retains isolated vertices and empty graphs. -/
theorem spanningForestEdges_card_add_components
    (G : FiniteUndirectedMultigraph Vertex Edge) :
    G.spanningForestEdges.card + Fintype.card G.Component = Fintype.card Vertex := by
  classical
  have image : Finset.univ.image G.rootedForestMap =
      G.spanningForestEdges.disjSum Finset.univ := by
    ext item
    cases item with
    | inl edge => simp [spanningForestEdges]
    | inr component => simp [G.rootedForestMap_covers_components component]
  have cards := congrArg Finset.card image
  rw [Finset.card_image_of_injective _ G.rootedForestMap_injective] at cards
  simpa only [Finset.card_univ, Finset.card_disjSum] using cards.symm

private def spanningEdgeChild (G : FiniteUndirectedMultigraph Vertex Edge)
    (edge : {edge : Edge // edge ∈ G.spanningForestEdges}) : Vertex :=
  Classical.choose ((G.mem_spanningForestEdges edge.1).mp edge.2)

private theorem spanningEdgeChild_spec (G : FiniteUndirectedMultigraph Vertex Edge)
    (edge : {edge : Edge // edge ∈ G.spanningForestEdges}) :
    G.rootedForestMap (G.spanningEdgeChild edge) = Sum.inl edge.1 :=
  Classical.choose_spec ((G.mem_spanningForestEdges edge.1).mp edge.2)

private theorem spanningEdgeChild_nonroot (G : FiniteUndirectedMultigraph Vertex Edge)
    (edge : {edge : Edge // edge ∈ G.spanningForestEdges}) :
    G.spanningEdgeChild edge ≠ G.vertexComponentRepresentative (G.spanningEdgeChild edge) := by
  intro root
  have selected := G.spanningEdgeChild_spec edge
  rw [G.rootedForestMap_of_representative _ root] at selected
  cases selected

private def spanningEdgeDescent (G : FiniteUndirectedMultigraph Vertex Edge)
    (edge : {edge : Edge // edge ∈ G.spanningForestEdges}) :
    G.EdgeDescent (G.spanningEdgeChild edge) :=
  G.edgeDescent _ (G.spanningEdgeChild_nonroot edge)

private theorem spanningEdgeDescent_edge (G : FiniteUndirectedMultigraph Vertex Edge)
    (edge : {edge : Edge // edge ∈ G.spanningForestEdges}) :
    (G.spanningEdgeDescent edge).edge = edge.1 := by
  have selected := G.spanningEdgeChild_spec edge
  rw [G.rootedForestMap_of_nonrepresentative _ (G.spanningEdgeChild_nonroot edge)] at selected
  exact Sum.inl.inj selected

/-- The selected literal edges form a forest on the complete original
vertex carrier, by an actual distance-decreasing injective orientation. -/
theorem spanningForestEdges_isForest
    (G : FiniteUndirectedMultigraph Vertex Edge) :
    (G.edgeSubgraph G.spanningForestEdges).IsForest := by
  classical
  apply isForest_of_rankedCertificate
  refine ⟨(fun vertex => G.simpleGraph.dist vertex (G.vertexComponentRepresentative vertex)),
    (fun edge => (G.spanningEdgeDescent edge).neighbor), G.spanningEdgeChild, ?_, ?_, ?_⟩
  · intro edge
    change G.Connects edge.1 (G.spanningEdgeDescent edge).neighbor (G.spanningEdgeChild edge)
    rw [← G.spanningEdgeDescent_edge edge]
    exact G.connects_symm (G.spanningEdgeDescent edge).connects
  · intro edge
    have same : G.SameComponent (G.spanningEdgeDescent edge).neighbor
        (G.spanningEdgeChild edge) :=
      ((G.simpleGraph_reachable_iff _ _).mp (G.spanningEdgeDescent edge).adjacent.reachable).symm
    rw [G.vertexComponentRepresentative_eq_of_same same]
    exact (G.spanningEdgeDescent edge).closer
  · intro first second same
    apply Subtype.ext
    have mapping := congrArg G.rootedForestMap same
    rw [G.spanningEdgeChild_spec, G.spanningEdgeChild_spec] at mapping
    exact Sum.inl.inj mapping

/-- Exactly the original circuit rank many literal edges remain after
the selected forest is removed. Parallel edges and loops are still counted. -/
theorem spanningForestEdges_complement_card
    [DecidableEq Edge]
    (G : FiniteUndirectedMultigraph Vertex Edge) :
    (Finset.univ \ G.spanningForestEdges).card = G.circuitRank.toNat := by
  classical
  have selected := G.spanningForestEdges_card_add_components
  have allEdges := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G.spanningForestEdges)
  rw [Finset.card_univ] at allEdges
  unfold circuitRank
  omega

/-- Enumerate every remaining original edge, with length exactly the
original circuit rank. The inverse retains its identity without collapsing
equal unordered endpoint pairs. -/
def spanningForestExtraEdgeEquiv [DecidableEq Edge]
    (G : FiniteUndirectedMultigraph Vertex Edge) :
    Fin G.circuitRank.toNat ≃
      {edge : Edge // edge ∈ Finset.univ \ G.spanningForestEdges} := by
  classical
  exact (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, G.spanningForestEdges_complement_card])).symm

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
