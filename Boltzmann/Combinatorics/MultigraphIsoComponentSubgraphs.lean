module

public import Boltzmann.Combinatorics.MultigraphIsoComponentEdges

/-!
# Literal component-subgraph isomorphisms

A genuine multigraph isomorphism restricts to corresponding component
subgraphs with the SAME original vertex and edge identities. The endpoint
square is proved on actual endpoint membership, so arbitrary off-component
values of the total endpoint retractions play no role.

This supplies a componentwise circuit-rank comparison through an actual
isomorphism. It is not obtained by splitting an aggregate rank equality and
does not identify molecule components or Definition-3.13 recollision numbers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraphIso

noncomputable section

variable {Vertex Edge Vertex' Edge' : Type*}
  [Fintype Vertex] [Fintype Edge] [Fintype Vertex'] [Fintype Edge']
  {source : FiniteUndirectedMultigraph Vertex Edge}
  {target : FiniteUndirectedMultigraph Vertex' Edge'}

/-- Restrict the original vertex equivalence to the existing equality-based
component vertex carriers used by componentSubgraph. -/
def componentSubgraphVertexEquiv
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component) :
    source.ComponentVertex component ≃
      target.ComponentVertex (iso.componentEquiv component) :=
  Equiv.subtypeEquiv iso.vertexEquiv (fun vertex => by
    rw [← iso.componentEquiv_componentOf]
    exact iso.componentEquiv.injective.eq_iff.symm)

/-- The restricted vertex is the SAME original mapped vertex. -/
theorem componentSubgraphVertexEquiv_apply_val
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component) (vertex : source.ComponentVertex component) :
    (iso.componentSubgraphVertexEquiv component vertex).1 =
      iso.vertexEquiv vertex.1 := rfl

/-- The inverse restricted vertex is the SAME original inverse vertex. -/
theorem componentSubgraphVertexEquiv_symm_apply_val
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component)
    (vertex : target.ComponentVertex (iso.componentEquiv component)) :
    ((iso.componentSubgraphVertexEquiv component).symm vertex).1 =
      iso.vertexEquiv.symm vertex.1 := rfl

/-- Restrict the actual graph isomorphism to one actual component.
The endpoint identity is checked only on the edge's genuine endpoints. -/
def componentSubgraphIso
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component) :
    FiniteUndirectedMultigraphIso
      (source.componentSubgraph component)
      (target.componentSubgraph (iso.componentEquiv component)) where
  vertexEquiv := iso.componentSubgraphVertexEquiv component
  edgeEquiv := iso.componentEdgeEquiv component
  endpoints_map edge := by
    change Sym2.map (target.toComponentVertex (iso.componentEquiv component))
        (target.endpoints (iso.edgeEquiv edge.1)) =
      Sym2.map (iso.componentSubgraphVertexEquiv component)
        (Sym2.map (source.toComponentVertex component) (source.endpoints edge.1))
    rw [iso.endpoints_map, Sym2.map_map, Sym2.map_map]
    apply Sym2.map_congr
    intro vertex member
    have belongs : source.componentOf vertex = component := edge.2 vertex member
    have mapped : target.componentOf (iso.vertexEquiv vertex) =
        iso.componentEquiv component :=
      (iso.componentEquiv_componentOf vertex).symm.trans
        (congrArg iso.componentEquiv belongs)
    dsimp only [Function.comp_apply]
    rw [target.toComponentVertex_of_mem mapped,
      source.toComponentVertex_of_mem belongs]
    apply Subtype.ext
    rfl

/-- The component graph retains the actual restricted vertex equivalence. -/
theorem componentSubgraphIso_vertexEquiv
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component) :
    (iso.componentSubgraphIso component).vertexEquiv =
      iso.componentSubgraphVertexEquiv component := rfl

/-- The component graph retains the actual restricted edge equivalence. -/
theorem componentSubgraphIso_edgeEquiv
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component) :
    (iso.componentSubgraphIso component).edgeEquiv =
      iso.componentEdgeEquiv component := rfl

/-- Componentwise rank equality follows from the actual restricted graph
isomorphism, including isolated one-vertex/zero-edge components. -/
theorem componentSubgraph_circuitRank_eq
    (iso : FiniteUndirectedMultigraphIso source target)
    (component : source.Component) :
    (source.componentSubgraph component).circuitRank =
      (target.componentSubgraph (iso.componentEquiv component)).circuitRank :=
  (iso.componentSubgraphIso component).circuitRank_eq

end

end Boltzmann.Combinatorics.FiniteUndirectedMultigraphIso
