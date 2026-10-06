module

public import Boltzmann.Combinatorics.FiniteMultigraphInsertEdge
public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# Literal affected-component carriers for a redundant edge insertion

Insert one edge between vertices already in the SAME component. The
affected component has exactly its old vertices and `Option` of its old
edge identities: `none` is the new edge and `some` retains each old edge.
The actual component subgraph is isomorphic to inserting that edge into
the original component subgraph. Its local rank therefore increases by
one by the existing insertion theorem applied to that component graph.

No aggregate rank identity is used to infer a local identity. Loops and
parallel edge identities are retained. This is a finite-graph carrier
theorem, not a cluster gate, a dynamics assertion, or an identification
of a closed-history oracle with a pre-event graph. The distinct-component
case and any governing-rule size bound are outside this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- Insertion inside one component preserves its literal vertex fiber. -/
theorem componentOf_insertEdge_eq_first_iff_of_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second) (vertex : Vertex) :
    (graph.insertEdge first second).componentOf vertex =
        (graph.insertEdge first second).componentOf first ↔
      graph.componentOf vertex = graph.componentOf first := by
  rw [(graph.insertEdge first second).componentOf_eq_iff,
    graph.sameComponent_insertEdge_iff_of_sameComponent same,
    graph.componentOf_eq_iff]

/-- Old edges belong to the affected component exactly when they did before. -/
theorem edgeInComponent_insertEdge_some_iff_of_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second) (edge : Edge) :
    (graph.insertEdge first second).EdgeInComponent
        ((graph.insertEdge first second).componentOf first) (some edge) ↔
      graph.EdgeInComponent (graph.componentOf first) edge := by
  constructor
  · intro belongs vertex member
    exact (graph.componentOf_insertEdge_eq_first_iff_of_sameComponent same vertex).mp
      (belongs vertex member)
  · intro belongs vertex member
    exact (graph.componentOf_insertEdge_eq_first_iff_of_sameComponent same vertex).mpr
      (belongs vertex member)

/-- The new edge belongs to its actual endpoint component, also for loops. -/
theorem edgeInComponent_insertEdge_none
    (graph : FiniteUndirectedMultigraph Vertex Edge) (first second : Vertex) :
    (graph.insertEdge first second).EdgeInComponent
      ((graph.insertEdge first second).componentOf first) none := by
  intro vertex member
  exact (graph.insertEdge first second).componentOf_eq_of_mem_endpoints
    member (Sym2.mem_mk_left first second)

/-- Both maps preserve the literal original vertex, changing only its proof. -/
def componentVertexEquivInsertEdgeOfSameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second) :
    (graph.insertEdge first second).ComponentVertex
        ((graph.insertEdge first second).componentOf first) ≃
      graph.ComponentVertex (graph.componentOf first) where
  toFun vertex := ⟨vertex.1,
    (graph.componentOf_insertEdge_eq_first_iff_of_sameComponent same vertex.1).mp vertex.2⟩
  invFun vertex := ⟨vertex.1,
    (graph.componentOf_insertEdge_eq_first_iff_of_sameComponent same vertex.1).mpr vertex.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem componentVertexEquivInsertEdgeOfSameComponent_apply_val
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second)
    (vertex : (graph.insertEdge first second).ComponentVertex
      ((graph.insertEdge first second).componentOf first)) :
    (graph.componentVertexEquivInsertEdgeOfSameComponent same vertex).1 = vertex.1 := rfl

theorem componentVertexEquivInsertEdgeOfSameComponent_symm_apply_val
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second)
    (vertex : graph.ComponentVertex (graph.componentOf first)) :
    ((graph.componentVertexEquivInsertEdgeOfSameComponent same).symm vertex).1 = vertex.1 := rfl

/-- The affected edge carrier keeps old identities under `some`; `none`
is exactly the newly inserted edge, not an equal-cardinality replacement. -/
def componentEdgeEquivInsertEdgeOfSameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second) :
    (graph.insertEdge first second).ComponentEdge
        ((graph.insertEdge first second).componentOf first) ≃
      Option (graph.ComponentEdge (graph.componentOf first)) where
  toFun
    | ⟨none, _⟩ => none
    | ⟨some edge, belongs⟩ => some ⟨edge,
        (graph.edgeInComponent_insertEdge_some_iff_of_sameComponent same edge).mp belongs⟩
  invFun
    | none => ⟨none, graph.edgeInComponent_insertEdge_none first second⟩
    | some edge => ⟨some edge.1,
        (graph.edgeInComponent_insertEdge_some_iff_of_sameComponent same edge.1).mpr edge.2⟩
  left_inv edge := by
    rcases edge with ⟨edge, belongs⟩
    cases edge <;> rfl
  right_inv edge := by
    cases edge <;> rfl

theorem componentEdgeEquivInsertEdgeOfSameComponent_apply_none
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second) :
    graph.componentEdgeEquivInsertEdgeOfSameComponent same
      ⟨none, graph.edgeInComponent_insertEdge_none first second⟩ = none := rfl

theorem componentEdgeEquivInsertEdgeOfSameComponent_apply_some
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second)
    (edge : graph.ComponentEdge (graph.componentOf first)) :
    graph.componentEdgeEquivInsertEdgeOfSameComponent same
      ⟨some edge.1,
        (graph.edgeInComponent_insertEdge_some_iff_of_sameComponent same edge.1).mpr edge.2⟩ =
      some edge := rfl

theorem componentEdgeEquivInsertEdgeOfSameComponent_apply_val
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second)
    (edge : (graph.insertEdge first second).ComponentEdge
      ((graph.insertEdge first second).componentOf first)) :
    Option.map Subtype.val (graph.componentEdgeEquivInsertEdgeOfSameComponent same edge) =
      edge.1 := by
  rcases edge with ⟨edge, belongs⟩
  cases edge <;> rfl

theorem componentEdgeEquivInsertEdgeOfSameComponent_symm_apply_val
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second)
    (edge : Option (graph.ComponentEdge (graph.componentOf first))) :
    ((graph.componentEdgeEquivInsertEdgeOfSameComponent same).symm edge).1 =
      Option.map Subtype.val edge := by
  cases edge <;> rfl

private theorem componentSubgraph_endpoints_val
    (graph : FiniteUndirectedMultigraph Vertex Edge) (component : graph.Component)
    (edge : graph.ComponentEdge component) :
    Sym2.map (fun vertex : graph.ComponentVertex component => vertex.1)
      ((graph.componentSubgraph component).endpoints edge) = graph.endpoints edge.1 := by
  change Sym2.map (fun vertex : graph.ComponentVertex component => vertex.1)
    (Sym2.map (graph.toComponentVertex component) (graph.endpoints edge.1)) = _
  rw [Sym2.map_map]
  calc
    Sym2.map (fun vertex => (graph.toComponentVertex component vertex).1)
        (graph.endpoints edge.1) = Sym2.map id (graph.endpoints edge.1) := by
      apply Sym2.map_congr
      intro vertex member
      exact congrArg Subtype.val (graph.toComponentVertex_of_mem (edge.2 vertex member))
    _ = graph.endpoints edge.1 := congrFun Sym2.map_id _

/-- The ACTUAL affected subgraph is the original component subgraph with
the displayed subtype endpoints inserted. Endpoint commutation is proved
through the literal vertex projections, including for the new edge. -/
def componentSubgraphInsertEdgeIsoOfSameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second) :
    FiniteUndirectedMultigraphIso
      ((graph.insertEdge first second).componentSubgraph
        ((graph.insertEdge first second).componentOf first))
      ((graph.componentSubgraph (graph.componentOf first)).insertEdge
        ⟨first, rfl⟩ ⟨second, ((graph.componentOf_eq_iff first second).mpr same).symm⟩) where
  vertexEquiv := graph.componentVertexEquivInsertEdgeOfSameComponent same
  edgeEquiv := graph.componentEdgeEquivInsertEdgeOfSameComponent same
  endpoints_map edge := by
    apply Sym2.map.injective
      (f := fun vertex : graph.ComponentVertex (graph.componentOf first) => vertex.1)
      Subtype.val_injective
    rw [Sym2.map_map]
    change Sym2.map (fun vertex : graph.ComponentVertex (graph.componentOf first) => vertex.1)
      (((graph.componentSubgraph (graph.componentOf first)).insertEdge
        ⟨first, rfl⟩ ⟨second, ((graph.componentOf_eq_iff first second).mpr same).symm⟩).endpoints
          (graph.componentEdgeEquivInsertEdgeOfSameComponent same edge)) =
      Sym2.map (fun vertex : (graph.insertEdge first second).ComponentVertex
        ((graph.insertEdge first second).componentOf first) => vertex.1)
          (((graph.insertEdge first second).componentSubgraph
            ((graph.insertEdge first second).componentOf first)).endpoints edge)
    rw [componentSubgraph_endpoints_val]
    rcases edge with ⟨edge, belongs⟩
    cases edge with
    | none => rfl
    | some edge =>
        exact componentSubgraph_endpoints_val graph (graph.componentOf first)
          ⟨edge, (graph.edgeInComponent_insertEdge_some_iff_of_sameComponent same edge).mp belongs⟩

/-- The affected component has exactly its old vertex cardinality. -/
theorem card_componentVertex_insertEdge_of_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second) :
    Fintype.card ((graph.insertEdge first second).ComponentVertex
        ((graph.insertEdge first second).componentOf first)) =
      Fintype.card (graph.ComponentVertex (graph.componentOf first)) :=
  Fintype.card_congr (graph.componentVertexEquivInsertEdgeOfSameComponent same)

/-- The affected component gains exactly ONE literal edge identity. -/
theorem card_componentEdge_insertEdge_of_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second) :
    Fintype.card ((graph.insertEdge first second).ComponentEdge
        ((graph.insertEdge first second).componentOf first)) =
      Fintype.card (graph.ComponentEdge (graph.componentOf first)) + 1 := by
  exact (Fintype.card_congr (graph.componentEdgeEquivInsertEdgeOfSameComponent same)).trans
    Fintype.card_option

/-- Apply the existing global insertion theorem to the ORIGINAL component
graph, then transport through the proved actual local graph isomorphism. -/
theorem circuitRank_componentSubgraph_insertEdge_of_sameComponent
    (graph : FiniteUndirectedMultigraph Vertex Edge) {first second : Vertex}
    (same : graph.SameComponent first second) :
    ((graph.insertEdge first second).componentSubgraph
        ((graph.insertEdge first second).componentOf first)).circuitRank =
      (graph.componentSubgraph (graph.componentOf first)).circuitRank + 1 := by
  rw [(graph.componentSubgraphInsertEdgeIsoOfSameComponent same).circuitRank_eq]
  exact (graph.componentSubgraph (graph.componentOf first)).circuitRank_insertEdge_eq_add_one_of_sameComponent
      (graph.sameComponent_componentSubgraph (graph.componentOf first) _ _)

end

end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
