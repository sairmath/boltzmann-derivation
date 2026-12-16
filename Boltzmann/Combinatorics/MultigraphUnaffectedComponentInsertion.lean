module

public import Boltzmann.Combinatorics.FiniteMultigraphInsertEdge
public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# Literal component invariance away from an inserted edge

If an original component contains neither endpoint of a new edge, its
actual vertex and edge carriers remain unchanged. Vertices retain their
literal values; old edges retain their identities under Some, while None
cannot belong to this component. These maps give an endpoint-preserving
isomorphism of the actual component subgraphs.

Local cardinality and circuit-rank equalities follow from these exact
carriers and this local graph isomorphism, never by subtracting aggregate
identities. Both loop insertions and insertions between different old
components are covered, and all old loops and parallel IDs are retained.
This is graph bookkeeping for componentwise Definition 3.13/4.3 arguments,
not a trajectory, oracle, governing-rule bound, or measurability claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- The unaffected component has precisely its original vertex fiber. -/
theorem componentOf_insertEdge_eq_iff_of_unaffected
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second) (other : Vertex) :
    (G.insertEdge first second).componentOf other =
        (G.insertEdge first second).componentOf vertex ↔
      G.componentOf other = G.componentOf vertex := by
  change G.componentMapInsertEdge first second (G.componentOf other) =
    G.componentMapInsertEdge first second (G.componentOf vertex) ↔ _
  rw [G.componentMapInsertEdge_eq_iff]
  constructor
  · rintro (old | direct | reversed)
    · exact old
    · exact False.elim (awaySecond direct.2)
    · exact False.elim (awayFirst reversed.2)
  · exact Or.inl

/-- Each old edge belongs to the unaffected component iff it did originally. -/
theorem edgeInComponent_insertEdge_some_iff_of_unaffected
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second) (edge : Edge) :
    (G.insertEdge first second).EdgeInComponent
        ((G.insertEdge first second).componentOf vertex) (some edge) ↔
      G.EdgeInComponent (G.componentOf vertex) edge := by
  constructor
  · intro belongs other member
    exact (G.componentOf_insertEdge_eq_iff_of_unaffected awayFirst awaySecond other).mp
      (belongs other member)
  · intro belongs other member
    exact (G.componentOf_insertEdge_eq_iff_of_unaffected awayFirst awaySecond other).mpr
      (belongs other member)

/-- The new literal edge cannot occur in an unaffected component. -/
theorem not_edgeInComponent_insertEdge_none_of_unaffected
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second) :
    ¬ (G.insertEdge first second).EdgeInComponent
      ((G.insertEdge first second).componentOf vertex) none := by
  intro belongs
  exact awayFirst
    ((G.componentOf_insertEdge_eq_iff_of_unaffected awayFirst awaySecond first).mp
      (belongs first (Sym2.mem_mk_left first second))).symm

/-- The vertex equivalence is literally the identity on original vertices. -/
def componentVertexEquivInsertEdgeOfUnaffected
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second) :
    (G.insertEdge first second).ComponentVertex
        ((G.insertEdge first second).componentOf vertex) ≃
      G.ComponentVertex (G.componentOf vertex) where
  toFun other := ⟨other.1,
    (G.componentOf_insertEdge_eq_iff_of_unaffected awayFirst awaySecond other.1).mp other.2⟩
  invFun other := ⟨other.1,
    (G.componentOf_insertEdge_eq_iff_of_unaffected awayFirst awaySecond other.1).mpr other.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem componentVertexEquivInsertEdgeOfUnaffected_apply_val
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second)
    (other : (G.insertEdge first second).ComponentVertex
      ((G.insertEdge first second).componentOf vertex)) :
    (G.componentVertexEquivInsertEdgeOfUnaffected awayFirst awaySecond other).1 = other.1 := rfl

theorem componentVertexEquivInsertEdgeOfUnaffected_symm_apply_val
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second)
    (other : G.ComponentVertex (G.componentOf vertex)) :
    ((G.componentVertexEquivInsertEdgeOfUnaffected awayFirst awaySecond).symm other).1 =
      other.1 := rfl

/-- Forget only the Some tag of each original edge; the impossible None
case is eliminated by the proved unaffected-component exclusion. -/
def componentEdgeEquivInsertEdgeOfUnaffected
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second) :
    (G.insertEdge first second).ComponentEdge
        ((G.insertEdge first second).componentOf vertex) ≃
      G.ComponentEdge (G.componentOf vertex) where
  toFun
    | ⟨none, belongs⟩ =>
        False.elim (G.not_edgeInComponent_insertEdge_none_of_unaffected awayFirst awaySecond belongs)
    | ⟨some edge, belongs⟩ => ⟨edge,
        (G.edgeInComponent_insertEdge_some_iff_of_unaffected awayFirst awaySecond edge).mp belongs⟩
  invFun edge := ⟨some edge.1,
    (G.edgeInComponent_insertEdge_some_iff_of_unaffected awayFirst awaySecond edge.1).mpr edge.2⟩
  left_inv edge := by
    rcases edge with ⟨edge, belongs⟩
    cases edge with
    | none =>
        exact False.elim
          (G.not_edgeInComponent_insertEdge_none_of_unaffected awayFirst awaySecond belongs)
    | some edge => rfl
  right_inv _ := rfl

theorem componentEdgeEquivInsertEdgeOfUnaffected_apply_val
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second)
    (edge : (G.insertEdge first second).ComponentEdge
      ((G.insertEdge first second).componentOf vertex)) :
    some (G.componentEdgeEquivInsertEdgeOfUnaffected awayFirst awaySecond edge).1 = edge.1 := by
  rcases edge with ⟨edge, belongs⟩
  cases edge with
  | none =>
      exact False.elim
        (G.not_edgeInComponent_insertEdge_none_of_unaffected awayFirst awaySecond belongs)
  | some edge => rfl

theorem componentEdgeEquivInsertEdgeOfUnaffected_symm_apply_val
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second)
    (edge : G.ComponentEdge (G.componentOf vertex)) :
    ((G.componentEdgeEquivInsertEdgeOfUnaffected awayFirst awaySecond).symm edge).1 =
      some edge.1 := rfl

private theorem componentSubgraph_endpoints_val
    (G : FiniteUndirectedMultigraph Vertex Edge) (component : G.Component)
    (edge : G.ComponentEdge component) :
    Sym2.map Subtype.val ((G.componentSubgraph component).endpoints edge) = G.endpoints edge.1 := by
  change Sym2.map Subtype.val
    (Sym2.map (G.toComponentVertex component) (G.endpoints edge.1)) = _
  rw [Sym2.map_map]
  calc
    Sym2.map (fun vertex => (G.toComponentVertex component vertex).1)
        (G.endpoints edge.1) = Sym2.map id (G.endpoints edge.1) := by
      apply Sym2.map_congr
      intro vertex member
      exact congrArg Subtype.val (G.toComponentVertex_of_mem (edge.2 vertex member))
    _ = G.endpoints edge.1 := congrFun Sym2.map_id _

/-- Both actual component subgraphs are isomorphic with the SAME original
vertices and edge identities. Endpoint commutation is derived, not assumed. -/
def componentSubgraphInsertEdgeIsoOfUnaffected
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second) :
    FiniteUndirectedMultigraphIso
      ((G.insertEdge first second).componentSubgraph
        ((G.insertEdge first second).componentOf vertex))
      (G.componentSubgraph (G.componentOf vertex)) where
  vertexEquiv := G.componentVertexEquivInsertEdgeOfUnaffected awayFirst awaySecond
  edgeEquiv := G.componentEdgeEquivInsertEdgeOfUnaffected awayFirst awaySecond
  endpoints_map edge := by
    apply Sym2.map.injective
      (f := fun other : G.ComponentVertex (G.componentOf vertex) => other.1)
      Subtype.val_injective
    rw [Sym2.map_map]
    change Sym2.map Subtype.val
      ((G.componentSubgraph (G.componentOf vertex)).endpoints
        (G.componentEdgeEquivInsertEdgeOfUnaffected awayFirst awaySecond edge)) =
      Sym2.map Subtype.val (((G.insertEdge first second).componentSubgraph
        ((G.insertEdge first second).componentOf vertex)).endpoints edge)
    rw [componentSubgraph_endpoints_val, componentSubgraph_endpoints_val]
    exact congrArg (G.insertEdge first second).endpoints
      (G.componentEdgeEquivInsertEdgeOfUnaffected_apply_val awayFirst awaySecond edge)

/-- The actual unaffected local vertex count is unchanged. -/
theorem card_componentVertex_insertEdge_of_unaffected
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second) :
    Fintype.card ((G.insertEdge first second).ComponentVertex
        ((G.insertEdge first second).componentOf vertex)) =
      Fintype.card (G.ComponentVertex (G.componentOf vertex)) :=
  Fintype.card_congr (G.componentVertexEquivInsertEdgeOfUnaffected awayFirst awaySecond)

/-- The actual unaffected local edge count is unchanged, including multiplicities. -/
theorem card_componentEdge_insertEdge_of_unaffected
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second) :
    Fintype.card ((G.insertEdge first second).ComponentEdge
        ((G.insertEdge first second).componentOf vertex)) =
      Fintype.card (G.ComponentEdge (G.componentOf vertex)) :=
  Fintype.card_congr (G.componentEdgeEquivInsertEdgeOfUnaffected awayFirst awaySecond)

/-- The exact local isomorphism gives local rank invariance directly. -/
theorem circuitRank_componentSubgraph_insertEdge_of_unaffected
    (G : FiniteUndirectedMultigraph Vertex Edge) {first second vertex : Vertex}
    (awayFirst : G.componentOf vertex ≠ G.componentOf first)
    (awaySecond : G.componentOf vertex ≠ G.componentOf second) :
    ((G.insertEdge first second).componentSubgraph
        ((G.insertEdge first second).componentOf vertex)).circuitRank =
      (G.componentSubgraph (G.componentOf vertex)).circuitRank :=
  (G.componentSubgraphInsertEdgeIsoOfUnaffected awayFirst awaySecond).circuitRank_eq

end

end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
