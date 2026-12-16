module

public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# One component's circuit rank never exceeds the whole graph's

Circuit rank is additive over connected components and nonnegative on every
finite multigraph, so a single component subgraph carries at most the circuit
rank of the ambient graph.

This is the direction complementary to
`FiniteUndirectedMultigraph.sum_circuitRank_componentSubgraph`: that lemma
turns per-component bounds into a bound on the whole graph, and this one turns
a bound on the whole graph into a uniform per-component bound.  A global
recollision bound therefore constrains each component separately, which is the
shape Definition 3.13's per-cluster caps are consumed in.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics

namespace FiniteUndirectedMultigraph

universe u v

variable {Vertex : Type u} {Edge : Type v} [Fintype Vertex] [Fintype Edge]

/-- **A component subgraph has at most the ambient circuit rank.** -/
theorem circuitRank_componentSubgraph_le
    (G : FiniteUndirectedMultigraph Vertex Edge) (component : G.Component) :
    (G.componentSubgraph component).circuitRank ≤ G.circuitRank := by
  classical
  rw [← G.sum_circuitRank_componentSubgraph]
  exact Finset.single_le_sum
    (f := fun c : G.Component => (G.componentSubgraph c).circuitRank)
    (fun c _ => (G.componentSubgraph c).circuitRank_nonneg)
    (Finset.mem_univ component)

/-- A uniform bound on the ambient circuit rank bounds every component
subgraph. -/
theorem circuitRank_componentSubgraph_le_of_le
    (G : FiniteUndirectedMultigraph Vertex Edge) {bound : ℤ}
    (hbound : G.circuitRank ≤ bound) (component : G.Component) :
    (G.componentSubgraph component).circuitRank ≤ bound :=
  (G.circuitRank_componentSubgraph_le component).trans hbound

end FiniteUndirectedMultigraph

end Boltzmann.Combinatorics
