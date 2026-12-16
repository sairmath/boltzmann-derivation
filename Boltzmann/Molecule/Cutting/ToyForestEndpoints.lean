module

public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding

/-!
# Literal endpoint uniqueness in a finite multigraph forest

The existing ranked forest certificate orients every original edge toward
its unique child. Equal unordered endpoint pairs have the same child: the
swapped alternative contradicts the strict rank inequalities. Thus actual
edge identities are unique, without replacing the multigraph by a simple
graph or identifying its edge carrier through a cardinality equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

/-- A forest has at most one original edge with any unordered endpoint pair. -/
theorem toy_endpoints_injective_of_isForest
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) : Function.Injective graph.endpoints := by
  let certificate := graph.rankedForestCertificateOfForest hforest
  intro first second heq
  have hf := certificate.connects first
  have hs := certificate.connects second
  unfold Connects at hf hs
  rw [hf, hs, Sym2.eq_iff] at heq
  rcases heq with heq | heq
  · exact certificate.edgeChild_injective heq.2
  · have hfirst := certificate.rank_decreases first
    have hsecond := certificate.rank_decreases second
    rw [heq.1, heq.2] at hfirst
    omega

end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
