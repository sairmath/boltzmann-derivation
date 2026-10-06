module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectedStateProper
public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Section 15: the literal remaining bond forest is an acyclic core graph

The core algorithm uses the auxiliary simple bond graph. We derive its
acyclicity from the original edge-identity-preserving multigraph forest,
not conversely. The ranked-cycle argument is the existing private proof
in `Proposition518Equation579UnorderedPenroseConstruction`, restated here
as a small Section-15 bridge without importing an analytic application.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Boltzmann.Combinatorics
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem simpleGraph_acyclic_of_ranked
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (certificate : graph.RankedForestCertificate) :
    graph.simpleGraph.IsAcyclic := by
  classical
  intro start cycle hcycle
  have support : cycle.support.toFinset.Nonempty := by
    refine ⟨start, ?_⟩
    simp
  obtain ⟨highest, member, maximal⟩ :=
    cycle.support.toFinset.exists_max_image certificate.rank support
  have inSupport : highest ∈ cycle.support := by simpa using member
  let rotated := cycle.rotate highest inSupport
  have cyclic : rotated.IsCycle := hcycle.rotate inSupport
  have nonempty : ¬ rotated.Nil := cyclic.not_nil
  have firstAdjacent : graph.simpleGraph.Adj highest rotated.snd := rotated.adj_snd nonempty
  have lastAdjacent : graph.simpleGraph.Adj rotated.penultimate highest :=
    rotated.adj_penultimate nonempty
  obtain ⟨_, firstEdge, firstConnects⟩ :=
    (graph.simpleGraph_adj highest rotated.snd).mp firstAdjacent
  obtain ⟨_, lastEdge, lastConnects⟩ :=
    (graph.simpleGraph_adj rotated.penultimate highest).mp lastAdjacent
  have secondSupport : rotated.snd ∈ cycle.support := by
    rw [← cycle.mem_support_rotate_iff highest inSupport]
    exact List.mem_of_mem_tail (rotated.snd_mem_tail_support nonempty)
  have lastSupport : rotated.penultimate ∈ cycle.support := by
    rw [← cycle.mem_support_rotate_iff highest inSupport]
    exact List.mem_of_mem_dropLast (rotated.penultimate_mem_dropLast_support nonempty)
  have secondMax : certificate.rank rotated.snd ≤ certificate.rank highest :=
    maximal _ (by simpa using secondSupport)
  have lastMax : certificate.rank rotated.penultimate ≤ certificate.rank highest :=
    maximal _ (by simpa using lastSupport)
  have firstChild : certificate.edgeChild firstEdge = highest := by
    rcases firstConnects.order_eq_or_swap (certificate.connects firstEdge) with same | swapped
    · have smaller := certificate.rank_decreases firstEdge
      rw [← same.1, ← same.2] at smaller
      exact False.elim ((not_lt_of_ge secondMax) smaller)
    · exact swapped.1.symm
  have lastChild : certificate.edgeChild lastEdge = highest := by
    rcases lastConnects.order_eq_or_swap (certificate.connects lastEdge) with same | swapped
    · exact same.2.symm
    · have smaller := certificate.rank_decreases lastEdge
      rw [← swapped.2, ← swapped.1] at smaller
      exact False.elim ((not_lt_of_ge lastMax) smaller)
  have sameEdge : firstEdge = lastEdge :=
    certificate.edgeChild_injective (firstChild.trans lastChild.symm)
  have endpoints : Sym2.mk highest rotated.snd = Sym2.mk rotated.penultimate highest :=
    firstConnects.symm.trans (sameEdge ▸ lastConnects)
  rcases Sym2.eq_iff.mp endpoints with same | swapped
  · exact lastAdjacent.ne same.1.symm
  · exact cyclic.snd_ne_penultimate swapped.2

/-- A literal induced-bond forest has an acyclic auxiliary simple graph.
Only this implication is used; no parallel bond identity is discarded in
the source forest premise. -/
theorem section15MaintrSelectedState_simple_forest (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (forest : (M.inducedBondMultigraph orientation A).IsForest) :
    (M.bondSimpleGraph A).IsAcyclic := by
  let graph := M.inducedBondMultigraph orientation A
  have same : graph.simpleGraph = M.bondSimpleGraph A := by
    ext a b
    simp only [graph, FiniteUndirectedMultigraph.simpleGraph_adj,
      M.inducedBondMultigraph_adjacent_iff, M.bondSimpleGraph_adj]
  rw [← same]
  exact simpleGraph_acyclic_of_ranked graph (graph.rankedForestCertificateOfForest forest)

end
end Boltzmann.Molecule.RawIncidence
