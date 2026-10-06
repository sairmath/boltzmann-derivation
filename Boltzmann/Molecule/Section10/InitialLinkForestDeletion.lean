module

public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# Exact component accounting when initial forest edges are deleted

Source: Proposition 10.1, printed page 96. Deleting q literal edges of a
tree yields q+1 components. Here the statement is proved for a whole
forest, preserving isolated vertices and every edge identity. The
component increment equals exactly the number of deleted edges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.Combinatorics

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- Edge deletion preserves the original literal-multigraph forest. -/
theorem initialLinkForest_edgeSubgraph_isForest
    (graph : FiniteUndirectedMultigraph Vertex Edge) (forest : graph.IsForest)
    (kept : Finset Edge) : (graph.edgeSubgraph kept).IsForest := by
  let certificate := graph.rankedForestCertificateOfForest forest
  apply FiniteUndirectedMultigraph.isForest_of_rankedCertificate
  exact {
    rank := certificate.rank
    edgeParent := fun edge => certificate.edgeParent edge.1
    edgeChild := fun edge => certificate.edgeChild edge.1
    connects := fun edge => certificate.connects edge.1
    rank_decreases := fun edge => certificate.rank_decreases edge.1
    edgeChild_injective := fun _ _ equal =>
      Subtype.ext (certificate.edgeChild_injective equal) }

/-- The complete vertex carrier is unchanged, so every removed forest edge
increases the number of components by exactly one, including empty input. -/
theorem initialLinkForest_deleted_edge_component_count
    (graph : FiniteUndirectedMultigraph Vertex Edge) (forest : graph.IsForest)
    (kept : Finset Edge) :
    Fintype.card (graph.edgeSubgraph kept).Component =
      Fintype.card graph.Component + (Fintype.card Edge - kept.card) := by
  have oldRank := graph.circuitRank_eq_zero_iff_isForest.mpr forest
  have newRank := (graph.edgeSubgraph kept).circuitRank_eq_zero_iff_isForest.mpr
    (initialLinkForest_edgeSubgraph_isForest graph forest kept)
  have keptBound : kept.card ≤ Fintype.card Edge := Finset.card_le_univ kept
  simp only [FiniteUndirectedMultigraph.circuitRank, Fintype.card_coe] at oldRank newRank
  omega

end

end Boltzmann.Molecule.Section10
