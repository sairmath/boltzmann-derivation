module

public import Boltzmann.Combinatorics.RootedTruncatedPenrose

/-!
# Literal induced carriers for the rooted Penrose construction

Locked source: the COMPLETE proof of Proposition 5.10, especially the
component product in Definition 5.7(2b) and equations (5.14), (5.22),
(5.29), and the algorithm and forbidden clauses, printed pages 41--47.

Restriction keeps every original possible edge with both endpoints in
the chosen cluster region, not just the selected forest edges. Roots are
the original root subtype, including multiple roots in one cluster.
The subtype orders are inherited; no root compression or new physical
labeling is performed. All endpoint and selected-edge identities below
are literal. No local selection, forbidden-set or operator identity is
claimed by this carrier construction alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData

universe u v w

variable {Cluster : Type u} {Edge : Type v} {Root : Type w}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [DecidableEq Edge]

noncomputable section

/-- Restrict the original possible-edge graph and root map to a literal
cluster region. All internal possible edges and original roots survive. -/
def inducedOn (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) :
    RootedTruncatedPenroseData {cluster : Cluster // cluster ∈ kept}
      {edge : Edge // ∀ cluster ∈ data.clusterGraph.endpoints edge, cluster ∈ kept}
      {root : Root // data.rootCluster root ∈ kept} where
  clusterGraph.endpoints edge := (data.clusterGraph.endpoints edge.1).attachWith edge.2
  rootCluster root := ⟨data.rootCluster root.1, root.2⟩

/-- The local edge set is the preimage of the ORIGINAL edge identities. -/
def inducedEdges (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (F : Finset Edge) :
    Finset {edge : Edge // ∀ cluster ∈ data.clusterGraph.endpoints edge, cluster ∈ kept} :=
  Finset.univ.filter fun edge => edge.1 ∈ F

omit [DecidableEq Edge] in
/-- Forgetting endpoint membership proofs recovers the original pair. -/
@[simp] theorem inducedOn_endpoints_map
    (data : RootedTruncatedPenroseData Cluster Edge Root) (kept : Finset Cluster)
    (edge : {edge : Edge // ∀ cluster ∈ data.clusterGraph.endpoints edge, cluster ∈ kept}) :
    ((data.inducedOn kept).clusterGraph.endpoints edge).map Subtype.val =
      data.clusterGraph.endpoints edge.1 :=
  Sym2.attachWith_map_subtypeVal edge.2

omit [DecidableEq Edge] in
/-- Every local root retains its literal original cluster. -/
@[simp] theorem inducedOn_rootCluster_val
    (data : RootedTruncatedPenroseData Cluster Edge Root) (kept : Finset Cluster)
    (root : {root : Root // data.rootCluster root ∈ kept}) :
    ((data.inducedOn kept).rootCluster root).1 = data.rootCluster root.1 := rfl

/-- Restriction neither changes nor substitutes the selected edge identity. -/
@[simp] theorem mem_inducedEdges_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root) (kept : Finset Cluster)
    (F : Finset Edge)
    (edge : {edge : Edge // ∀ cluster ∈ data.clusterGraph.endpoints edge, cluster ∈ kept}) :
    edge ∈ data.inducedEdges kept F ↔ edge.1 ∈ F := by
  simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq Edge] in
/-- Literal unordered endpoint correspondence, with no orientation choice. -/
theorem inducedOn_edgeJoins_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root) (kept : Finset Cluster)
    (edge : {edge : Edge // ∀ cluster ∈ data.clusterGraph.endpoints edge, cluster ∈ kept})
    (first second : {cluster : Cluster // cluster ∈ kept}) :
    (data.inducedOn kept).EdgeJoins edge first second ↔
      data.EdgeJoins edge.1 first.1 second.1 := by
  change (data.inducedOn kept).clusterGraph.endpoints edge = Sym2.mk first second ↔ _
  rw [← (Sym2.map.injective Subtype.val_injective).eq_iff]
  simp only [inducedOn_endpoints_map, Sym2.map_mk]
  rfl

/-- The restricted selected graph has exactly the original adjacency on
the retained vertices. Parallel identities are still in the edge carrier. -/
theorem inducedOn_graphAt_adjacent_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root) (kept : Finset Cluster)
    (F : Finset Edge) (first second : {cluster : Cluster // cluster ∈ kept}) :
    ((data.inducedOn kept).graphAt (data.inducedEdges kept F)).Adjacent first second ↔
      (data.graphAt F).Adjacent first.1 second.1 := by
  constructor
  · rintro ⟨edge, connects⟩
    exact ⟨⟨edge.1.1, (data.mem_inducedEdges_iff kept F edge.1).mp edge.2⟩,
      (data.inducedOn_edgeJoins_iff kept edge.1 first second).mp connects⟩
  · rintro ⟨edge, connects⟩
    have internal : ∀ cluster ∈ data.clusterGraph.endpoints edge.1, cluster ∈ kept := by
      intro cluster member
      change data.clusterGraph.endpoints edge.1 = Sym2.mk first.1 second.1 at connects
      rw [connects, Sym2.mem_iff] at member
      rcases member with rfl | rfl
      · exact first.2
      · exact second.2
    refine ⟨⟨⟨edge.1, internal⟩,
      (data.mem_inducedEdges_iff kept F ⟨edge.1, internal⟩).mpr edge.2⟩, ?_⟩
    exact (data.inducedOn_edgeJoins_iff kept ⟨edge.1, internal⟩ first second).mpr connects

/-- The genuine selected local graph is precisely the induced original
simple graph. This bridge is for reachability/metric only, not edge counts. -/
theorem inducedOn_graphAt_simpleGraph
    (data : RootedTruncatedPenroseData Cluster Edge Root) (kept : Finset Cluster)
    (F : Finset Edge) :
    ((data.inducedOn kept).graphAt (data.inducedEdges kept F)).simpleGraph =
      (data.graphAt F).simpleGraph.induce (kept : Set Cluster) := by
  ext first second
  rw [FiniteUndirectedMultigraph.simpleGraph_adj]
  change (first ≠ second ∧ _) ↔ (data.graphAt F).simpleGraph.Adj first.1 second.1
  rw [FiniteUndirectedMultigraph.simpleGraph_adj, data.inducedOn_graphAt_adjacent_iff]
  exact and_congr (not_congr Subtype.val_injective.eq_iff.symm) Iff.rfl

end

end Boltzmann.Combinatorics.RootedTruncatedPenroseData
