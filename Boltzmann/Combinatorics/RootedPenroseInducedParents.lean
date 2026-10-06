module

public import Boltzmann.Combinatorics.RootedPenroseComponentMetric

/-!
# Literal parent and discovery choices under closed Penrose restriction

Locked source: Definition 5.7(2b) and the complete proof of Proposition
5.10, printed pages 41--47, especially the distance-layer parent and
discovery comparisons on pages 46--47.

The retained vertex region is closed for ORIGINAL F-connectivity. Every
competing parent candidate is an actual F-edge, so its predecessor and
both endpoints remain in the region. Thus the local candidate carrier
contains every original competitor, and its order is the inherited order
on the same edge identities. No edge-surjectivity or order-equivalence
hypothesis is introduced. Disconnected retained unions are allowed.

These are parent/discovery identities, not a selection commutation result,
a Case 2 truncation claim, or an AL' / operator factorization.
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

variable (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (F : Finset Edge)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F first second → second ∈ kept)

include closed

omit [DecidableEq Cluster] [DecidableEq Edge] in
/-- An original candidate cannot leave the retained F-component region. -/
private theorem candidate_endpoints_mem_kept
    (root : Root) (cluster : Cluster) (clusterKept : cluster ∈ kept)
    (edge : Edge) (candidate : data.IsParentCandidate F root cluster edge) :
    ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept := by
  obtain ⟨member, predecessor, connects, _⟩ := candidate
  have predecessorKept : predecessor ∈ kept :=
    closed clusterKept (Relation.EqvGen.rel _ _
      ⟨⟨edge, member⟩, data.clusterGraph.connects_symm connects⟩)
  intro vertex vertexMember
  change data.clusterGraph.endpoints edge = Sym2.mk predecessor cluster at connects
  rw [connects, Sym2.mem_iff] at vertexMember
  rcases vertexMember with rfl | rfl
  · exact predecessorKept
  · exact clusterKept

/-- The literal original edge is a parent candidate exactly when its
retained subtype is. The original predecessor is retained by F-closure. -/
theorem isParentCandidate_inducedOn_iff
    (root : {root : Root // data.rootCluster root ∈ kept})
    (cluster : {cluster : Cluster // cluster ∈ kept})
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    (data.inducedOn kept).IsParentCandidate (data.inducedEdges kept F) root cluster edge ↔
      data.IsParentCandidate F root.1 cluster.1 edge.1 := by
  constructor
  · rintro ⟨member, predecessor, connects, distance⟩
    refine ⟨(data.mem_inducedEdges_iff kept F edge).mp member, predecessor.1,
      (data.inducedOn_edgeJoins_iff kept edge predecessor cluster).mp connects, ?_⟩
    rwa [data.rootDistance_inducedOn_eq kept F closed root predecessor,
      data.rootDistance_inducedOn_eq kept F closed root cluster] at distance
  · rintro ⟨member, predecessor, connects, distance⟩
    have predecessorKept : predecessor ∈ kept :=
      closed cluster.2 (Relation.EqvGen.rel _ _
        ⟨⟨edge.1, member⟩, data.clusterGraph.connects_symm connects⟩)
    let localPredecessor : {vertex : Cluster // vertex ∈ kept} :=
      ⟨predecessor, predecessorKept⟩
    refine ⟨(data.mem_inducedEdges_iff kept F edge).mpr member, localPredecessor,
      (data.inducedOn_edgeJoins_iff kept edge localPredecessor cluster).mpr connects, ?_⟩
    rw [data.rootDistance_inducedOn_eq kept F closed root localPredecessor,
      data.rootDistance_inducedOn_eq kept F closed root cluster]
    exact distance

variable [LinearOrder Edge]

/-- Every original competing candidate survives, so least-parent selection
uses exactly the SAME edge order and SAME original edge identity. -/
theorem isChosenParentEdge_inducedOn_iff
    (root : {root : Root // data.rootCluster root ∈ kept})
    (cluster : {cluster : Cluster // cluster ∈ kept})
    (edge : {edge : Edge // ∀ vertex ∈ data.clusterGraph.endpoints edge, vertex ∈ kept}) :
    (data.inducedOn kept).IsChosenParentEdge (data.inducedEdges kept F) root cluster edge ↔
      data.IsChosenParentEdge F root.1 cluster.1 edge.1 := by
  constructor
  · rintro ⟨candidate, least⟩
    refine ⟨(data.isParentCandidate_inducedOn_iff kept F closed root cluster edge).mp
      candidate, ?_⟩
    intro other otherCandidate
    have internal := candidate_endpoints_mem_kept data kept F closed root.1
      cluster.1 cluster.2 other otherCandidate
    exact least ⟨other, internal⟩
      ((data.isParentCandidate_inducedOn_iff kept F closed root cluster
        ⟨other, internal⟩).mpr otherCandidate)
  · rintro ⟨candidate, least⟩
    refine ⟨(data.isParentCandidate_inducedOn_iff kept F closed root cluster edge).mpr
      candidate, ?_⟩
    intro other otherCandidate
    exact least other.1
      ((data.isParentCandidate_inducedOn_iff kept F closed root cluster other).mp
        otherCandidate)

/-- Both distance comparisons and the tie-breaking parent-edge comparison
are exactly the original discovery relation on the retained vertices. -/
theorem discoveryPrecedes_inducedOn_iff
    (root : {root : Root // data.rootCluster root ∈ kept})
    (first second : {cluster : Cluster // cluster ∈ kept}) :
    (data.inducedOn kept).DiscoveryPrecedes (data.inducedEdges kept F) root first second ↔
      data.DiscoveryPrecedes F root.1 first.1 second.1 := by
  unfold DiscoveryPrecedes
  rw [data.rootDistance_inducedOn_eq kept F closed root first,
    data.rootDistance_inducedOn_eq kept F closed root second]
  constructor
  · rintro (distance | ⟨distance, firstEdge, secondEdge, firstChosen, secondChosen, before⟩)
    · exact Or.inl distance
    · exact Or.inr ⟨distance, firstEdge.1, secondEdge.1,
        (data.isChosenParentEdge_inducedOn_iff kept F closed root first firstEdge).mp firstChosen,
        (data.isChosenParentEdge_inducedOn_iff kept F closed root second secondEdge).mp secondChosen,
        before⟩
  · rintro (distance | ⟨distance, firstEdge, secondEdge, firstChosen, secondChosen, before⟩)
    · exact Or.inl distance
    · have firstInternal := candidate_endpoints_mem_kept data kept F closed root.1
        first.1 first.2 firstEdge firstChosen.1
      have secondInternal := candidate_endpoints_mem_kept data kept F closed root.1
        second.1 second.2 secondEdge secondChosen.1
      exact Or.inr ⟨distance, ⟨firstEdge, firstInternal⟩, ⟨secondEdge, secondInternal⟩,
        (data.isChosenParentEdge_inducedOn_iff kept F closed root first
          ⟨firstEdge, firstInternal⟩).mpr firstChosen,
        (data.isChosenParentEdge_inducedOn_iff kept F closed root second
          ⟨secondEdge, secondInternal⟩).mpr secondChosen,
        before⟩

end

end Boltzmann.Combinatorics.RootedTruncatedPenroseData
