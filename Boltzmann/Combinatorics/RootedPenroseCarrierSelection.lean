module

public import Boltzmann.Combinatorics.RootedPenroseCarrierParents
public import Boltzmann.Combinatorics.RootedPenroseCarrierLeaders

/-!
# Exact rooted Penrose selection under ordered carrier renaming

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially the discovery order and first oversized component in
proof part 4 on page 46. Source and target already have their own graph,
root map, discovery index, truncated vertex set, and selection definition.

The same primitive CarrierIso identifies the literal finite predecessor
sets used by discoveryIndex. Their equal cardinalities give equal ranks.
The actual truncated root-component sets and SelectedByRoot predicates
then commute, and surjectivity over BOTH target roots and target vertices
transports every selection witness. No rank, reached-set, or selection
conclusion is supplied as a premise or substituted as a definition.

This is bijective carrier renaming, retaining every root, NOT deletion of
components in Case 2. It does not assert Case-2 restriction locality, a
forbidden/AL-prime identity, or physical multiplier/operator naturality.
The equalities hold for the existing definitions at every natural Lambda;
at Lambda = 0 they do not claim fidelity to the paper's positive-capacity
algorithm.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso

universe uCluster uEdge uRoot vCluster vEdge vRoot

variable {Cluster : Type uCluster} {Edge : Type uEdge} {Root : Type uRoot}
    {Cluster' : Type vCluster} {Edge' : Type vEdge} {Root' : Type vRoot}
    [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [Fintype Cluster'] [Fintype Edge'] [Fintype Root']
    [DecidableEq Cluster] [DecidableEq Cluster']
    [LinearOrder Edge] [LinearOrder Root]
    [LinearOrder Edge'] [LinearOrder Root']
    {source : RootedTruncatedPenroseData Cluster Edge Root}
    {target : RootedTruncatedPenroseData Cluster' Edge' Root'}

/-- Discovery rank is the cardinality of the exact non-root predecessor
fiber. The actual vertex equivalence identifies that fiber in both graphs. -/
theorem discoveryIndex_eq (iso : CarrierIso source target)
    (G : Finset Edge) (root : Root) (cluster : Cluster) :
    target.discoveryIndex (iso.mapEdges G) (iso.rootOrderIso root)
        (iso.vertexEquiv cluster) =
      source.discoveryIndex G root cluster := by
  classical
  unfold discoveryIndex
  symm
  apply Finset.card_equiv iso.vertexEquiv
  intro earlier
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, iso.rootCluster_map,
    iso.vertexEquiv.injective.eq_iff, iso.mem_rootComponentVertices_iff,
    iso.discoveryPrecedes_iff]

/-- The actual truncated vertex predicate uses the same root and the same
rank cutoff, including the explicitly inserted root at capacity zero. -/
theorem mem_truncatedRootComponentVertices_iff (iso : CarrierIso source target)
    (Lambda : ℕ) (G : Finset Edge) (root : Root) (cluster : Cluster) :
    iso.vertexEquiv cluster ∈ target.truncatedRootComponentVertices
        Lambda (iso.mapEdges G) (iso.rootOrderIso root) ↔
      cluster ∈ source.truncatedRootComponentVertices Lambda G root := by
  classical
  simp only [truncatedRootComponentVertices, Finset.mem_insert, Finset.mem_filter,
    Finset.mem_erase, ne_eq, iso.rootCluster_map, iso.vertexEquiv.injective.eq_iff,
    iso.mem_rootComponentVertices_iff, iso.discoveryIndex_eq]

/-- The independently defined truncated target set is exactly the literal
image of the original truncated set, not a range-defined replacement. -/
theorem truncatedRootComponentVertices_eq_map (iso : CarrierIso source target)
    (Lambda : ℕ) (G : Finset Edge) (root : Root) :
    target.truncatedRootComponentVertices Lambda (iso.mapEdges G) (iso.rootOrderIso root) =
      (source.truncatedRootComponentVertices Lambda G root).map iso.vertexEquiv.toEmbedding := by
  apply Finset.ext
  intro targetCluster
  obtain ⟨cluster, rfl⟩ := iso.vertexEquiv.surjective targetCluster
  constructor
  · intro member
    exact Finset.mem_map.mpr ⟨cluster,
      (iso.mem_truncatedRootComponentVertices_iff Lambda G root cluster).mp member, rfl⟩
  · intro member
    obtain ⟨original, originalMember, same⟩ := Finset.mem_map.mp member
    have sameCluster : original = cluster := iso.vertexEquiv.injective same
    subst original
    exact (iso.mem_truncatedRootComponentVertices_iff Lambda G root cluster).mpr originalMember

/-- Both branches of the existing reached-by-root predicate commute:
active complete components and the first oversized truncated component. -/
theorem selectedByRoot_iff (iso : CarrierIso source target)
    (Lambda : ℕ) (G : Finset Edge) (root : Root) (cluster : Cluster) :
    target.SelectedByRoot Lambda (iso.mapEdges G) (iso.rootOrderIso root)
        (iso.vertexEquiv cluster) ↔
      source.SelectedByRoot Lambda G root cluster := by
  simp only [SelectedByRoot, iso.isActiveFullLeader_iff,
    iso.mem_rootComponentVertices_iff, iso.isFirstOversizedLeader_iff,
    iso.mem_truncatedRootComponentVertices_iff]

/-- Actual selection membership commutes. Every target root and every
target cluster witness is covered by the primitive equivalences. -/
theorem mem_selection_iff (iso : CarrierIso source target)
    (Lambda : ℕ) (G : Finset Edge) (edge : Edge) :
    iso.edgeOrderIso edge ∈ target.selection Lambda (iso.mapEdges G) ↔
      edge ∈ source.selection Lambda G := by
  constructor
  · intro member
    obtain ⟨inG, targetRoot, targetCluster, notRoot, reached, parent⟩ :=
      (target.mem_selection_iff Lambda (iso.mapEdges G) (iso.edgeOrderIso edge)).mp member
    obtain ⟨root, rfl⟩ := iso.rootOrderIso.surjective targetRoot
    obtain ⟨cluster, rfl⟩ := iso.vertexEquiv.surjective targetCluster
    refine (source.mem_selection_iff Lambda G edge).mpr
      ⟨(iso.mem_mapEdges_iff G edge).mp inG, root, cluster, ?_,
        (iso.selectedByRoot_iff Lambda G root cluster).mp reached,
        (iso.isChosenParentEdge_iff G root cluster edge).mp parent⟩
    intro same
    exact notRoot ((congrArg iso.vertexEquiv same).trans (iso.rootCluster_map root).symm)
  · intro member
    obtain ⟨inG, root, cluster, notRoot, reached, parent⟩ :=
      (source.mem_selection_iff Lambda G edge).mp member
    refine (target.mem_selection_iff Lambda (iso.mapEdges G) (iso.edgeOrderIso edge)).mpr
      ⟨(iso.mem_mapEdges_iff G edge).mpr inG, iso.rootOrderIso root,
        iso.vertexEquiv cluster, ?_,
        (iso.selectedByRoot_iff Lambda G root cluster).mpr reached,
        (iso.isChosenParentEdge_iff G root cluster edge).mpr parent⟩
    intro same
    exact notRoot (iso.vertexEquiv.injective (same.trans (iso.rootCluster_map root)))

/-- The EXISTING Penrose selection is covariant under the primitive
ordered carrier isomorphism. No Case-1 smallness is needed for bijective
renaming, since no earlier root or cluster component has been removed. -/
theorem selection_eq_map (iso : CarrierIso source target)
    (Lambda : ℕ) (G : Finset Edge) :
    target.selection Lambda (iso.mapEdges G) = iso.mapEdges (source.selection Lambda G) := by
  change target.selection Lambda (iso.mapEdges G) =
    (source.selection Lambda G).map iso.edgeOrderIso.toEquiv.toEmbedding
  apply Finset.ext
  intro targetEdge
  obtain ⟨edge, rfl⟩ := iso.edgeOrderIso.surjective targetEdge
  constructor
  · intro member
    exact Finset.mem_map.mpr ⟨edge, (iso.mem_selection_iff Lambda G edge).mp member, rfl⟩
  · intro member
    obtain ⟨original, originalMember, same⟩ := Finset.mem_map.mp member
    have sameEdge : original = edge := iso.edgeOrderIso.injective same
    subst original
    exact (iso.mem_selection_iff Lambda G edge).mpr originalMember

end Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso
