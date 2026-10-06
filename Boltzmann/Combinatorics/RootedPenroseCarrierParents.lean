module

public import Boltzmann.Combinatorics.RootedPenroseCarrierDistance

/-!
# Actual parent candidates and discovery order under carrier renaming

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially proof part 4 on page 46. The source parent candidates
are the actual edges of G joining the preceding distance layer to the
displayed cluster, and the chosen parent is the least such actual edge.
Discovery compares distance first, then the original ordered edge identities.

The SAME primitive CarrierIso transports the independently defined source
and target predicates. Every target predecessor is covered by the actual
vertex equivalence; every target competitor and chosen-edge witness is
covered by the actual edge order isomorphism. No parent, minimum, coverage,
or discovery-alignment conclusion is supplied as a premise.

The finite parent-candidate set is identified as the literal mapped source
finset, not redefined by that image. This file stops before discovery rank,
truncated reached sets, selection, forbidden/AL-prime, and physical
multiplier/operator transport.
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
    [LinearOrder Edge] [LinearOrder Root]
    [LinearOrder Edge'] [LinearOrder Root']
    {source : RootedTruncatedPenroseData Cluster Edge Root}
    {target : RootedTruncatedPenroseData Cluster' Edge' Root'}

/-- Candidate status commutes with the literal edge and vertex maps.
The inverse direction accounts for every actual target predecessor. -/
theorem isParentCandidate_iff (iso : CarrierIso source target)
    (G : Finset Edge) (root : Root) (cluster : Cluster) (edge : Edge) :
    target.IsParentCandidate (iso.mapEdges G) (iso.rootOrderIso root)
        (iso.vertexEquiv cluster) (iso.edgeOrderIso edge) ↔
      source.IsParentCandidate G root cluster edge := by
  constructor
  · rintro ⟨member, predecessor, connects, distance⟩
    obtain ⟨original, rfl⟩ := iso.vertexEquiv.surjective predecessor
    refine ⟨(iso.mem_mapEdges_iff G edge).mp member, original,
      ((iso.clusterGraphIso).connects_iff edge original cluster).mp connects, ?_⟩
    simpa only [iso.rootDistance_eq] using distance
  · rintro ⟨member, predecessor, connects, distance⟩
    refine ⟨(iso.mem_mapEdges_iff G edge).mpr member, iso.vertexEquiv predecessor,
      ((iso.clusterGraphIso).connects_iff edge predecessor cluster).mpr connects, ?_⟩
    simpa only [iso.rootDistance_eq] using distance

/-- The actual independently defined candidate finsets agree under literal
edge renaming. Every target member is decoded through the edge equivalence. -/
theorem parentCandidates_eq_map (iso : CarrierIso source target)
    (G : Finset Edge) (root : Root) (cluster : Cluster) :
    target.parentCandidates (iso.mapEdges G) (iso.rootOrderIso root)
        (iso.vertexEquiv cluster) =
      (source.parentCandidates G root cluster).map iso.edgeOrderIso.toEquiv.toEmbedding := by
  apply Finset.ext
  intro targetEdge
  obtain ⟨edge, rfl⟩ := iso.edgeOrderIso.surjective targetEdge
  constructor
  · intro member
    have candidate := (target.mem_parentCandidates_iff (iso.mapEdges G)
      (iso.rootOrderIso root) (iso.vertexEquiv cluster) (iso.edgeOrderIso edge)).mp member
    exact Finset.mem_map.mpr ⟨edge,
      (source.mem_parentCandidates_iff G root cluster edge).mpr
        ((iso.isParentCandidate_iff G root cluster edge).mp candidate), rfl⟩
  · intro member
    obtain ⟨original, originalMember, same⟩ := Finset.mem_map.mp member
    have sameEdge : original = edge := iso.edgeOrderIso.injective same
    subst original
    exact (target.mem_parentCandidates_iff (iso.mapEdges G) (iso.rootOrderIso root)
      (iso.vertexEquiv cluster) (iso.edgeOrderIso edge)).mpr
        ((iso.isParentCandidate_iff G root cluster edge).mpr
          ((source.mem_parentCandidates_iff G root cluster edge).mp originalMember))

/-- Least-parent status is derived from candidate transport and the
primitive edge order isomorphism, with ALL target competitors included. -/
theorem isChosenParentEdge_iff (iso : CarrierIso source target)
    (G : Finset Edge) (root : Root) (cluster : Cluster) (edge : Edge) :
    target.IsChosenParentEdge (iso.mapEdges G) (iso.rootOrderIso root)
        (iso.vertexEquiv cluster) (iso.edgeOrderIso edge) ↔
      source.IsChosenParentEdge G root cluster edge := by
  constructor
  · rintro ⟨candidate, least⟩
    refine ⟨(iso.isParentCandidate_iff G root cluster edge).mp candidate, ?_⟩
    intro other otherCandidate
    exact iso.edgeOrderIso.le_iff_le.mp
      (least (iso.edgeOrderIso other)
        ((iso.isParentCandidate_iff G root cluster other).mpr otherCandidate))
  · rintro ⟨candidate, least⟩
    refine ⟨(iso.isParentCandidate_iff G root cluster edge).mpr candidate, ?_⟩
    intro other otherCandidate
    obtain ⟨original, rfl⟩ := iso.edgeOrderIso.surjective other
    exact iso.edgeOrderIso.le_iff_le.mpr
      (least original ((iso.isParentCandidate_iff G root cluster original).mp otherCandidate))

/-- The existing distance-first, parent-edge-second discovery relation is
preserved and reflected. Both target parent-edge witnesses are decoded
through the SAME actual edge order isomorphism. -/
theorem discoveryPrecedes_iff (iso : CarrierIso source target)
    (G : Finset Edge) (root : Root) (first second : Cluster) :
    target.DiscoveryPrecedes (iso.mapEdges G) (iso.rootOrderIso root)
        (iso.vertexEquiv first) (iso.vertexEquiv second) ↔
      source.DiscoveryPrecedes G root first second := by
  unfold DiscoveryPrecedes
  simp only [iso.rootDistance_eq]
  constructor
  · rintro (distance | ⟨sameDistance, firstEdge, secondEdge, firstParent, secondParent, order⟩)
    · exact Or.inl distance
    · obtain ⟨firstOriginal, rfl⟩ := iso.edgeOrderIso.surjective firstEdge
      obtain ⟨secondOriginal, rfl⟩ := iso.edgeOrderIso.surjective secondEdge
      exact Or.inr ⟨sameDistance, firstOriginal, secondOriginal,
        (iso.isChosenParentEdge_iff G root first firstOriginal).mp firstParent,
        (iso.isChosenParentEdge_iff G root second secondOriginal).mp secondParent,
        iso.edgeOrderIso.lt_iff_lt.mp order⟩
  · rintro (distance | ⟨sameDistance, firstEdge, secondEdge, firstParent, secondParent, order⟩)
    · exact Or.inl distance
    · exact Or.inr ⟨sameDistance, iso.edgeOrderIso firstEdge, iso.edgeOrderIso secondEdge,
        (iso.isChosenParentEdge_iff G root first firstEdge).mpr firstParent,
        (iso.isChosenParentEdge_iff G root second secondEdge).mpr secondParent,
        iso.edgeOrderIso.lt_iff_lt.mpr order⟩

end Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso
