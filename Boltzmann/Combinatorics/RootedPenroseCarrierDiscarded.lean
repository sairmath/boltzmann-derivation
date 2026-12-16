module

public import Boltzmann.Combinatorics.RootedPenroseCarrierRegions
public import Boltzmann.Combinatorics.RootedTruncatedPenroseAllowed

/-!
# Actual discarded clusters and internal edges under carrier renaming

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially equations (5.21)--(5.22) and (5.27)--(5.29). The discarded
region is the existing complement of the union of all rooted components,
not a supplied residual region. Every endpoint and root is covered by the
same CarrierIso. No component-deletion locality, actual physical factor,
forbidden-set, or operator identity is claimed here.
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

/-- The independently defined discarded complement keeps exact membership. -/
theorem mem_discardedClusters_iff (iso : CarrierIso source target)
    (F : Finset Edge) (vertex : Cluster) :
    iso.vertexEquiv vertex ∈ target.discardedClusters (iso.mapEdges F) ↔
      vertex ∈ source.discardedClusters F := by
  rw [target.mem_discardedClusters_iff, source.mem_discardedClusters_iff,
    iso.mem_rootedComponentUnion_iff]

/-- The whole actual discarded target region is the mapped source region. -/
theorem discardedClusters_eq_map (iso : CarrierIso source target)
    (F : Finset Edge) :
    target.discardedClusters (iso.mapEdges F) =
      (source.discardedClusters F).map iso.vertexEquiv.toEmbedding := by
  apply Finset.ext
  intro vertex
  rw [Finset.mem_map_equiv]
  simpa only [Equiv.apply_symm_apply] using
    iso.mem_discardedClusters_iff F (iso.vertexEquiv.symm vertex)

omit [DecidableEq Cluster] [DecidableEq Cluster'] in
/-- Internal-edge status is exact for any literally mapped vertex region. -/
theorem edgeInternalTo_iff (iso : CarrierIso source target)
    (region : Finset Cluster) (edge : Edge) :
    target.EdgeInternalTo (region.map iso.vertexEquiv.toEmbedding) (iso.edgeOrderIso edge) ↔
      source.EdgeInternalTo region edge := by
  constructor
  · rintro ⟨first, firstMember, second, secondMember, joins⟩
    obtain ⟨originalFirst, originalFirstMember, rfl⟩ := Finset.mem_map.mp firstMember
    obtain ⟨originalSecond, originalSecondMember, rfl⟩ := Finset.mem_map.mp secondMember
    exact ⟨originalFirst, originalFirstMember, originalSecond, originalSecondMember,
      (iso.edgeJoins_iff edge originalFirst originalSecond).mp joins⟩
  · rintro ⟨first, firstMember, second, secondMember, joins⟩
    exact ⟨iso.vertexEquiv first, Finset.mem_map.mpr ⟨first, firstMember, rfl⟩,
      iso.vertexEquiv second, Finset.mem_map.mpr ⟨second, secondMember, rfl⟩,
      (iso.edgeJoins_iff edge first second).mpr joins⟩

/-- In particular both endpoints lie in the ACTUAL discarded region exactly
when their original endpoints lie in the original discarded region. -/
theorem edgeInternalTo_discardedClusters_iff (iso : CarrierIso source target)
    (F : Finset Edge) (edge : Edge) :
    target.EdgeInternalTo (target.discardedClusters (iso.mapEdges F))
        (iso.edgeOrderIso edge) ↔
      source.EdgeInternalTo (source.discardedClusters F) edge := by
  rw [iso.discardedClusters_eq_map]
  exact iso.edgeInternalTo_iff (source.discardedClusters F) edge

/-- The actual ambient-possible internal edges retain the same E and F. -/
theorem mem_discardedInternalEdges_iff (iso : CarrierIso source target)
    (E F : Finset Edge) (edge : Edge) :
    iso.edgeOrderIso edge ∈
        target.discardedInternalEdges (iso.mapEdges E) (iso.mapEdges F) ↔
      edge ∈ source.discardedInternalEdges E F := by
  rw [target.mem_discardedInternalEdges_iff, source.mem_discardedInternalEdges_iff,
    iso.mem_mapEdges_iff, iso.edgeInternalTo_discardedClusters_iff]

/-- The discarded-internal finite edge set is mapped literally, preserving
all parallel edge identities and not only its cardinality. -/
theorem discardedInternalEdges_eq_map (iso : CarrierIso source target)
    (E F : Finset Edge) :
    target.discardedInternalEdges (iso.mapEdges E) (iso.mapEdges F) =
      iso.mapEdges (source.discardedInternalEdges E F) := by
  apply Finset.ext
  intro edge
  obtain ⟨original, rfl⟩ := iso.edgeOrderIso.surjective edge
  rw [iso.mem_mapEdges_iff]
  exact iso.mem_discardedInternalEdges_iff E F original

end Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso
