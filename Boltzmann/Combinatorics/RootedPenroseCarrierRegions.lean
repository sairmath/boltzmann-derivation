module

public import Boltzmann.Combinatorics.RootedPenroseCarrierDistance

/-!
# Exact operated regions under ordered carrier renaming

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially the layer and operated-region definitions used by the
six forbidden clauses on page 47. These are independently defined source
and target regions, transported by the SAME primitive CarrierIso.

All roots are retained by a root order isomorphism. This is not a locality
claim for deletion of roots or components and does not prove forbidden-set,
AL-prime, or physical multiplier transport.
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

/-- The actual distance layer preserves its literal vertex membership. -/
theorem mem_rootLayerVertices_iff (iso : CarrierIso source target)
    (F : Finset Edge) (root : Root) (q : ℕ) (vertex : Cluster) :
    iso.vertexEquiv vertex ∈
        target.rootLayerVertices (iso.mapEdges F) (iso.rootOrderIso root) q ↔
      vertex ∈ source.rootLayerVertices F root q := by
  rw [target.mem_rootLayerVertices_iff, source.mem_rootLayerVertices_iff,
    iso.mem_rootComponentVertices_iff, iso.rootDistance_eq]

/-- The entire target layer is the exact image of the source layer. -/
theorem rootLayerVertices_eq_map (iso : CarrierIso source target)
    (F : Finset Edge) (root : Root) (q : ℕ) :
    target.rootLayerVertices (iso.mapEdges F) (iso.rootOrderIso root) q =
      (source.rootLayerVertices F root q).map iso.vertexEquiv.toEmbedding := by
  classical
  apply Finset.ext
  intro vertex
  rw [Finset.mem_map_equiv]
  simpa only [Equiv.apply_symm_apply] using
    iso.mem_rootLayerVertices_iff F root q (iso.vertexEquiv.symm vertex)

/-- Literal edge adjacency commutes with the original vertex and edge maps. -/
theorem edgeJoins_iff (iso : CarrierIso source target)
    (edge : Edge) (first second : Cluster) :
    target.EdgeJoins (iso.edgeOrderIso edge)
        (iso.vertexEquiv first) (iso.vertexEquiv second) ↔
      source.EdgeJoins edge first second :=
  iso.clusterGraphIso.connects_iff edge first second

/-- Every target layer witness is decoded through the vertex equivalence. -/
theorem joinsLayerToCluster_iff (iso : CarrierIso source target)
    (F : Finset Edge) (root : Root) (q : ℕ) (edge : Edge) (cluster : Cluster) :
    target.JoinsLayerToCluster (iso.mapEdges F) (iso.rootOrderIso root) q
        (iso.edgeOrderIso edge) (iso.vertexEquiv cluster) ↔
      source.JoinsLayerToCluster F root q edge cluster := by
  constructor
  · rintro ⟨earlier, member, joins⟩
    obtain ⟨original, rfl⟩ := iso.vertexEquiv.surjective earlier
    exact ⟨original, (iso.mem_rootLayerVertices_iff F root q original).mp member,
      (iso.edgeJoins_iff edge original cluster).mp joins⟩
  · rintro ⟨earlier, member, joins⟩
    exact ⟨iso.vertexEquiv earlier,
      (iso.mem_rootLayerVertices_iff F root q earlier).mpr member,
      (iso.edgeJoins_iff edge earlier cluster).mpr joins⟩

variable [DecidableEq Cluster] [DecidableEq Cluster']

/-- Rooted-component union membership uses every actual root on both sides. -/
theorem mem_rootedComponentUnion_iff (iso : CarrierIso source target)
    (F : Finset Edge) (vertex : Cluster) :
    iso.vertexEquiv vertex ∈ target.rootedComponentUnion (iso.mapEdges F) ↔
      vertex ∈ source.rootedComponentUnion F := by
  classical
  simp only [rootedComponentUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨root, member⟩
    obtain ⟨original, rfl⟩ := iso.rootOrderIso.surjective root
    exact ⟨original, (iso.mem_rootComponentVertices_iff F original vertex).mp member⟩
  · rintro ⟨root, member⟩
    exact ⟨iso.rootOrderIso root,
      (iso.mem_rootComponentVertices_iff F root vertex).mpr member⟩

/-- Components before a root are compared using the exact root order. -/
theorem mem_componentsBefore_iff (iso : CarrierIso source target)
    (F : Finset Edge) (root : Root) (vertex : Cluster) :
    iso.vertexEquiv vertex ∈
        target.componentsBefore (iso.mapEdges F) (iso.rootOrderIso root) ↔
      vertex ∈ source.componentsBefore F root := by
  classical
  simp only [componentsBefore, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨earlier, order, member⟩
    obtain ⟨original, rfl⟩ := iso.rootOrderIso.surjective earlier
    exact ⟨original, iso.rootOrderIso.lt_iff_lt.mp order,
      (iso.mem_rootComponentVertices_iff F original vertex).mp member⟩
  · rintro ⟨earlier, order, member⟩
    exact ⟨iso.rootOrderIso earlier, iso.rootOrderIso.lt_iff_lt.mpr order,
      (iso.mem_rootComponentVertices_iff F earlier vertex).mpr member⟩

/-- The region through the stopping root retains that exact root label. -/
theorem mem_componentsThrough_iff (iso : CarrierIso source target)
    (F : Finset Edge) (root : Root) (vertex : Cluster) :
    iso.vertexEquiv vertex ∈
        target.componentsThrough (iso.mapEdges F) (iso.rootOrderIso root) ↔
      vertex ∈ source.componentsThrough F root := by
  classical
  simp only [componentsThrough, Finset.mem_union, iso.mem_componentsBefore_iff,
    iso.mem_rootComponentVertices_iff]

/-- The union of all root components is exactly the mapped source region. -/
theorem rootedComponentUnion_eq_map (iso : CarrierIso source target)
    (F : Finset Edge) :
    target.rootedComponentUnion (iso.mapEdges F) =
      (source.rootedComponentUnion F).map iso.vertexEquiv.toEmbedding := by
  apply Finset.ext
  intro vertex
  rw [Finset.mem_map_equiv]
  simpa only [Equiv.apply_symm_apply] using
    iso.mem_rootedComponentUnion_iff F (iso.vertexEquiv.symm vertex)

/-- The full operated region strictly before the cutoff is mapped literally. -/
theorem componentsBefore_eq_map (iso : CarrierIso source target)
    (F : Finset Edge) (root : Root) :
    target.componentsBefore (iso.mapEdges F) (iso.rootOrderIso root) =
      (source.componentsBefore F root).map iso.vertexEquiv.toEmbedding := by
  apply Finset.ext
  intro vertex
  rw [Finset.mem_map_equiv]
  simpa only [Equiv.apply_symm_apply] using
    iso.mem_componentsBefore_iff F root (iso.vertexEquiv.symm vertex)

/-- The region including the cutoff component is mapped literally as well. -/
theorem componentsThrough_eq_map (iso : CarrierIso source target)
    (F : Finset Edge) (root : Root) :
    target.componentsThrough (iso.mapEdges F) (iso.rootOrderIso root) =
      (source.componentsThrough F root).map iso.vertexEquiv.toEmbedding := by
  apply Finset.ext
  intro vertex
  rw [Finset.mem_map_equiv]
  simpa only [Equiv.apply_symm_apply] using
    iso.mem_componentsThrough_iff F root (iso.vertexEquiv.symm vertex)

end Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso
