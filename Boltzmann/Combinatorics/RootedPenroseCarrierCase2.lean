module

public import Boltzmann.Combinatorics.RootedPenroseCarrierSelection
public import Boltzmann.Combinatorics.RootedPenroseCarrierRegions

/-!
# The actual Case-2 boundary and sixth forbidden clause under renaming

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, including the page-47 last root, last layer, last discovered cluster
and last parent edge. The existing Case-2 boundary is transported field by
field using previously PROVED graph, order, rank and parent transport.
No boundary- or forbidden-alignment conclusion is accepted as a premise.

This is bijective carrier renaming with every root retained, not deletion
of a component before the first oversized root. The existing capacity
requirement 2 <= Lambda is preserved without weakening it.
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

/-- Every nontrivial boundary field is derived for the existing target
data, with the same numerical capacity, last layer and discovery index. -/
def mapForbiddenCase2Data (iso : CarrierIso source target)
    {Lambda : ℕ} {F : Finset Edge} (boundary : ForbiddenCase2Data source Lambda F) :
    ForbiddenCase2Data target Lambda (iso.mapEdges F) where
  two_le_Lambda := boundary.two_le_Lambda
  r0 := iso.rootOrderIso boundary.r0
  firstOversized := (iso.isFirstOversizedLeader_iff Lambda F boundary.r0).mpr
    boundary.firstOversized
  component_card_eq := (iso.rootComponentVertices_card_eq F boundary.r0).trans
    boundary.component_card_eq
  q0 := boundary.q0
  lastCluster := iso.vertexEquiv boundary.lastCluster
  lastCluster_mem :=
    (iso.mem_rootLayerVertices_iff F boundary.r0 boundary.q0 boundary.lastCluster).mpr
      boundary.lastCluster_mem
  lastCluster_ne_root := by
    intro same
    exact boundary.lastCluster_ne_root
      (iso.vertexEquiv.injective (same.trans (iso.rootCluster_map boundary.r0)))
  lastDiscoveryIndex := (iso.discoveryIndex_eq F boundary.r0 boundary.lastCluster).trans
    boundary.lastDiscoveryIndex
  o0 := iso.edgeOrderIso boundary.o0
  o0_chosen :=
    (iso.isChosenParentEdge_iff F boundary.r0 boundary.lastCluster boundary.o0).mpr
      boundary.o0_chosen

/-- The original stopping root is transported by the exact root order map. -/
@[simp] theorem mapForbiddenCase2Data_r0 (iso : CarrierIso source target)
    {Lambda : ℕ} {F : Finset Edge} (boundary : ForbiddenCase2Data source Lambda F) :
    (iso.mapForbiddenCase2Data boundary).r0 = iso.rootOrderIso boundary.r0 := rfl

/-- The last discovered cluster is transported by the exact vertex map. -/
@[simp] theorem mapForbiddenCase2Data_lastCluster (iso : CarrierIso source target)
    {Lambda : ℕ} {F : Finset Edge} (boundary : ForbiddenCase2Data source Lambda F) :
    (iso.mapForbiddenCase2Data boundary).lastCluster = iso.vertexEquiv boundary.lastCluster := rfl

/-- The last selected parent is the SAME ordered edge identity under renaming. -/
@[simp] theorem mapForbiddenCase2Data_o0 (iso : CarrierIso source target)
    {Lambda : ℕ} {F : Finset Edge} (boundary : ForbiddenCase2Data source Lambda F) :
    (iso.mapForbiddenCase2Data boundary).o0 = iso.edgeOrderIso boundary.o0 := rfl

/-- Clause (6) retains its actual outside condition and all three branches,
including the strict comparison against the actual last parent edge. -/
theorem forbiddenClause6_iff (iso : CarrierIso source target)
    {Lambda : ℕ} {F : Finset Edge} (boundary : ForbiddenCase2Data source Lambda F)
    (edge : Edge) :
    target.ForbiddenClause6 (iso.mapForbiddenCase2Data boundary) (iso.edgeOrderIso edge) ↔
      source.ForbiddenClause6 boundary edge := by
  unfold ForbiddenClause6
  constructor
  · rintro ⟨outside, notMember, inside, joins, branch⟩
    obtain ⟨originalOutside, rfl⟩ := iso.vertexEquiv.surjective outside
    obtain ⟨originalInside, rfl⟩ := iso.vertexEquiv.surjective inside
    refine ⟨originalOutside, ?_, originalInside,
      (iso.edgeJoins_iff edge originalOutside originalInside).mp joins, ?_⟩
    · exact fun member => notMember
        ((iso.mem_componentsThrough_iff F boundary.r0 originalOutside).mpr member)
    · simpa only [mapForbiddenCase2Data, iso.mem_componentsBefore_iff,
        iso.mem_rootLayerVertices_iff, iso.edgeOrderIso.lt_iff_lt] using branch
  · rintro ⟨outside, notMember, inside, joins, branch⟩
    refine ⟨iso.vertexEquiv outside, ?_, iso.vertexEquiv inside,
      (iso.edgeJoins_iff edge outside inside).mpr joins, ?_⟩
    · exact fun member => notMember
        ((iso.mem_componentsThrough_iff F boundary.r0 outside).mp member)
    · simpa only [mapForbiddenCase2Data, iso.mem_componentsBefore_iff,
        iso.mem_rootLayerVertices_iff, iso.edgeOrderIso.lt_iff_lt] using branch

end Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso
