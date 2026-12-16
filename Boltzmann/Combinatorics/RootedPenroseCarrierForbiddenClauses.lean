module

public import Boltzmann.Combinatorics.RootedPenroseCarrierRegions
public import Boltzmann.Combinatorics.RootedPenroseCarrierLeaders

/-!
# Exact forbidden clauses (1)--(4) under ordered carrier renaming

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially the complete forbidden-set definition on pages 46--47.
The independently defined source and target clauses are compared through
the SAME primitive CarrierIso. Clauses (1)--(3) use an arbitrary region
and its literal vertex image; clause (4) uses the actual rooted components.

All target vertex, root, and selected-edge witnesses are decoded by the
primitive equivalences. In clause (3), uniqueness is checked against EVERY
target edge competitor; in clause (4), the outside condition is checked
against EVERY target root, including roots with repeated component owners.
Strict edge order is preserved and reflected, not supplied as a premise.

This is full-carrier renaming, not deletion of roots or components. No
clause-alignment premise, Case-2 boundary, selected-set, forbidden-set,
AL-prime, or physical multiplier/operator conclusion is assumed or proved.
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

/-- Literal region images preserve and reflect each original vertex. -/
private theorem mem_mappedRegion_iff (iso : CarrierIso source target)
    (region : Finset Cluster) (vertex : Cluster) :
    iso.vertexEquiv vertex ∈ region.map iso.vertexEquiv.toEmbedding ↔
      vertex ∈ region := by
  exact Finset.mem_map' iso.vertexEquiv.toEmbedding

/-- Clause (1) transports the actual endpoint pair and its failure of
connectivity in the independently defined finite-edge graphs. -/
theorem forbiddenClause1Within_iff (iso : CarrierIso source target)
    (F : Finset Edge) (region : Finset Cluster) (edge : Edge) :
    target.ForbiddenClause1Within (iso.mapEdges F)
        (region.map iso.vertexEquiv.toEmbedding) (iso.edgeOrderIso edge) ↔
      source.ForbiddenClause1Within F region edge := by
  constructor
  · rintro ⟨first, firstMem, second, secondMem, different, joins⟩
    obtain ⟨originalFirst, rfl⟩ := iso.vertexEquiv.surjective first
    obtain ⟨originalSecond, rfl⟩ := iso.vertexEquiv.surjective second
    exact ⟨originalFirst, (iso.mem_mappedRegion_iff region originalFirst).mp firstMem,
      originalSecond, (iso.mem_mappedRegion_iff region originalSecond).mp secondMem,
      fun same => different
        ((iso.sameComponentAt_iff F originalFirst originalSecond).mpr same),
      (iso.edgeJoins_iff edge originalFirst originalSecond).mp joins⟩
  · rintro ⟨first, firstMem, second, secondMem, different, joins⟩
    exact ⟨iso.vertexEquiv first, (iso.mem_mappedRegion_iff region first).mpr firstMem,
      iso.vertexEquiv second, (iso.mem_mappedRegion_iff region second).mpr secondMem,
      fun same => different ((iso.sameComponentAt_iff F first second).mp same),
      (iso.edgeJoins_iff edge first second).mpr joins⟩

/-- Clause (2) retains the actual component leader, both exact distance
layers, the unchanged numerical gap, and the literal edge endpoints. -/
theorem forbiddenClause2Within_iff (iso : CarrierIso source target)
    (F : Finset Edge) (region : Finset Cluster) (edge : Edge) :
    target.ForbiddenClause2Within (iso.mapEdges F)
        (region.map iso.vertexEquiv.toEmbedding) (iso.edgeOrderIso edge) ↔
      source.ForbiddenClause2Within F region edge := by
  constructor
  · rintro ⟨root, leader, q, q', first, firstMem, second, secondMem,
      firstLayer, secondLayer, gap, joins⟩
    obtain ⟨originalRoot, rfl⟩ := iso.rootOrderIso.surjective root
    obtain ⟨originalFirst, rfl⟩ := iso.vertexEquiv.surjective first
    obtain ⟨originalSecond, rfl⟩ := iso.vertexEquiv.surjective second
    exact ⟨originalRoot, (iso.isComponentLeader_iff F originalRoot).mp leader, q, q',
      originalFirst, (iso.mem_mappedRegion_iff region originalFirst).mp firstMem,
      originalSecond, (iso.mem_mappedRegion_iff region originalSecond).mp secondMem,
      (iso.mem_rootLayerVertices_iff F originalRoot q originalFirst).mp firstLayer,
      (iso.mem_rootLayerVertices_iff F originalRoot q' originalSecond).mp secondLayer,
      gap, (iso.edgeJoins_iff edge originalFirst originalSecond).mp joins⟩
  · rintro ⟨root, leader, q, q', first, firstMem, second, secondMem,
      firstLayer, secondLayer, gap, joins⟩
    exact ⟨iso.rootOrderIso root, (iso.isComponentLeader_iff F root).mpr leader, q, q',
      iso.vertexEquiv first, (iso.mem_mappedRegion_iff region first).mpr firstMem,
      iso.vertexEquiv second, (iso.mem_mappedRegion_iff region second).mpr secondMem,
      (iso.mem_rootLayerVertices_iff F root q first).mpr firstLayer,
      (iso.mem_rootLayerVertices_iff F root q' second).mpr secondLayer,
      gap, (iso.edgeJoins_iff edge first second).mpr joins⟩

/-- Clause (3) compares the original strict edge order and the unique
selected predecessor edge. All target competitors are covered explicitly. -/
theorem forbiddenClause3Within_iff (iso : CarrierIso source target)
    (F : Finset Edge) (region : Finset Cluster) (edge : Edge) :
    target.ForbiddenClause3Within (iso.mapEdges F)
        (region.map iso.vertexEquiv.toEmbedding) (iso.edgeOrderIso edge) ↔
      source.ForbiddenClause3Within F region edge := by
  constructor
  · rintro ⟨root, leader, q, Q, Qmem, K, Kmem, Qlayer, Klayer,
      notMem, joins, selected, selectedMem, selectedJoins, unique, order⟩
    obtain ⟨originalRoot, rfl⟩ := iso.rootOrderIso.surjective root
    obtain ⟨originalQ, rfl⟩ := iso.vertexEquiv.surjective Q
    obtain ⟨originalK, rfl⟩ := iso.vertexEquiv.surjective K
    obtain ⟨originalSelected, rfl⟩ := iso.edgeOrderIso.surjective selected
    refine ⟨originalRoot, (iso.isComponentLeader_iff F originalRoot).mp leader, q,
      originalQ, (iso.mem_mappedRegion_iff region originalQ).mp Qmem,
      originalK, (iso.mem_mappedRegion_iff region originalK).mp Kmem,
      (iso.mem_rootLayerVertices_iff F originalRoot q originalQ).mp Qlayer,
      (iso.mem_rootLayerVertices_iff F originalRoot (q + 1) originalK).mp Klayer,
      fun member => notMem ((iso.mem_mapEdges_iff F edge).mpr member),
      (iso.edgeJoins_iff edge originalQ originalK).mp joins,
      originalSelected, (iso.mem_mapEdges_iff F originalSelected).mp selectedMem,
      (iso.joinsLayerToCluster_iff F originalRoot q originalSelected originalK).mp
        selectedJoins, ?_, iso.edgeOrderIso.lt_iff_lt.mp order⟩
    intro other otherMem otherJoins
    apply iso.edgeOrderIso.injective
    exact unique (iso.edgeOrderIso other)
      ((iso.mem_mapEdges_iff F other).mpr otherMem)
      ((iso.joinsLayerToCluster_iff F originalRoot q other originalK).mpr otherJoins)
  · rintro ⟨root, leader, q, Q, Qmem, K, Kmem, Qlayer, Klayer,
      notMem, joins, selected, selectedMem, selectedJoins, unique, order⟩
    refine ⟨iso.rootOrderIso root, (iso.isComponentLeader_iff F root).mpr leader, q,
      iso.vertexEquiv Q, (iso.mem_mappedRegion_iff region Q).mpr Qmem,
      iso.vertexEquiv K, (iso.mem_mappedRegion_iff region K).mpr Kmem,
      (iso.mem_rootLayerVertices_iff F root q Q).mpr Qlayer,
      (iso.mem_rootLayerVertices_iff F root (q + 1) K).mpr Klayer,
      fun member => notMem ((iso.mem_mapEdges_iff F edge).mp member),
      (iso.edgeJoins_iff edge Q K).mpr joins,
      iso.edgeOrderIso selected, (iso.mem_mapEdges_iff F selected).mpr selectedMem,
      (iso.joinsLayerToCluster_iff F root q selected K).mpr selectedJoins,
      ?_, iso.edgeOrderIso.lt_iff_lt.mpr order⟩
    intro other otherMem otherJoins
    obtain ⟨originalOther, rfl⟩ := iso.edgeOrderIso.surjective other
    exact congrArg iso.edgeOrderIso
      (unique originalOther ((iso.mem_mapEdges_iff F originalOther).mp otherMem)
        ((iso.joinsLayerToCluster_iff F root q originalOther K).mp otherJoins))

/-- Clause (4) retains the actual rooted endpoint and tests the other
endpoint against every original and target root, without collapsing owners. -/
theorem forbiddenClause4_iff (iso : CarrierIso source target)
    (F : Finset Edge) (edge : Edge) :
    target.ForbiddenClause4 (iso.mapEdges F) (iso.edgeOrderIso edge) ↔
      source.ForbiddenClause4 F edge := by
  constructor
  · rintro ⟨root, inside, insideMem, outside, noRoot, joins⟩
    obtain ⟨originalRoot, rfl⟩ := iso.rootOrderIso.surjective root
    obtain ⟨originalInside, rfl⟩ := iso.vertexEquiv.surjective inside
    obtain ⟨originalOutside, rfl⟩ := iso.vertexEquiv.surjective outside
    refine ⟨originalRoot, originalInside,
      (iso.mem_rootComponentVertices_iff F originalRoot originalInside).mp insideMem,
      originalOutside, ?_,
      (iso.edgeJoins_iff edge originalInside originalOutside).mp joins⟩
    intro otherRoot member
    exact noRoot (iso.rootOrderIso otherRoot)
      ((iso.mem_rootComponentVertices_iff F otherRoot originalOutside).mpr member)
  · rintro ⟨root, inside, insideMem, outside, noRoot, joins⟩
    refine ⟨iso.rootOrderIso root, iso.vertexEquiv inside,
      (iso.mem_rootComponentVertices_iff F root inside).mpr insideMem,
      iso.vertexEquiv outside, ?_, (iso.edgeJoins_iff edge inside outside).mpr joins⟩
    intro otherRoot member
    obtain ⟨originalRoot, rfl⟩ := iso.rootOrderIso.surjective otherRoot
    exact noRoot originalRoot
      ((iso.mem_rootComponentVertices_iff F originalRoot outside).mp member)

end Boltzmann.Combinatorics.RootedTruncatedPenroseData.CarrierIso
