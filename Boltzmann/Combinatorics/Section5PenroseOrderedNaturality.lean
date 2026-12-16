module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseAllowed

/-!
# Ordered naturality of the literal rooted Penrose construction

Source: arXiv:2408.07818v3, printed pages 43 and 46--47. The graph, root
order, and possible-overlap order are retained. This is not naturality under
an arbitrary molecule-data isomorphism: order preservation is essential.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics
namespace RootedTruncatedPenroseData

noncomputable section

variable {C E R C' E' R' : Type}
  [Fintype C] [Fintype E] [Fintype R]
  [Fintype C'] [Fintype E'] [Fintype R']
  [LinearOrder E] [LinearOrder R]
  [LinearOrder E'] [LinearOrder R']

/-- An isomorphism of the exact ordered graph data used in the paper's
selection. It preserves literal parallel-edge identities, not just the
underlying simple graph. -/
structure OrderedIso
    (source : RootedTruncatedPenroseData C E R)
    (target : RootedTruncatedPenroseData C' E' R') where
  clusterEquiv : C ≃ C'
  edgeOrderIso : E ≃o E'
  rootOrderIso : R ≃o R'
  connects_iff : ∀ edge first second,
    target.clusterGraph.Connects (edgeOrderIso edge)
        (clusterEquiv first) (clusterEquiv second) ↔
      source.clusterGraph.Connects edge first second
  rootCluster_map : ∀ root,
    target.rootCluster (rootOrderIso root) = clusterEquiv (source.rootCluster root)

namespace OrderedIso

variable {source : RootedTruncatedPenroseData C E R}
  {target : RootedTruncatedPenroseData C' E' R'}

/-- The same correspondence read backwards. -/
def symm (iso : OrderedIso source target) : OrderedIso target source where
  clusterEquiv := iso.clusterEquiv.symm
  edgeOrderIso := iso.edgeOrderIso.symm
  rootOrderIso := iso.rootOrderIso.symm
  connects_iff edge first second := by
    simpa using (iso.connects_iff (iso.edgeOrderIso.symm edge)
      (iso.clusterEquiv.symm first) (iso.clusterEquiv.symm second)).symm
  rootCluster_map root := by
    apply iso.clusterEquiv.injective
    simpa using (iso.rootCluster_map (iso.rootOrderIso.symm root)).symm

/-- The literal mapped possible-overlap set. -/
def mapEdges (iso : OrderedIso source target) (G : Finset E) : Finset E' :=
  G.map iso.edgeOrderIso.toEquiv.toEmbedding

@[simp]
theorem mem_mapEdges (iso : OrderedIso source target) (G : Finset E) (edge : E) :
    iso.edgeOrderIso edge ∈ iso.mapEdges G ↔ edge ∈ G := by
  simp [mapEdges]

/-- The auxiliary simple graphs are isomorphic on the SAME mapped edge
set, hence preserve the distances actually read by the selection. -/
def simpleGraphIso (iso : OrderedIso source target) (G : Finset E) :
    (source.graphAt G).simpleGraph ≃g (target.graphAt (iso.mapEdges G)).simpleGraph where
  toEquiv := iso.clusterEquiv
  map_rel_iff' := by
    intro first second
    simp only [FiniteUndirectedMultigraph.simpleGraph_adj,
      ne_eq, iso.clusterEquiv.injective.eq_iff]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨⟨edge, edgeMem⟩, connects⟩
      rcases Finset.mem_map.mp edgeMem with ⟨original, originalMem, rfl⟩
      exact ⟨⟨original, originalMem⟩, (iso.connects_iff original first second).mp connects⟩
    · rintro ⟨⟨edge, edgeMem⟩, connects⟩
      exact ⟨⟨iso.edgeOrderIso edge, (iso.mem_mapEdges G edge).mpr edgeMem⟩,
        (iso.connects_iff edge first second).mpr connects⟩

@[simp]
theorem sameComponentAt_iff (iso : OrderedIso source target) (G : Finset E)
    (first second : C) :
    target.SameComponentAt (iso.mapEdges G)
        (iso.clusterEquiv first) (iso.clusterEquiv second) ↔
      source.SameComponentAt G first second := by
  rw [SameComponentAt, SameComponentAt,
    ← FiniteUndirectedMultigraph.simpleGraph_reachable_iff,
    ← FiniteUndirectedMultigraph.simpleGraph_reachable_iff]
  exact (iso.simpleGraphIso G).reachable_iff

private theorem graphIso_dist {V W : Type} {A : SimpleGraph V} {B : SimpleGraph W}
    (iso : A ≃g B) (first second : V) :
    B.dist (iso first) (iso second) = A.dist first second := by
  by_cases reachable : A.Reachable first second
  · have targetReachable : B.Reachable (iso first) (iso second) :=
      reachable.map iso.toHom
    apply Nat.le_antisymm
    · obtain ⟨walk, length⟩ := reachable.exists_walk_length_eq_dist
      calc
        B.dist (iso first) (iso second) ≤ (walk.map iso.toHom).length :=
          SimpleGraph.dist_le _
        _ = A.dist first second := by simpa using length
    · obtain ⟨walk, length⟩ := targetReachable.exists_walk_length_eq_dist
      have bound := SimpleGraph.dist_le (walk.map iso.symm.toHom)
      simp only [SimpleGraph.Walk.length_map] at bound
      change A.dist (iso.symm (iso first)) (iso.symm (iso second)) ≤ walk.length at bound
      simpa only [RelIso.symm_apply_apply, length] using bound
  · rw [SimpleGraph.dist_eq_zero_of_not_reachable reachable,
      SimpleGraph.dist_eq_zero_of_not_reachable]
    exact fun h => reachable (iso.reachable_iff.mp h)

@[simp]
theorem rootDistance_eq (iso : OrderedIso source target) (G : Finset E)
    (root : R) (cluster : C) :
    target.rootDistance (iso.mapEdges G) (iso.rootOrderIso root) (iso.clusterEquiv cluster) =
      source.rootDistance G root cluster := by
  unfold rootDistance
  rw [iso.rootCluster_map]
  exact graphIso_dist (iso.simpleGraphIso G) _ _

@[simp]
theorem mem_rootComponentVertices (iso : OrderedIso source target) (G : Finset E)
    (root : R) (cluster : C) :
    iso.clusterEquiv cluster ∈
        target.rootComponentVertices (iso.mapEdges G) (iso.rootOrderIso root) ↔
      cluster ∈ source.rootComponentVertices G root := by
  simp only [mem_rootComponentVertices_iff, iso.rootCluster_map, iso.sameComponentAt_iff]

/-- Component cardinality is unchanged, so the original capacity is used
on both sides. -/
theorem rootComponent_card (iso : OrderedIso source target) (G : Finset E) (root : R) :
    (target.rootComponentVertices (iso.mapEdges G) (iso.rootOrderIso root)).card =
      (source.rootComponentVertices G root).card := by
  classical
  have mapped : target.rootComponentVertices (iso.mapEdges G) (iso.rootOrderIso root) =
      (source.rootComponentVertices G root).map iso.clusterEquiv.toEmbedding := by
    ext cluster
    obtain ⟨cluster, rfl⟩ := iso.clusterEquiv.surjective cluster
    simp only [iso.mem_rootComponentVertices, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  rw [mapped, Finset.card_map]

@[simp]
theorem isParentCandidate_iff (iso : OrderedIso source target) (G : Finset E)
    (root : R) (cluster : C) (edge : E) :
    target.IsParentCandidate (iso.mapEdges G) (iso.rootOrderIso root)
        (iso.clusterEquiv cluster) (iso.edgeOrderIso edge) ↔
      source.IsParentCandidate G root cluster edge := by
  unfold IsParentCandidate
  rw [iso.mem_mapEdges]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨predecessor, connects, distance⟩
    obtain ⟨predecessor, rfl⟩ := iso.clusterEquiv.surjective predecessor
    exact ⟨predecessor, (iso.connects_iff edge predecessor cluster).mp connects,
      by simpa only [iso.rootDistance_eq] using distance⟩
  · rintro ⟨predecessor, connects, distance⟩
    exact ⟨iso.clusterEquiv predecessor,
      (iso.connects_iff edge predecessor cluster).mpr connects,
      by simpa only [iso.rootDistance_eq] using distance⟩

@[simp]
theorem isChosenParentEdge_iff (iso : OrderedIso source target) (G : Finset E)
    (root : R) (cluster : C) (edge : E) :
    target.IsChosenParentEdge (iso.mapEdges G) (iso.rootOrderIso root)
        (iso.clusterEquiv cluster) (iso.edgeOrderIso edge) ↔
      source.IsChosenParentEdge G root cluster edge := by
  unfold IsChosenParentEdge
  rw [iso.isParentCandidate_iff]
  apply and_congr_right
  intro _
  constructor
  · intro minimal other candidate
    exact iso.edgeOrderIso.le_iff_le.mp
      (minimal (iso.edgeOrderIso other) ((iso.isParentCandidate_iff G root cluster other).mpr candidate))
  · intro minimal other candidate
    obtain ⟨other, rfl⟩ := iso.edgeOrderIso.surjective other
    exact iso.edgeOrderIso.le_iff_le.mpr
      (minimal other ((iso.isParentCandidate_iff G root cluster other).mp candidate))

@[simp]
theorem discoveryPrecedes_iff (iso : OrderedIso source target) (G : Finset E)
    (root : R) (first second : C) :
    target.DiscoveryPrecedes (iso.mapEdges G) (iso.rootOrderIso root)
        (iso.clusterEquiv first) (iso.clusterEquiv second) ↔
      source.DiscoveryPrecedes G root first second := by
  unfold DiscoveryPrecedes
  simp only [iso.rootDistance_eq]
  apply or_congr_right
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨firstEdge, secondEdge, firstParent, secondParent, before⟩
    obtain ⟨firstEdge, rfl⟩ := iso.edgeOrderIso.surjective firstEdge
    obtain ⟨secondEdge, rfl⟩ := iso.edgeOrderIso.surjective secondEdge
    exact ⟨firstEdge, secondEdge,
      (iso.isChosenParentEdge_iff G root first firstEdge).mp firstParent,
      (iso.isChosenParentEdge_iff G root second secondEdge).mp secondParent,
      iso.edgeOrderIso.lt_iff_lt.mp before⟩
  · rintro ⟨firstEdge, secondEdge, firstParent, secondParent, before⟩
    exact ⟨iso.edgeOrderIso firstEdge, iso.edgeOrderIso secondEdge,
      (iso.isChosenParentEdge_iff G root first firstEdge).mpr firstParent,
      (iso.isChosenParentEdge_iff G root second secondEdge).mpr secondParent,
      iso.edgeOrderIso.lt_iff_lt.mpr before⟩

variable [DecidableEq C] [DecidableEq C']

/-- The actual discovery rank, rather than an arbitrary compatible order,
is preserved by the ordered graph isomorphism. -/
theorem discoveryIndex_eq (iso : OrderedIso source target) (G : Finset E)
    (root : R) (cluster : C) :
    target.discoveryIndex (iso.mapEdges G) (iso.rootOrderIso root) (iso.clusterEquiv cluster) =
      source.discoveryIndex G root cluster := by
  classical
  unfold discoveryIndex
  have mapped :
      ((target.rootComponentVertices (iso.mapEdges G) (iso.rootOrderIso root)).erase
          (target.rootCluster (iso.rootOrderIso root))).filter
        (fun earlier => target.DiscoveryPrecedes (iso.mapEdges G)
          (iso.rootOrderIso root) earlier (iso.clusterEquiv cluster)) =
      (((source.rootComponentVertices G root).erase (source.rootCluster root)).filter
        (fun earlier => source.DiscoveryPrecedes G root earlier cluster)).map
        iso.clusterEquiv.toEmbedding := by
    ext earlier
    obtain ⟨earlier, rfl⟩ := iso.clusterEquiv.surjective earlier
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_map_equiv,
      iso.mem_rootComponentVertices, iso.discoveryPrecedes_iff,
      iso.rootCluster_map, ne_eq, iso.clusterEquiv.injective.eq_iff, Equiv.symm_apply_apply]
  rw [mapped, Finset.card_map]

@[simp]
theorem mem_truncatedRootComponentVertices (iso : OrderedIso source target)
    (Lambda : ℕ) (G : Finset E) (root : R) (cluster : C) :
    iso.clusterEquiv cluster ∈
        target.truncatedRootComponentVertices Lambda (iso.mapEdges G) (iso.rootOrderIso root) ↔
      cluster ∈ source.truncatedRootComponentVertices Lambda G root := by
  classical
  simp only [truncatedRootComponentVertices, Finset.mem_insert,
    Finset.mem_filter, Finset.mem_erase, iso.rootCluster_map,
    iso.clusterEquiv.injective.eq_iff, ne_eq,
    iso.mem_rootComponentVertices, iso.discoveryIndex_eq]

omit [DecidableEq C] [DecidableEq C'] in
@[simp]
theorem isComponentLeader_iff (iso : OrderedIso source target)
    (G : Finset E) (root : R) :
    target.IsComponentLeader (iso.mapEdges G) (iso.rootOrderIso root) ↔
      source.IsComponentLeader G root := by
  unfold IsComponentLeader
  constructor
  · intro leader earlier before same
    apply leader (iso.rootOrderIso earlier) (iso.rootOrderIso.lt_iff_lt.mpr before)
    simpa only [iso.rootCluster_map, iso.sameComponentAt_iff] using same
  · intro leader earlier before same
    obtain ⟨earlier, rfl⟩ := iso.rootOrderIso.surjective earlier
    apply leader earlier (iso.rootOrderIso.lt_iff_lt.mp before)
    simpa only [iso.rootCluster_map, iso.sameComponentAt_iff] using same

omit [DecidableEq C] [DecidableEq C'] in
@[simp]
theorem isOversizedLeader_iff (iso : OrderedIso source target)
    (Lambda : ℕ) (G : Finset E) (root : R) :
    target.IsOversizedLeader Lambda (iso.mapEdges G) (iso.rootOrderIso root) ↔
      source.IsOversizedLeader Lambda G root := by
  simp only [IsOversizedLeader, iso.isComponentLeader_iff, iso.rootComponent_card]

omit [DecidableEq C] [DecidableEq C'] in
private theorem no_earlier_oversized_iff (iso : OrderedIso source target)
    (Lambda : ℕ) (G : Finset E) (root : R) :
    (∀ earlier : R', earlier < iso.rootOrderIso root →
      ¬ target.IsOversizedLeader Lambda (iso.mapEdges G) earlier) ↔
    (∀ earlier : R, earlier < root → ¬ source.IsOversizedLeader Lambda G earlier) := by
  constructor
  · intro none earlier before oversized
    exact none (iso.rootOrderIso earlier) (iso.rootOrderIso.lt_iff_lt.mpr before)
      ((iso.isOversizedLeader_iff Lambda G earlier).mpr oversized)
  · intro none earlier before oversized
    obtain ⟨earlier, rfl⟩ := iso.rootOrderIso.surjective earlier
    exact none earlier (iso.rootOrderIso.lt_iff_lt.mp before)
      ((iso.isOversizedLeader_iff Lambda G earlier).mp oversized)

omit [DecidableEq C] [DecidableEq C'] in
@[simp]
theorem isActiveFullLeader_iff (iso : OrderedIso source target)
    (Lambda : ℕ) (G : Finset E) (root : R) :
    target.IsActiveFullLeader Lambda (iso.mapEdges G) (iso.rootOrderIso root) ↔
      source.IsActiveFullLeader Lambda G root := by
  simp only [IsActiveFullLeader, iso.isComponentLeader_iff, iso.rootComponent_card,
    iso.no_earlier_oversized_iff]

omit [DecidableEq C] [DecidableEq C'] in
@[simp]
theorem isFirstOversizedLeader_iff (iso : OrderedIso source target)
    (Lambda : ℕ) (G : Finset E) (root : R) :
    target.IsFirstOversizedLeader Lambda (iso.mapEdges G) (iso.rootOrderIso root) ↔
      source.IsFirstOversizedLeader Lambda G root := by
  simp only [IsFirstOversizedLeader, iso.isOversizedLeader_iff,
    iso.no_earlier_oversized_iff]

@[simp]
theorem selectedByRoot_iff (iso : OrderedIso source target)
    (Lambda : ℕ) (G : Finset E) (root : R) (cluster : C) :
    target.SelectedByRoot Lambda (iso.mapEdges G) (iso.rootOrderIso root)
        (iso.clusterEquiv cluster) ↔
      source.SelectedByRoot Lambda G root cluster := by
  simp only [SelectedByRoot, iso.isActiveFullLeader_iff, iso.mem_rootComponentVertices,
    iso.isFirstOversizedLeader_iff, iso.mem_truncatedRootComponentVertices]

/-- The literal paper selection commutes with an ordered graph
isomorphism, with the original capacity unchanged in both regimes. -/
theorem selection_map (iso : OrderedIso source target) (Lambda : ℕ) (G : Finset E) :
    target.selection Lambda (iso.mapEdges G) = iso.mapEdges (source.selection Lambda G) := by
  classical
  ext edge
  obtain ⟨edge, rfl⟩ := iso.edgeOrderIso.surjective edge
  rw [iso.mem_mapEdges, mem_selection_iff, mem_selection_iff]
  rw [iso.mem_mapEdges]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨root, cluster, different, selected, parent⟩
    obtain ⟨root, rfl⟩ := iso.rootOrderIso.surjective root
    obtain ⟨cluster, rfl⟩ := iso.clusterEquiv.surjective cluster
    exact ⟨root, cluster, by simpa only [iso.rootCluster_map,
        ne_eq, iso.clusterEquiv.injective.eq_iff] using different,
      (iso.selectedByRoot_iff Lambda G root cluster).mp selected,
      (iso.isChosenParentEdge_iff G root cluster edge).mp parent⟩
  · rintro ⟨root, cluster, different, selected, parent⟩
    exact ⟨iso.rootOrderIso root, iso.clusterEquiv cluster,
      by simpa only [iso.rootCluster_map, ne_eq, iso.clusterEquiv.injective.eq_iff] using different,
      (iso.selectedByRoot_iff Lambda G root cluster).mpr selected,
      (iso.isChosenParentEdge_iff G root cluster edge).mpr parent⟩

end OrderedIso

/-- The literal allowed set can be recovered from the single-edge fibers
of the proved equation (5.20). No forbidden-set invariance is assumed. -/
theorem allowed_mem_iff_selection_insert
    [DecidableEq C] [DecidableEq E] (data : RootedTruncatedPenroseData C E R)
    (Lambda : ℕ) (ambient : Finset E) (two : 2 ≤ Lambda)
    (F : data.SelectionForest Lambda ambient) (edge : E) :
    edge ∈ penroseAllowedSet ambient F.1
        (data.forbiddenSet ambient (data.selectionForestRegime Lambda ambient two F)) ↔
      edge ∈ ambient ∧ edge ∉ F.1 ∧ data.selection Lambda (insert edge F.1) = F.1 := by
  classical
  by_cases member : edge ∈ ambient
  · let certificate : RootedTruncatedPenroseCertificate data Lambda := ⟨two⟩
    have within : insert edge F.1 ⊆ ambient :=
      Finset.insert_subset member (certificate.selected_subset F)
    have fiber := data.equation520_selectionForestRegime Lambda ambient two
      (insert edge F.1) (Finset.mem_powerset.mpr within) F
    have disjoint : Disjoint
        (data.forbiddenSet ambient (data.selectionForestRegime Lambda ambient two F)) F.1 :=
      (certificate.selected_disjoint_forbidden F).symm
    have insertion : data.selection Lambda (insert edge F.1) = F.1 ↔
        edge ∉ data.forbiddenSet ambient (data.selectionForestRegime Lambda ambient two F) := by
      simpa only [Finset.subset_insert, true_and, Finset.disjoint_insert_right,
        disjoint, and_true] using fiber
    simp only [penroseAllowedSet, Finset.mem_sdiff, Finset.mem_union,
      not_or, member, true_and, insertion]
  · simp only [penroseAllowedSet, Finset.mem_sdiff, member, false_and]

namespace OrderedIso

variable {source : RootedTruncatedPenroseData C E R}
  {target : RootedTruncatedPenroseData C' E' R'}
  [DecidableEq C] [DecidableEq C'] [DecidableEq E] [DecidableEq E']

omit [DecidableEq C] [DecidableEq C'] [DecidableEq E] [DecidableEq E'] in
/-- Mapping literal edge sets is injective. -/
theorem mapEdges_injective (iso : OrderedIso source target) :
    Function.Injective iso.mapEdges := by
  intro first second equal
  ext edge
  have membership : iso.edgeOrderIso edge ∈ iso.mapEdges first ↔
      iso.edgeOrderIso edge ∈ iso.mapEdges second := by rw [equal]
  simpa only [iso.mem_mapEdges] using membership

/-- A genuine selection-range witness is mapped by the actual selection
algorithm, not postulated for the target. -/
def mapSelectionForest (iso : OrderedIso source target) (Lambda : ℕ) (ambient : Finset E)
    (F : source.SelectionForest Lambda ambient) :
    target.SelectionForest Lambda (iso.mapEdges ambient) := by
  classical
  refine ⟨iso.mapEdges F.1, ?_⟩
  rcases Finset.mem_image.mp F.2 with ⟨G, Gmem, selected⟩
  apply Finset.mem_image.mpr
  refine ⟨iso.mapEdges G, Finset.mem_powerset.mpr ?_, ?_⟩
  · intro edge edgeMem
    obtain ⟨edge, rfl⟩ := iso.edgeOrderIso.surjective edge
    exact (iso.mem_mapEdges ambient edge).mpr
      ((Finset.mem_powerset.mp Gmem) ((iso.mem_mapEdges G edge).mp edgeMem))
  · rw [iso.selection_map, selected]

/-- Covariance of the exact allowed set follows from the actual selection
and its proved fibers in both the regular and truncated regimes. -/
theorem allowed_mem_iff (iso : OrderedIso source target)
    (Lambda : ℕ) (ambient : Finset E) (two : 2 ≤ Lambda)
    (F : source.SelectionForest Lambda ambient) (edge : E) :
    iso.edgeOrderIso edge ∈
        penroseAllowedSet (iso.mapEdges ambient) (iso.mapEdges F.1)
          (target.forbiddenSet (iso.mapEdges ambient)
            (target.selectionForestRegime Lambda (iso.mapEdges ambient) two
              (iso.mapSelectionForest Lambda ambient F))) ↔
      edge ∈ penroseAllowedSet ambient F.1
        (source.forbiddenSet ambient (source.selectionForestRegime Lambda ambient two F)) := by
  classical
  change iso.edgeOrderIso edge ∈
      penroseAllowedSet (iso.mapEdges ambient) (iso.mapSelectionForest Lambda ambient F).1
        (target.forbiddenSet (iso.mapEdges ambient)
          (target.selectionForestRegime Lambda (iso.mapEdges ambient) two
            (iso.mapSelectionForest Lambda ambient F))) ↔ _
  rw [allowed_mem_iff_selection_insert target Lambda (iso.mapEdges ambient) two
      (iso.mapSelectionForest Lambda ambient F),
    allowed_mem_iff_selection_insert source Lambda ambient two F]
  change (iso.edgeOrderIso edge ∈ iso.mapEdges ambient ∧
    iso.edgeOrderIso edge ∉ iso.mapEdges F.1 ∧
    target.selection Lambda (insert (iso.edgeOrderIso edge) (iso.mapEdges F.1)) =
      iso.mapEdges F.1) ↔ _
  have inserted : insert (iso.edgeOrderIso edge) (iso.mapEdges F.1) =
      iso.mapEdges (insert edge F.1) := by simp [mapEdges]
  rw [inserted, iso.selection_map]
  simp only [iso.mem_mapEdges, iso.mapEdges_injective.eq_iff]

omit [DecidableEq E] [DecidableEq E'] in
@[simp]
theorem mem_rootedComponentUnion (iso : OrderedIso source target)
    (F : Finset E) (cluster : C) :
    iso.clusterEquiv cluster ∈ target.rootedComponentUnion (iso.mapEdges F) ↔
      cluster ∈ source.rootedComponentUnion F := by
  classical
  simp only [rootedComponentUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨root, member⟩
    obtain ⟨root, rfl⟩ := iso.rootOrderIso.surjective root
    exact ⟨root, (iso.mem_rootComponentVertices F root cluster).mp member⟩
  · rintro ⟨root, member⟩
    exact ⟨iso.rootOrderIso root, (iso.mem_rootComponentVertices F root cluster).mpr member⟩

omit [DecidableEq E] [DecidableEq E'] in
@[simp]
theorem mem_discardedClusters (iso : OrderedIso source target)
    (F : Finset E) (cluster : C) :
    iso.clusterEquiv cluster ∈ target.discardedClusters (iso.mapEdges F) ↔
      cluster ∈ source.discardedClusters F := by
  simp only [mem_discardedClusters_iff, iso.mem_rootedComponentUnion]

omit [DecidableEq E] [DecidableEq E'] in
/-- Discarded-component internal edges keep their literal identities under
the same ordered graph isomorphism. -/
theorem mem_discardedInternalEdges (iso : OrderedIso source target)
    (ambient F : Finset E) (edge : E) :
    iso.edgeOrderIso edge ∈
        target.discardedInternalEdges (iso.mapEdges ambient) (iso.mapEdges F) ↔
      edge ∈ source.discardedInternalEdges ambient F := by
  rw [mem_discardedInternalEdges_iff, mem_discardedInternalEdges_iff, iso.mem_mapEdges]
  apply and_congr_right
  intro _
  unfold EdgeInternalTo EdgeJoins
  constructor
  · rintro ⟨first, firstMem, second, secondMem, connects⟩
    obtain ⟨first, rfl⟩ := iso.clusterEquiv.surjective first
    obtain ⟨second, rfl⟩ := iso.clusterEquiv.surjective second
    exact ⟨first, (iso.mem_discardedClusters F first).mp firstMem,
      second, (iso.mem_discardedClusters F second).mp secondMem,
      (iso.connects_iff edge first second).mp connects⟩
  · rintro ⟨first, firstMem, second, secondMem, connects⟩
    exact ⟨iso.clusterEquiv first, (iso.mem_discardedClusters F first).mpr firstMem,
      iso.clusterEquiv second, (iso.mem_discardedClusters F second).mpr secondMem,
      (iso.connects_iff edge first second).mpr connects⟩

/-- The exact residual allowed set `AL'(F)` is natural. The statement
retains its original forbidden regime and discarded-component carrier. -/
theorem allowedPrime_mem_iff (iso : OrderedIso source target)
    (Lambda : ℕ) (ambient : Finset E) (two : 2 ≤ Lambda)
    (F : source.SelectionForest Lambda ambient) (edge : E) :
    iso.edgeOrderIso edge ∈
        penroseAllowedPrime (iso.mapEdges ambient) (iso.mapEdges F.1)
          (target.forbiddenSet (iso.mapEdges ambient)
            (target.selectionForestRegime Lambda (iso.mapEdges ambient) two
              (iso.mapSelectionForest Lambda ambient F)))
          (target.discardedInternalEdges (iso.mapEdges ambient) (iso.mapEdges F.1)) ↔
      edge ∈ penroseAllowedPrime ambient F.1
        (source.forbiddenSet ambient (source.selectionForestRegime Lambda ambient two F))
        (source.discardedInternalEdges ambient F.1) := by
  simp only [penroseAllowedPrime, Finset.mem_sdiff,
    iso.allowed_mem_iff, iso.mem_discardedInternalEdges]

/-- A target selected forest may be given by its original representative;
only literal equality of the mapped edge set is required. -/
theorem allowed_mem_iff_of_forest_eq (iso : OrderedIso source target)
    (Lambda : ℕ) (ambient : Finset E) (targetAmbient : Finset E') (two : 2 ≤ Lambda)
    (F : source.SelectionForest Lambda ambient)
    (targetF : target.SelectionForest Lambda targetAmbient)
    (ambient_eq : iso.mapEdges ambient = targetAmbient)
    (forest_eq : iso.mapEdges F.1 = targetF.1) (edge : E) :
    iso.edgeOrderIso edge ∈ penroseAllowedSet targetAmbient targetF.1
        (target.forbiddenSet targetAmbient
          (target.selectionForestRegime Lambda targetAmbient two targetF)) ↔
      edge ∈ penroseAllowedSet ambient F.1
        (source.forbiddenSet ambient (source.selectionForestRegime Lambda ambient two F)) := by
  subst targetAmbient
  have forest : iso.mapSelectionForest Lambda ambient F = targetF := Subtype.ext forest_eq
  subst targetF
  exact iso.allowed_mem_iff Lambda ambient two F edge

theorem allowedPrime_mem_iff_of_forest_eq (iso : OrderedIso source target)
    (Lambda : ℕ) (ambient : Finset E) (targetAmbient : Finset E') (two : 2 ≤ Lambda)
    (F : source.SelectionForest Lambda ambient)
    (targetF : target.SelectionForest Lambda targetAmbient)
    (ambient_eq : iso.mapEdges ambient = targetAmbient)
    (forest_eq : iso.mapEdges F.1 = targetF.1) (edge : E) :
    iso.edgeOrderIso edge ∈ penroseAllowedPrime targetAmbient targetF.1
        (target.forbiddenSet targetAmbient
          (target.selectionForestRegime Lambda targetAmbient two targetF))
        (target.discardedInternalEdges targetAmbient targetF.1) ↔
      edge ∈ penroseAllowedPrime ambient F.1
        (source.forbiddenSet ambient (source.selectionForestRegime Lambda ambient two F))
        (source.discardedInternalEdges ambient F.1) := by
  subst targetAmbient
  have forest : iso.mapSelectionForest Lambda ambient F = targetF := Subtype.ext forest_eq
  subst targetF
  exact iso.allowedPrime_mem_iff Lambda ambient two F edge

end OrderedIso
end
end RootedTruncatedPenroseData
end Boltzmann.Combinatorics
