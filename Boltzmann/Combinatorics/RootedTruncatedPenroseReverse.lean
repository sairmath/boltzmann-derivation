module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseFiber

/-!
# Reverse fibers of the rooted and truncated Penrose map

This file proves the reverse implication in equation (5.20).  The Case-2
argument follows the reconstruction on paper page 47: clauses (5) preserve
the previously operated components and the breadth-first choices through
the stopping component, while clause (6) prevents an outside cluster from
being discovered before the last retained cluster.
-/

@[expose] public section

namespace Boltzmann.Combinatorics

universe uCluster uEdge uRoot

namespace RootedTruncatedPenroseData

variable {Cluster : Type uCluster} {Edge : Type uEdge} {Root : Type uRoot}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [DecidableEq Edge]
  [LinearOrder Edge] [LinearOrder Root]

noncomputable section

omit [DecidableEq Edge] in
/-- Disjointness from the finite forbidden set excludes its predicate on
every edge of the ambient preimage. -/
theorem not_isForbidden_case2_of_mem_of_disjoint
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E G : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime data Lambda F)
    (hGE : G ⊆ E)
    (hdisjoint : Disjoint (data.forbiddenSet E regime) G)
    {edge : Edge} (hedgeG : edge ∈ G) :
    ¬ data.IsForbidden regime edge := by
  intro hforbidden
  rw [Finset.disjoint_left] at hdisjoint
  exact hdisjoint
    ((data.mem_forbiddenSet_iff E regime edge).mpr
      ⟨hGE hedgeG, hforbidden⟩)
    hedgeG

omit [Fintype Cluster] [DecidableEq Cluster] [DecidableEq Edge]
    [LinearOrder Edge] [LinearOrder Root] in
/-- A natural-valued potential that rises by at most one across every edge
is bounded by the length of any walk. -/
theorem potential_le_add_walkLength
    {graph : SimpleGraph Cluster} (potential : Cluster → ℕ)
    (hstep : ∀ {first second : Cluster}, graph.Adj first second →
      potential second ≤ potential first + 1)
    {first second : Cluster} (walk : graph.Walk first second) :
    potential second ≤ potential first + walk.length := by
  induction walk with
  | nil => simp
  | cons hadj walk ih =>
      simp only [SimpleGraph.Walk.length_cons]
      have hlocal := hstep hadj
      omega

omit [DecidableEq Edge] in
/-- In a Case-2 boundary, truncating the displayed component again at the
same capacity changes no vertex. -/
theorem truncatedRootComponentVertices_eq_of_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F) :
    data.truncatedRootComponentVertices Lambda F boundary.r0 =
      data.rootComponentVertices F boundary.r0 := by
  apply Finset.eq_of_subset_of_card_le
  · exact data.truncatedRootComponentVertices_subset
      Lambda F boundary.r0
  · rw [data.card_truncatedRootComponentVertices
      Lambda F boundary.r0 boundary.one_le_Lambda
      boundary.component_card_eq.ge,
    boundary.component_card_eq]

omit [DecidableEq Edge] in
/-- The named last cluster is last in the complete discovery order of the
capacity-sized output component.  Hence every retained cluster lies in a
layer no higher than `q0`. -/
theorem rootDistance_le_q0_of_mem_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F)
    {cluster : Cluster}
    (hcluster : cluster ∈ data.rootComponentVertices F boundary.r0) :
    data.rootDistance F boundary.r0 cluster ≤ boundary.q0 := by
  have hlastData := (data.mem_rootLayerVertices_iff F boundary.r0
    boundary.q0 boundary.lastCluster).mp boundary.lastCluster_mem
  by_cases hroot : cluster = data.rootCluster boundary.r0
  · subst cluster
    simp [rootDistance]
  · have hcomponentEq := data.truncatedRootComponentVertices_eq_of_case2
      boundary
    have hclusterTruncated : cluster ∈
        data.truncatedRootComponentVertices Lambda F boundary.r0 := by
      rw [hcomponentEq]
      exact hcluster
    have hlastTruncated : boundary.lastCluster ∈
        data.truncatedRootComponentVertices Lambda F boundary.r0 := by
      rw [hcomponentEq]
      exact hlastData.1
    have horder := data.precedes_or_eq_lastTruncatedNonRootCluster
      Lambda F boundary.r0 boundary.two_le_Lambda
      ⟨hlastTruncated, boundary.lastCluster_ne_root,
        boundary.lastDiscoveryIndex⟩ hclusterTruncated hroot
    rcases horder with hprecedes | heq
    · rcases hprecedes with hdistance |
        ⟨hdistance, _, _, _, _, _⟩
      · omega
      · omega
    · subst cluster
      exact hlastData.2.le

/-- The page-47 Case-2 potential.  It is the `F`-distance on the stopping
component and the stopping layer `q0` everywhere else. -/
def case2Potential
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F)
    (cluster : Cluster) : ℕ :=
  if cluster ∈ data.rootComponentVertices F boundary.r0 then
    data.rootDistance F boundary.r0 cluster
  else boundary.q0

omit [DecidableEq Edge] in
/-- Clauses (5)--(6) say exactly that the Case-2 potential cannot rise by
more than one across an allowed preimage edge. -/
theorem case2Potential_step
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E G : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F)
    (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {first second : Cluster}
    (hadjacent : (data.graphAt G).simpleGraph.Adj first second) :
    data.case2Potential boundary second ≤
      data.case2Potential boundary first + 1 := by
  have hadjacentData :=
    ((data.graphAt G).simpleGraph_adj first second).mp hadjacent
  rcases hadjacentData.2 with ⟨edge, hconnects⟩
  have hnotForbidden := data.not_isForbidden_case2_of_mem_of_disjoint
    E G (ForbiddenRegime.case2 boundary) hGE hdisjoint edge.2
  by_cases hfirst : first ∈
      data.rootComponentVertices F boundary.r0
  · by_cases hsecond : second ∈
        data.rootComponentVertices F boundary.r0
    · simp only [case2Potential, ite_eq_left hfirst, ite_eq_left hsecond]
      by_contra hnotLe
      have hgap : data.rootDistance F boundary.r0 first + 2 ≤
          data.rootDistance F boundary.r0 second := by omega
      have hfirstLayer : first ∈ data.rootLayerVertices F boundary.r0
          (data.rootDistance F boundary.r0 first) :=
        (data.mem_rootLayerVertices_iff F boundary.r0 _ first).mpr
          ⟨hfirst, rfl⟩
      have hsecondLayer : second ∈ data.rootLayerVertices F boundary.r0
          (data.rootDistance F boundary.r0 second) :=
        (data.mem_rootLayerVertices_iff F boundary.r0 _ second).mpr
          ⟨hsecond, rfl⟩
      apply hnotForbidden
      apply Or.inl
      apply Or.inr
      apply Or.inl
      have hfirstThrough : first ∈
          data.componentsThrough F boundary.r0 := by
        exact Finset.mem_union.mpr (Or.inr hfirst)
      have hsecondThrough : second ∈
          data.componentsThrough F boundary.r0 := by
        exact Finset.mem_union.mpr (Or.inr hsecond)
      exact ⟨boundary.r0, boundary.firstOversized.1.1,
        data.rootDistance F boundary.r0 first,
        data.rootDistance F boundary.r0 second,
        first, hfirstThrough, second, hsecondThrough,
        hfirstLayer, hsecondLayer, Or.inl hgap, hconnects⟩
    · simp only [case2Potential, ite_eq_left hfirst, ite_eq_right hsecond]
      by_contra hnotLe
      have hlower : data.rootDistance F boundary.r0 first <
          boundary.q0 - 1 := by omega
      by_cases hsecondThrough : second ∈
          data.componentsThrough F boundary.r0
      · have hnotSame : ¬ data.SameComponentAt F first second := by
          intro hsame
          exact hsecond
            (data.rootComponentVertices_closed F boundary.r0 hfirst hsame)
        apply hnotForbidden
        apply Or.inl
        apply Or.inl
        have hfirstThrough : first ∈
            data.componentsThrough F boundary.r0 := by
          exact Finset.mem_union.mpr (Or.inr hfirst)
        exact ⟨first, hfirstThrough, second, hsecondThrough,
          hnotSame, hconnects⟩
      · have hfirstLayer : first ∈ data.rootLayerVertices F
            boundary.r0 (data.rootDistance F boundary.r0 first) :=
          (data.mem_rootLayerVertices_iff F boundary.r0 _ first).mpr
            ⟨hfirst, rfl⟩
        apply hnotForbidden
        apply Or.inr
        exact ⟨second, hsecondThrough, first,
          data.clusterGraph.connects_symm hconnects,
          Or.inr (Or.inl
            ⟨data.rootDistance F boundary.r0 first,
              hlower, hfirstLayer⟩)⟩
  · by_cases hsecond : second ∈
        data.rootComponentVertices F boundary.r0
    · simp only [case2Potential, ite_eq_right hfirst, ite_eq_left hsecond]
      have hheight := data.rootDistance_le_q0_of_mem_case2
        boundary hsecond
      omega
    · simp [case2Potential, hfirst, hsecond]

omit [DecidableEq Edge] in
/-- Along the entire `G`-component of `r0`, the Case-2 potential is a lower
bound for `G`-distance from `r0`. -/
theorem case2Potential_le_rootDistance
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E G : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F)
    (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {cluster : Cluster}
    (hcomponent : data.SameComponentAt G
      (data.rootCluster boundary.r0) cluster) :
    data.case2Potential boundary cluster ≤
      data.rootDistance G boundary.r0 cluster := by
  have hreachable : (data.graphAt G).simpleGraph.Reachable
      (data.rootCluster boundary.r0) cluster :=
    ((data.graphAt G).simpleGraph_reachable_iff
      (data.rootCluster boundary.r0) cluster).mpr hcomponent
  obtain ⟨walk, hlength⟩ := hreachable.exists_walk_length_eq_dist
  have hwalk := potential_le_add_walkLength
    (data.case2Potential boundary)
    (fun {_ _} hadj ↦ data.case2Potential_step
      E G boundary hGE hdisjoint hadj) walk
  have hrootMem := data.rootCluster_mem_rootComponentVertices
    F boundary.r0
  rw [hlength] at hwalk
  simpa [case2Potential, hrootMem, rootDistance] using hwalk

omit [DecidableEq Edge] in
/-- No allowed enlargement can shorten the distance of a retained vertex in
the Case-2 stopping component. -/
theorem rootDistance_eq_of_mem_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E G : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F)
    (hFG : F ⊆ G) (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {cluster : Cluster}
    (hcluster : cluster ∈ data.rootComponentVertices F boundary.r0) :
    data.rootDistance G boundary.r0 cluster =
      data.rootDistance F boundary.r0 cluster := by
  have hsameF := (data.mem_rootComponentVertices_iff
    F boundary.r0 cluster).mp hcluster
  have hsameG := data.sameComponentAt_mono hFG hsameF
  have hlowerPotential := data.case2Potential_le_rootDistance
    E G boundary hGE hdisjoint hsameG
  have hlower : data.rootDistance F boundary.r0 cluster ≤
      data.rootDistance G boundary.r0 cluster := by
    simpa [case2Potential, hcluster] using hlowerPotential
  have hupper := data.rootDistance_anti_of_subset
    hFG boundary.r0 cluster hsameF
  exact Nat.le_antisymm hupper hlower

omit [DecidableEq Edge] in
/-- An outside cluster in the `G`-component of `r0` cannot occur below the
stopping layer. -/
theorem q0_le_rootDistance_of_not_mem_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E G : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F)
    (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {cluster : Cluster}
    (hcluster : cluster ∉ data.rootComponentVertices F boundary.r0)
    (hcomponent : data.SameComponentAt G
      (data.rootCluster boundary.r0) cluster) :
    boundary.q0 ≤ data.rootDistance G boundary.r0 cluster := by
  have hlower := data.case2Potential_le_rootDistance
    E G boundary hGE hdisjoint hcomponent
  simpa [case2Potential, hcluster] using hlower

omit [Fintype Cluster] [DecidableEq Cluster] [DecidableEq Edge]
    [LinearOrder Edge] [LinearOrder Root] in
/-- A predicate invariant across the generating relation is invariant across
its equivalence closure. -/
theorem eqvGen_predicate_iff
    {relation : Cluster → Cluster → Prop} {predicate : Cluster → Prop}
    (hrelation : ∀ {first second : Cluster}, relation first second →
      (predicate first ↔ predicate second))
    {first second : Cluster}
    (hsame : Relation.EqvGen relation first second) :
    predicate first ↔ predicate second := by
  induction hsame with
  | rel _ _ hrel => exact hrelation hrel
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihFirst ihSecond => exact ihFirst.trans ihSecond

omit [DecidableEq Edge] in
/-- Every component operated before `r0` is closed under every allowed
`G`-edge.  Clause (5.1) prevents crossing to another retained component,
and clause (6) prevents crossing outside the operated region. -/
theorem previousRootComponent_closed_under_edge_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E G : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F)
    (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {root : Root} (hroot : root < boundary.r0)
    {first second : Cluster}
    (hfirst : first ∈ data.rootComponentVertices F root)
    {edge : Edge} (hedgeG : edge ∈ G)
    (hconnects : data.EdgeJoins edge first second) :
    second ∈ data.rootComponentVertices F root := by
  have hnotForbidden := data.not_isForbidden_case2_of_mem_of_disjoint
    E G (ForbiddenRegime.case2 boundary) hGE hdisjoint hedgeG
  have hfirstBefore : first ∈ data.componentsBefore F boundary.r0 := by
    rw [componentsBefore, Finset.mem_biUnion]
    exact ⟨root, Finset.mem_filter.mpr
      ⟨Finset.mem_univ root, hroot⟩, hfirst⟩
  have hfirstThrough : first ∈ data.componentsThrough F boundary.r0 :=
    Finset.mem_union.mpr (Or.inl hfirstBefore)
  by_cases hsecondThrough : second ∈
      data.componentsThrough F boundary.r0
  · by_cases hsame : data.SameComponentAt F first second
    · exact data.rootComponentVertices_closed F root hfirst hsame
    · exact False.elim <| hnotForbidden <| Or.inl <| Or.inl
        ⟨first, hfirstThrough, second, hsecondThrough, hsame, hconnects⟩
  · exact False.elim <| hnotForbidden <| Or.inr
      ⟨second, hsecondThrough, first,
        data.clusterGraph.connects_symm hconnects, Or.inl hfirstBefore⟩

omit [DecidableEq Edge] in
/-- An operated pre-boundary component is identical in `F` and in every
allowed enlargement `G`. -/
theorem previousRootComponent_eq_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E G : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F)
    (hFG : F ⊆ G) (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {root : Root} (hroot : root < boundary.r0) :
    data.rootComponentVertices G root =
      data.rootComponentVertices F root := by
  apply Finset.Subset.antisymm
  · intro cluster hclusterG
    have hsameG := (data.mem_rootComponentVertices_iff
      G root cluster).mp hclusterG
    have hpreserves : ∀ {first second : Cluster},
        (data.graphAt G).Adjacent first second →
          (first ∈ data.rootComponentVertices F root ↔
            second ∈ data.rootComponentVertices F root) := by
      intro first second hadjacent
      rcases hadjacent with ⟨edge, hconnects⟩
      constructor
      · intro hfirst
        exact data.previousRootComponent_closed_under_edge_case2
          E G boundary hGE hdisjoint hroot hfirst edge.2 hconnects
      · intro hsecond
        exact data.previousRootComponent_closed_under_edge_case2
          E G boundary hGE hdisjoint hroot hsecond edge.2
            (data.clusterGraph.connects_symm hconnects)
    have hiff := eqvGen_predicate_iff
      (relation := (data.graphAt G).Adjacent)
      (predicate := fun candidate ↦
        candidate ∈ data.rootComponentVertices F root)
      hpreserves hsameG
    exact hiff.mp (data.rootCluster_mem_rootComponentVertices F root)
  · exact data.rootComponentVertices_mono hFG root

/-- Distance potential for one component operated before the Case-2
boundary. -/
def previousComponentPotential
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (root : Root) (cluster : Cluster) : ℕ :=
  if cluster ∈ data.rootComponentVertices F root then
    data.rootDistance F root cluster
  else 0

omit [DecidableEq Edge] in
/-- Clause (5.2) makes the preceding-component distance potential
one-Lipschitz across every allowed preimage edge. -/
theorem previousComponentPotential_step_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E G : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F)
    (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {root : Root} (hroot : root < boundary.r0)
    (hleader : data.IsComponentLeader F root)
    {first second : Cluster}
    (hadjacent : (data.graphAt G).simpleGraph.Adj first second) :
    data.previousComponentPotential F root second ≤
      data.previousComponentPotential F root first + 1 := by
  have hadjacentData :=
    ((data.graphAt G).simpleGraph_adj first second).mp hadjacent
  rcases hadjacentData.2 with ⟨edge, hconnects⟩
  have hnotForbidden := data.not_isForbidden_case2_of_mem_of_disjoint
    E G (ForbiddenRegime.case2 boundary) hGE hdisjoint edge.2
  by_cases hfirst : first ∈ data.rootComponentVertices F root
  · have hsecond : second ∈ data.rootComponentVertices F root :=
      data.previousRootComponent_closed_under_edge_case2
        E G boundary hGE hdisjoint hroot hfirst edge.2 hconnects
    simp only [previousComponentPotential, ite_eq_left hfirst, ite_eq_left hsecond]
    by_contra hnotLe
    have hgap : data.rootDistance F root first + 2 ≤
        data.rootDistance F root second := by omega
    have hfirstBefore : first ∈ data.componentsBefore F boundary.r0 := by
      rw [componentsBefore, Finset.mem_biUnion]
      exact ⟨root, Finset.mem_filter.mpr
        ⟨Finset.mem_univ root, hroot⟩, hfirst⟩
    have hsecondBefore : second ∈ data.componentsBefore F boundary.r0 := by
      rw [componentsBefore, Finset.mem_biUnion]
      exact ⟨root, Finset.mem_filter.mpr
        ⟨Finset.mem_univ root, hroot⟩, hsecond⟩
    have hfirstLayer : first ∈ data.rootLayerVertices F root
        (data.rootDistance F root first) :=
      (data.mem_rootLayerVertices_iff F root _ first).mpr ⟨hfirst, rfl⟩
    have hsecondLayer : second ∈ data.rootLayerVertices F root
        (data.rootDistance F root second) :=
      (data.mem_rootLayerVertices_iff F root _ second).mpr
        ⟨hsecond, rfl⟩
    apply hnotForbidden
    apply Or.inl
    apply Or.inr
    apply Or.inl
    exact ⟨root, hleader,
      data.rootDistance F root first, data.rootDistance F root second,
      first, Finset.mem_union.mpr (Or.inl hfirstBefore),
      second, Finset.mem_union.mpr (Or.inl hsecondBefore),
      hfirstLayer, hsecondLayer, Or.inl hgap, hconnects⟩
  · by_cases hsecond : second ∈ data.rootComponentVertices F root
    · have hfirst' := data.previousRootComponent_closed_under_edge_case2
        E G boundary hGE hdisjoint hroot hsecond edge.2
          (data.clusterGraph.connects_symm hconnects)
      exact False.elim (hfirst hfirst')
    · simp [previousComponentPotential, hfirst, hsecond]

omit [DecidableEq Edge] in
/-- Allowed enlargement preserves every breadth-first layer of each
component operated before the Case-2 stopping component. -/
theorem previousRootDistance_eq_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E G : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F)
    (hFG : F ⊆ G) (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {root : Root} (hroot : root < boundary.r0)
    (hleader : data.IsComponentLeader F root)
    {cluster : Cluster}
    (hcluster : cluster ∈ data.rootComponentVertices F root) :
    data.rootDistance G root cluster = data.rootDistance F root cluster := by
  have hsameF := (data.mem_rootComponentVertices_iff F root cluster).mp
    hcluster
  have hsameG := data.sameComponentAt_mono hFG hsameF
  have hreachable : (data.graphAt G).simpleGraph.Reachable
      (data.rootCluster root) cluster :=
    ((data.graphAt G).simpleGraph_reachable_iff
      (data.rootCluster root) cluster).mpr hsameG
  obtain ⟨walk, hlength⟩ := hreachable.exists_walk_length_eq_dist
  have hwalk := potential_le_add_walkLength
    (data.previousComponentPotential F root)
    (fun {_ _} hadj ↦ data.previousComponentPotential_step_case2
      E G boundary hGE hdisjoint hroot hleader hadj) walk
  have hrootMem := data.rootCluster_mem_rootComponentVertices F root
  have hlower : data.rootDistance F root cluster ≤
      data.rootDistance G root cluster := by
    rw [hlength] at hwalk
    simpa [previousComponentPotential, hrootMem, hcluster,
      rootDistance] using hwalk
  have hupper := data.rootDistance_anti_of_subset
    hFG root cluster hsameF
  exact Nat.le_antisymm hupper hlower

omit [DecidableEq Edge] in
/-- In a concrete selected forest, any edge joining one retained BFS layer
to the next is oriented toward the vertex in the higher layer. -/
theorem selectedEdgeOrientation_child_eq_of_joinsLayer
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (H : Finset Edge)
    {root : Root} {q : ℕ} {cluster : Cluster} {edge : Edge}
    (hleader : data.IsComponentLeader (data.selection Lambda H) root)
    (hclusterLayer : cluster ∈ data.rootLayerVertices
      (data.selection Lambda H) root (q + 1))
    (hedge : edge ∈ data.selection Lambda H)
    (hjoins : data.JoinsLayerToCluster
      (data.selection Lambda H) root q edge cluster) :
    (data.selectedEdgeOrientation Lambda H ⟨edge, hedge⟩).child =
      cluster := by
  let selectedEdge : {candidate : Edge //
      candidate ∈ data.selection Lambda H} := ⟨edge, hedge⟩
  let orientation := data.selectedEdgeOrientation Lambda H selectedEdge
  rcases hjoins with ⟨earlier, hearlierLayer, hconnects⟩
  have hearlierData := (data.mem_rootLayerVertices_iff
    (data.selection Lambda H) root q earlier).mp hearlierLayer
  have hclusterData := (data.mem_rootLayerVertices_iff
    (data.selection Lambda H) root (q + 1) cluster).mp hclusterLayer
  have hendpoint := hconnects.order_eq_or_swap orientation.connects
  have hchildRoot : orientation.child ∈
      data.rootComponentVertices (data.selection Lambda H) root := by
    rcases hendpoint with hdirect | hswap
    · rw [← hdirect.2]
      exact hclusterData.1
    · rw [← hswap.1]
      exact hearlierData.1
  have horientationLeaderH : data.IsComponentLeader H orientation.root :=
    data.selectedByRoot_isComponentLeader orientation.child_selected
  have horientationLeaderF : data.IsComponentLeader
      (data.selection Lambda H) orientation.root :=
    data.componentLeader_of_subset (data.selection_subset Lambda H)
      horientationLeaderH
  have hchildOrientation : orientation.child ∈
      data.rootComponentVertices (data.selection Lambda H)
        orientation.root := by
    rw [data.mem_rootComponentVertices_iff]
    exact data.selectedByRoot_sameComponent_selection
      Lambda H orientation.root orientation.child orientation.child_selected
  have hrootEq : orientation.root = root :=
    data.componentLeader_eq_of_common_cluster
      horientationLeaderF hleader hchildOrientation hchildRoot
  have hparentSelected : data.SelectedByRoot Lambda H
      orientation.root orientation.parent :=
    data.selectedByRoot_parent orientation.child_ne_root
      orientation.child_selected orientation.chosen orientation.connects
      orientation.distance_step
  have hchildMetric := data.rootDistance_selection_eq
    Lambda H orientation.root orientation.child orientation.child_selected
  have hparentMetric := data.rootDistance_selection_eq
    Lambda H orientation.root orientation.parent hparentSelected
  have hstepF : data.rootDistance (data.selection Lambda H)
        orientation.root orientation.parent + 1 =
      data.rootDistance (data.selection Lambda H)
        orientation.root orientation.child := by
    calc
      data.rootDistance (data.selection Lambda H)
            orientation.root orientation.parent + 1 =
          data.rootDistance H orientation.root orientation.parent + 1 :=
        congrArg (· + 1) hparentMetric
      _ = data.rootDistance H orientation.root orientation.child :=
        orientation.distance_step
      _ = data.rootDistance (data.selection Lambda H)
            orientation.root orientation.child := hchildMetric.symm
  rw [hrootEq] at hstepF
  rcases hendpoint with hdirect | hswap
  · exact hdirect.2.symm
  · rw [← hswap.2, ← hswap.1,
      hclusterData.2, hearlierData.2] at hstepF
    omega

omit [DecidableEq Edge] in
/-- Consequently a selected forest contains exactly one literal edge from
the preceding layer to a fixed vertex. -/
theorem joinsLayerToCluster_unique_selection
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (H : Finset Edge)
    {root : Root} {q : ℕ} {cluster : Cluster}
    (hleader : data.IsComponentLeader (data.selection Lambda H) root)
    (hclusterLayer : cluster ∈ data.rootLayerVertices
      (data.selection Lambda H) root (q + 1))
    {first second : Edge}
    (hfirst : first ∈ data.selection Lambda H)
    (hfirstJoins : data.JoinsLayerToCluster
      (data.selection Lambda H) root q first cluster)
    (hsecond : second ∈ data.selection Lambda H)
    (hsecondJoins : data.JoinsLayerToCluster
      (data.selection Lambda H) root q second cluster) :
    first = second := by
  let firstEdge : {edge : Edge // edge ∈ data.selection Lambda H} :=
    ⟨first, hfirst⟩
  let secondEdge : {edge : Edge // edge ∈ data.selection Lambda H} :=
    ⟨second, hsecond⟩
  have hfirstChild := data.selectedEdgeOrientation_child_eq_of_joinsLayer
    Lambda H hleader hclusterLayer hfirst hfirstJoins
  have hsecondChild := data.selectedEdgeOrientation_child_eq_of_joinsLayer
    Lambda H hleader hclusterLayer hsecond hsecondJoins
  have hsubtype : firstEdge = secondEdge :=
    data.selectedEdgeOrientation_child_injective Lambda H
      (hfirstChild.trans hsecondChild.symm)
  exact congrArg Subtype.val hsubtype

omit [DecidableEq Edge] in
/-- Every selected parent edge in the stopping component remains the chosen
parent edge in an allowed enlargement.  Clause (5.3) excludes an earlier
inside candidate; clause (6), via the potential bound, excludes an outside
candidate from the preceding layer. -/
theorem chosenParentEdge_stopping_preserved_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E G H : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda H))
    (hFG : data.selection Lambda H ⊆ G) (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {cluster : Cluster}
    (hcluster : cluster ∈ data.rootComponentVertices
      (data.selection Lambda H) boundary.r0)
    {selected : Edge}
    (hselected : data.IsChosenParentEdge
      (data.selection Lambda H) boundary.r0 cluster selected) :
    data.IsChosenParentEdge G boundary.r0 cluster selected := by
  let F := data.selection Lambda H
  rcases hselected.1.2 with ⟨parent, hparentConnects, hparentStep⟩
  have hparentSame : data.SameComponentAt F parent cluster :=
    data.sameComponentAt_of_mem_connects hselected.1.1 hparentConnects
  have hparent : parent ∈ data.rootComponentVertices F boundary.r0 :=
    data.rootComponentVertices_closed F boundary.r0 hcluster
      hparentSame.symm
  have hclusterMetric := data.rootDistance_eq_of_mem_case2
    E G boundary hFG hGE hdisjoint hcluster
  have hparentMetric := data.rootDistance_eq_of_mem_case2
    E G boundary hFG hGE hdisjoint hparent
  have hclusterMetricF : data.rootDistance G boundary.r0 cluster =
      data.rootDistance F boundary.r0 cluster := by
    simpa only [F] using hclusterMetric
  have hparentMetricF : data.rootDistance G boundary.r0 parent =
      data.rootDistance F boundary.r0 parent := by
    simpa only [F] using hparentMetric
  refine ⟨⟨hFG hselected.1.1, parent, hparentConnects, ?_⟩, ?_⟩
  · omega
  · intro other hother
    rcases hother.2 with ⟨predecessor, hotherConnects, hotherStep⟩
    have hclusterG : cluster ∈ data.rootComponentVertices G boundary.r0 :=
      data.rootComponentVertices_mono hFG boundary.r0 hcluster
    have hpredecessorSame : data.SameComponentAt G predecessor cluster :=
      data.sameComponentAt_of_mem_connects hother.1 hotherConnects
    have hpredecessorG : predecessor ∈
        data.rootComponentVertices G boundary.r0 :=
      data.rootComponentVertices_closed G boundary.r0 hclusterG
        hpredecessorSame.symm
    have hpredecessor : predecessor ∈
        data.rootComponentVertices F boundary.r0 := by
      by_contra houtside
      have hlower := data.q0_le_rootDistance_of_not_mem_case2
        E G boundary hGE hdisjoint houtside
          ((data.mem_rootComponentVertices_iff G boundary.r0
            predecessor).mp hpredecessorG)
      have hheight := data.rootDistance_le_q0_of_mem_case2
        boundary hcluster
      omega
    have hpredecessorMetric := data.rootDistance_eq_of_mem_case2
      E G boundary hFG hGE hdisjoint hpredecessor
    have hpredecessorMetricF :
        data.rootDistance G boundary.r0 predecessor =
          data.rootDistance F boundary.r0 predecessor := by
      simpa only [F] using hpredecessorMetric
    let q := data.rootDistance F boundary.r0 predecessor
    have hpredecessorLayer : predecessor ∈
        data.rootLayerVertices F boundary.r0 q :=
      (data.mem_rootLayerVertices_iff F boundary.r0 q predecessor).mpr
        ⟨hpredecessor, rfl⟩
    have hclusterLayer : cluster ∈
        data.rootLayerVertices F boundary.r0 (q + 1) :=
      (data.mem_rootLayerVertices_iff F boundary.r0 (q + 1) cluster).mpr
        ⟨hcluster, by omega⟩
    have hotherJoins : data.JoinsLayerToCluster
        F boundary.r0 q other cluster :=
      ⟨predecessor, hpredecessorLayer, hotherConnects⟩
    have hparentLayer : parent ∈
        data.rootLayerVertices F boundary.r0 q :=
      (data.mem_rootLayerVertices_iff F boundary.r0 q parent).mpr
        ⟨hparent, by omega⟩
    have hselectedJoins : data.JoinsLayerToCluster
        F boundary.r0 q selected cluster :=
      ⟨parent, hparentLayer, hparentConnects⟩
    have hunique : ∀ candidate ∈ F,
        data.JoinsLayerToCluster F boundary.r0 q candidate cluster →
          candidate = selected := by
      intro candidate hcandidate hcandidateJoins
      exact data.joinsLayerToCluster_unique_selection
        Lambda H boundary.firstOversized.1.1 hclusterLayer
          hcandidate hcandidateJoins hselected.1.1 hselectedJoins
    by_contra hnotLe
    have hlt : other < selected := lt_of_not_ge hnotLe
    by_cases hotherF : other ∈ F
    · exact (ne_of_lt hlt) (hunique other hotherF hotherJoins)
    · have hnotForbidden := data.not_isForbidden_case2_of_mem_of_disjoint
        E G (ForbiddenRegime.case2 boundary) hGE hdisjoint hother.1
      apply hnotForbidden
      apply Or.inl
      apply Or.inr
      apply Or.inr
      exact ⟨boundary.r0, boundary.firstOversized.1.1, q,
        predecessor, Finset.mem_union.mpr (Or.inr hpredecessor),
        cluster, Finset.mem_union.mpr (Or.inr hcluster),
        hpredecessorLayer, hclusterLayer, hotherF, hotherConnects,
        selected, hselected.1.1, hselectedJoins, hunique, hlt⟩

omit [DecidableEq Edge] in
/-- The same parent-choice reconstruction holds in every component operated
before the Case-2 stopping component. -/
theorem chosenParentEdge_previous_preserved_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E G H : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda H))
    (hFG : data.selection Lambda H ⊆ G) (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {root : Root} (hroot : root < boundary.r0)
    (hleader : data.IsComponentLeader (data.selection Lambda H) root)
    {cluster : Cluster}
    (hcluster : cluster ∈ data.rootComponentVertices
      (data.selection Lambda H) root)
    {selected : Edge}
    (hselected : data.IsChosenParentEdge
      (data.selection Lambda H) root cluster selected) :
    data.IsChosenParentEdge G root cluster selected := by
  let F := data.selection Lambda H
  rcases hselected.1.2 with ⟨parent, hparentConnects, hparentStep⟩
  have hparentSame : data.SameComponentAt F parent cluster :=
    data.sameComponentAt_of_mem_connects hselected.1.1 hparentConnects
  have hparent : parent ∈ data.rootComponentVertices F root :=
    data.rootComponentVertices_closed F root hcluster hparentSame.symm
  have hclusterMetric := data.previousRootDistance_eq_case2
    E G boundary hFG hGE hdisjoint hroot hleader hcluster
  have hparentMetric := data.previousRootDistance_eq_case2
    E G boundary hFG hGE hdisjoint hroot hleader hparent
  have hclusterMetricF : data.rootDistance G root cluster =
      data.rootDistance F root cluster := by
    simpa only [F] using hclusterMetric
  have hparentMetricF : data.rootDistance G root parent =
      data.rootDistance F root parent := by
    simpa only [F] using hparentMetric
  refine ⟨⟨hFG hselected.1.1, parent, hparentConnects, ?_⟩, ?_⟩
  · omega
  · intro other hother
    rcases hother.2 with ⟨predecessor, hotherConnects, hotherStep⟩
    have hpredecessorG : predecessor ∈
        data.rootComponentVertices G root := by
      have hclusterG : cluster ∈ data.rootComponentVertices G root :=
        data.rootComponentVertices_mono hFG root hcluster
      have hsame : data.SameComponentAt G predecessor cluster :=
        data.sameComponentAt_of_mem_connects hother.1 hotherConnects
      exact data.rootComponentVertices_closed G root hclusterG hsame.symm
    have hcomponentEq := data.previousRootComponent_eq_case2
      E G boundary hFG hGE hdisjoint hroot
    have hpredecessor : predecessor ∈
        data.rootComponentVertices F root := by
      rw [← hcomponentEq]
      exact hpredecessorG
    have hpredecessorMetric := data.previousRootDistance_eq_case2
      E G boundary hFG hGE hdisjoint hroot hleader hpredecessor
    have hpredecessorMetricF : data.rootDistance G root predecessor =
        data.rootDistance F root predecessor := by
      simpa only [F] using hpredecessorMetric
    let q := data.rootDistance F root predecessor
    have hpredecessorLayer : predecessor ∈
        data.rootLayerVertices F root q :=
      (data.mem_rootLayerVertices_iff F root q predecessor).mpr
        ⟨hpredecessor, rfl⟩
    have hclusterLayer : cluster ∈
        data.rootLayerVertices F root (q + 1) :=
      (data.mem_rootLayerVertices_iff F root (q + 1) cluster).mpr
        ⟨hcluster, by omega⟩
    have hotherJoins : data.JoinsLayerToCluster
        F root q other cluster :=
      ⟨predecessor, hpredecessorLayer, hotherConnects⟩
    have hparentLayer : parent ∈ data.rootLayerVertices F root q :=
      (data.mem_rootLayerVertices_iff F root q parent).mpr
        ⟨hparent, by omega⟩
    have hselectedJoins : data.JoinsLayerToCluster
        F root q selected cluster :=
      ⟨parent, hparentLayer, hparentConnects⟩
    have hunique : ∀ candidate ∈ F,
        data.JoinsLayerToCluster F root q candidate cluster →
          candidate = selected := by
      intro candidate hcandidate hcandidateJoins
      exact data.joinsLayerToCluster_unique_selection
        Lambda H hleader hclusterLayer hcandidate hcandidateJoins
          hselected.1.1 hselectedJoins
    by_contra hnotLe
    have hlt : other < selected := lt_of_not_ge hnotLe
    by_cases hotherF : other ∈ F
    · exact (ne_of_lt hlt) (hunique other hotherF hotherJoins)
    · have hnotForbidden := data.not_isForbidden_case2_of_mem_of_disjoint
        E G (ForbiddenRegime.case2 boundary) hGE hdisjoint hother.1
      have hpredecessorBefore : predecessor ∈
          data.componentsBefore F boundary.r0 := by
        rw [componentsBefore, Finset.mem_biUnion]
        exact ⟨root, Finset.mem_filter.mpr
          ⟨Finset.mem_univ root, hroot⟩, hpredecessor⟩
      have hclusterBefore : cluster ∈
          data.componentsBefore F boundary.r0 := by
        rw [componentsBefore, Finset.mem_biUnion]
        exact ⟨root, Finset.mem_filter.mpr
          ⟨Finset.mem_univ root, hroot⟩, hcluster⟩
      apply hnotForbidden
      apply Or.inl
      apply Or.inr
      apply Or.inr
      exact ⟨root, hleader, q,
        predecessor, Finset.mem_union.mpr (Or.inl hpredecessorBefore),
        cluster, Finset.mem_union.mpr (Or.inl hclusterBefore),
        hpredecessorLayer, hclusterLayer, hotherF, hotherConnects,
        selected, hselected.1.1, hselectedJoins, hunique, hlt⟩

omit [DecidableEq Edge] in
/-- The displayed Case-2 boundary remains the first oversized component in
every allowed enlargement. -/
theorem firstOversizedLeader_preserved_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E G H : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda H))
    (hFG : data.selection Lambda H ⊆ G) (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G) :
    data.IsFirstOversizedLeader Lambda G boundary.r0 := by
  let F := data.selection Lambda H
  have hleaderG : data.IsComponentLeader G boundary.r0 := by
    intro earlier hearlier hsameG
    have hcomponentEq := data.previousRootComponent_eq_case2
      E G boundary hFG hGE hdisjoint hearlier
    have hr0G : data.rootCluster boundary.r0 ∈
        data.rootComponentVertices G earlier :=
      (data.mem_rootComponentVertices_iff G earlier _).mpr hsameG
    have hr0F : data.rootCluster boundary.r0 ∈
        data.rootComponentVertices F earlier := by
      rw [← hcomponentEq]
      exact hr0G
    exact boundary.firstOversized.1.1 earlier hearlier
      ((data.mem_rootComponentVertices_iff F earlier _).mp hr0F)
  have hlargeG : Lambda ≤
      (data.rootComponentVertices G boundary.r0).card := by
    have hsubset := data.rootComponentVertices_mono hFG boundary.r0
    have hcard := Finset.card_le_card hsubset
    rw [boundary.component_card_eq] at hcard
    exact hcard
  refine ⟨⟨hleaderG, hlargeG⟩, ?_⟩
  intro earlier hearlier hoverG
  have hcomponentEq := data.previousRootComponent_eq_case2
    E G boundary hFG hGE hdisjoint hearlier
  have hleaderF : data.IsComponentLeader F earlier :=
    data.componentLeader_of_subset hFG hoverG.1
  apply boundary.firstOversized.2 earlier hearlier
  refine ⟨hleaderF, ?_⟩
  rw [← hcomponentEq]
  exact hoverG.2

omit [DecidableEq Edge] in
/-- On retained vertices of the stopping component, both the BFS distances
and the least parent identities are unchanged, so the discovery order is
unchanged exactly. -/
theorem discoveryPrecedes_iff_stopping_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E G H : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda H))
    (hFG : data.selection Lambda H ⊆ G) (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {first second : Cluster}
    (hfirst : first ∈ data.rootComponentVertices
      (data.selection Lambda H) boundary.r0)
    (hsecond : second ∈ data.rootComponentVertices
      (data.selection Lambda H) boundary.r0)
    (hfirstRoot : first ≠ data.rootCluster boundary.r0)
    (hsecondRoot : second ≠ data.rootCluster boundary.r0) :
    data.DiscoveryPrecedes G boundary.r0 first second ↔
      data.DiscoveryPrecedes (data.selection Lambda H)
        boundary.r0 first second := by
  have hfirstMetric := data.rootDistance_eq_of_mem_case2
    E G boundary hFG hGE hdisjoint hfirst
  have hsecondMetric := data.rootDistance_eq_of_mem_case2
    E G boundary hFG hGE hdisjoint hsecond
  constructor
  · intro hprecedes
    rcases hprecedes with hdistance |
      ⟨hdistance, firstEdge, secondEdge,
        hfirstChosenG, hsecondChosenG, hedge⟩
    · exact Or.inl (by omega)
    · rcases data.exists_chosenParentEdge
          (data.selection Lambda H) boundary.r0 first hfirst hfirstRoot with
        ⟨firstSelected, hfirstSelectedF⟩
      rcases data.exists_chosenParentEdge
          (data.selection Lambda H) boundary.r0 second hsecond hsecondRoot with
        ⟨secondSelected, hsecondSelectedF⟩
      have hfirstSelectedG :=
        data.chosenParentEdge_stopping_preserved_case2
          Lambda E G H boundary hFG hGE hdisjoint hfirst hfirstSelectedF
      have hsecondSelectedG :=
        data.chosenParentEdge_stopping_preserved_case2
          Lambda E G H boundary hFG hGE hdisjoint hsecond hsecondSelectedF
      have hfirstEq : firstEdge = firstSelected :=
        data.chosenParentEdge_unique hfirstChosenG hfirstSelectedG
      have hsecondEq : secondEdge = secondSelected :=
        data.chosenParentEdge_unique hsecondChosenG hsecondSelectedG
      exact Or.inr ⟨by omega, firstSelected, secondSelected,
        hfirstSelectedF, hsecondSelectedF,
        hfirstEq ▸ hsecondEq ▸ hedge⟩
  · intro hprecedes
    rcases hprecedes with hdistance |
      ⟨hdistance, firstEdge, secondEdge,
        hfirstChosenF, hsecondChosenF, hedge⟩
    · exact Or.inl (by omega)
    · have hfirstChosenG :=
        data.chosenParentEdge_stopping_preserved_case2
          Lambda E G H boundary hFG hGE hdisjoint hfirst hfirstChosenF
      have hsecondChosenG :=
        data.chosenParentEdge_stopping_preserved_case2
          Lambda E G H boundary hFG hGE hdisjoint hsecond hsecondChosenF
      exact Or.inr ⟨by omega, firstEdge, secondEdge,
        hfirstChosenG, hsecondChosenG, hedge⟩

omit [DecidableEq Edge] in
/-- A vertex in the `G`-component of `r0` but outside its retained
`F`-component is outside the whole operated region `Cl_F(≤ r0)`. -/
theorem not_mem_componentsThrough_of_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E G : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F)
    (hFG : F ⊆ G) (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {cluster : Cluster}
    (houtside : cluster ∉ data.rootComponentVertices F boundary.r0)
    (hsameG : data.SameComponentAt G
      (data.rootCluster boundary.r0) cluster) :
    cluster ∉ data.componentsThrough F boundary.r0 := by
  intro hthrough
  rcases Finset.mem_union.mp hthrough with hbefore | hr0
  · rw [componentsBefore, Finset.mem_biUnion] at hbefore
    rcases hbefore with ⟨root, hroot, hclusterRoot⟩
    have hrootLt := (Finset.mem_filter.mp hroot).2
    have hcomponentEq := data.previousRootComponent_eq_case2
      E G boundary hFG hGE hdisjoint hrootLt
    have hclusterG : cluster ∈ data.rootComponentVertices G root := by
      rw [hcomponentEq]
      exact hclusterRoot
    have hrootClusterSame : data.SameComponentAt G
        (data.rootCluster root) cluster :=
      (data.mem_rootComponentVertices_iff G root cluster).mp hclusterG
    have hsamer0 : data.SameComponentAt G
        (data.rootCluster root) (data.rootCluster boundary.r0) :=
      Relation.EqvGen.trans _ _ _ hrootClusterSame hsameG.symm
    have hr0G : data.rootCluster boundary.r0 ∈
        data.rootComponentVertices G root :=
      (data.mem_rootComponentVertices_iff G root _).mpr hsamer0
    have hr0F : data.rootCluster boundary.r0 ∈
        data.rootComponentVertices F root := by
      rw [← hcomponentEq]
      exact hr0G
    exact boundary.firstOversized.1.1 root hrootLt
      ((data.mem_rootComponentVertices_iff F root _).mp hr0F)
  · exact houtside hr0

omit [DecidableEq Edge] in
/-- No outside vertex is discovered before the named last retained cluster.
This is the precise reconstruction content of clause (6). -/
theorem not_discoveryPrecedes_last_of_outside_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E G H : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda H))
    (hFG : data.selection Lambda H ⊆ G) (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {outside : Cluster}
    (houtside : outside ∉ data.rootComponentVertices
      (data.selection Lambda H) boundary.r0)
    (hsameG : data.SameComponentAt G
      (data.rootCluster boundary.r0) outside) :
    ¬ data.DiscoveryPrecedes G boundary.r0
      outside boundary.lastCluster := by
  let F := data.selection Lambda H
  have hlastData := (data.mem_rootLayerVertices_iff F boundary.r0
    boundary.q0 boundary.lastCluster).mp boundary.lastCluster_mem
  have hlastMetric := data.rootDistance_eq_of_mem_case2
    E G boundary hFG hGE hdisjoint hlastData.1
  have hlastMetricF : data.rootDistance G boundary.r0
        boundary.lastCluster =
      data.rootDistance F boundary.r0 boundary.lastCluster := by
    simpa only [F] using hlastMetric
  have hlastDistanceG : data.rootDistance G boundary.r0
      boundary.lastCluster = boundary.q0 :=
    hlastMetricF.trans hlastData.2
  have houtsideLower := data.q0_le_rootDistance_of_not_mem_case2
    E G boundary hGE hdisjoint houtside hsameG
  intro hprecedes
  rcases hprecedes with hdistance |
    ⟨hdistance, outsideEdge, lastEdge,
      houtsideChosen, hlastChosen, hedgeLt⟩
  · omega
  · have ho0ChosenG := data.chosenParentEdge_stopping_preserved_case2
      Lambda E G H boundary hFG hGE hdisjoint hlastData.1
        boundary.o0_chosen
    have hlastEdgeEq : lastEdge = boundary.o0 :=
      data.chosenParentEdge_unique hlastChosen ho0ChosenG
    have hedgeLtO0 : outsideEdge < boundary.o0 := by
      rw [← hlastEdgeEq]
      exact hedgeLt
    rcases houtsideChosen.1.2 with
      ⟨predecessor, hpredecessorConnects, hpredecessorStep⟩
    have hpredecessorSame : data.SameComponentAt G
        predecessor outside :=
      data.sameComponentAt_of_mem_connects
        houtsideChosen.1.1 hpredecessorConnects
    have hpredecessorSameRoot : data.SameComponentAt G
        (data.rootCluster boundary.r0) predecessor :=
      Relation.EqvGen.trans _ _ _ hsameG hpredecessorSame.symm
    have hpredecessorF : predecessor ∈
        data.rootComponentVertices F boundary.r0 := by
      by_contra hpredecessorOutside
      have hpredecessorLower :=
        data.q0_le_rootDistance_of_not_mem_case2
          E G boundary hGE hdisjoint hpredecessorOutside
            hpredecessorSameRoot
      omega
    have hpredecessorMetric := data.rootDistance_eq_of_mem_case2
      E G boundary hFG hGE hdisjoint hpredecessorF
    have hpredecessorMetricF : data.rootDistance G boundary.r0 predecessor =
        data.rootDistance F boundary.r0 predecessor := by
      simpa only [F] using hpredecessorMetric
    have hpredecessorLayer : predecessor ∈
        data.rootLayerVertices F boundary.r0 (boundary.q0 - 1) :=
      (data.mem_rootLayerVertices_iff F boundary.r0
        (boundary.q0 - 1) predecessor).mpr
        ⟨hpredecessorF, by omega⟩
    have houtsideThrough := data.not_mem_componentsThrough_of_case2
      E G boundary hFG hGE hdisjoint houtside hsameG
    have hnotForbidden :=
      data.not_isForbidden_case2_of_mem_of_disjoint
        E G (ForbiddenRegime.case2 boundary) hGE hdisjoint
          houtsideChosen.1.1
    apply hnotForbidden
    apply Or.inr
    exact ⟨outside, houtsideThrough, predecessor,
      data.clusterGraph.connects_symm hpredecessorConnects,
      Or.inr (Or.inr ⟨hpredecessorLayer, hedgeLtO0⟩)⟩

omit [DecidableEq Edge] in
/-- The named last cluster keeps its exact zero-based discovery index
`Lambda - 2` in the enlarged graph. -/
theorem discoveryIndex_last_eq_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E G H : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda H))
    (hFG : data.selection Lambda H ⊆ G) (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G) :
    data.discoveryIndex G boundary.r0 boundary.lastCluster =
      Lambda - 2 := by
  classical
  let F := data.selection Lambda H
  have hfilters :
      ((data.rootComponentVertices G boundary.r0).erase
          (data.rootCluster boundary.r0)).filter
          (fun earlier ↦ data.DiscoveryPrecedes G boundary.r0
            earlier boundary.lastCluster) =
        ((data.rootComponentVertices F boundary.r0).erase
          (data.rootCluster boundary.r0)).filter
          (fun earlier ↦ data.DiscoveryPrecedes F boundary.r0
            earlier boundary.lastCluster) := by
    ext earlier
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hne, hearlierG⟩, hprecedesG⟩
      by_cases hearlierF : earlier ∈
          data.rootComponentVertices F boundary.r0
      · have hlastF := (data.mem_rootLayerVertices_iff F boundary.r0
          boundary.q0 boundary.lastCluster).mp boundary.lastCluster_mem |>.1
        have hprecedesF :=
          (data.discoveryPrecedes_iff_stopping_case2
            Lambda E G H boundary hFG hGE hdisjoint
              hearlierF hlastF hne boundary.lastCluster_ne_root).mp
            hprecedesG
        exact ⟨⟨hne, hearlierF⟩, hprecedesF⟩
      · have hsameG := (data.mem_rootComponentVertices_iff
          G boundary.r0 earlier).mp hearlierG
        exact False.elim <|
          data.not_discoveryPrecedes_last_of_outside_case2
            Lambda E G H boundary hFG hGE hdisjoint
              hearlierF hsameG hprecedesG
    · rintro ⟨⟨hne, hearlierF⟩, hprecedesF⟩
      have hlastF := (data.mem_rootLayerVertices_iff F boundary.r0
        boundary.q0 boundary.lastCluster).mp boundary.lastCluster_mem |>.1
      have hprecedesG :=
        (data.discoveryPrecedes_iff_stopping_case2
          Lambda E G H boundary hFG hGE hdisjoint
            hearlierF hlastF hne boundary.lastCluster_ne_root).mpr
          hprecedesF
      exact ⟨⟨hne,
        data.rootComponentVertices_mono hFG boundary.r0 hearlierF⟩,
        hprecedesG⟩
  unfold discoveryIndex
  rw [hfilters]
  exact boundary.lastDiscoveryIndex

omit [DecidableEq Edge] in
/-- The first `Lambda` vertices reached from `r0` in `G` are exactly the
capacity-sized stopping component in `F`. -/
theorem truncatedRootComponentVertices_eq_stopping_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E G H : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda H))
    (hFG : data.selection Lambda H ⊆ G) (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G) :
    data.truncatedRootComponentVertices Lambda G boundary.r0 =
      data.rootComponentVertices (data.selection Lambda H) boundary.r0 := by
  let F := data.selection Lambda H
  have hlastF := (data.mem_rootLayerVertices_iff F boundary.r0
    boundary.q0 boundary.lastCluster).mp boundary.lastCluster_mem |>.1
  have hlastG : boundary.lastCluster ∈
      data.rootComponentVertices G boundary.r0 :=
    data.rootComponentVertices_mono hFG boundary.r0 hlastF
  have hlastIndex := data.discoveryIndex_last_eq_case2
    Lambda E G H boundary hFG hGE hdisjoint
  have hcomponentTruncated :=
    data.truncatedRootComponentVertices_eq_of_case2 boundary
  apply Finset.Subset.antisymm
  · intro cluster hclusterTruncated
    rw [truncatedRootComponentVertices] at hclusterTruncated
    rcases Finset.mem_insert.mp hclusterTruncated with hroot | hfiltered
    · subst cluster
      exact data.rootCluster_mem_rootComponentVertices F boundary.r0
    · have hfilteredData := Finset.mem_filter.mp hfiltered
      have hnonrootData := Finset.mem_erase.mp hfilteredData.1
      by_contra houtside
      have hsameG := (data.mem_rootComponentVertices_iff
        G boundary.r0 cluster).mp hnonrootData.2
      have hnotPrecedes :=
        data.not_discoveryPrecedes_last_of_outside_case2
          Lambda E G H boundary hFG hGE hdisjoint houtside hsameG
      have hneLast : cluster ≠ boundary.lastCluster := by
        intro heq
        subst cluster
        exact houtside hlastF
      rcases data.discoveryPrecedes_total_of_mem G boundary.r0
          hnonrootData.2 hlastG hnonrootData.1
          boundary.lastCluster_ne_root hneLast with
        hclusterLast | hlastCluster
      · exact hnotPrecedes hclusterLast
      · have hindexLt := data.discoveryIndex_lt_of_precedes
          G boundary.r0 hlastG boundary.lastCluster_ne_root hlastCluster
        omega
  · intro cluster hclusterF
    rw [truncatedRootComponentVertices]
    by_cases hroot : cluster = data.rootCluster boundary.r0
    · exact Finset.mem_insert.mpr (Or.inl hroot)
    · apply Finset.mem_insert.mpr
      apply Or.inr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_erase.mpr ⟨hroot,
        data.rootComponentVertices_mono hFG boundary.r0 hclusterF⟩, ?_⟩
      have hclusterTruncatedF : cluster ∈
          data.truncatedRootComponentVertices Lambda F boundary.r0 := by
        rw [hcomponentTruncated]
        exact hclusterF
      have hlastTruncatedF : boundary.lastCluster ∈
          data.truncatedRootComponentVertices Lambda F boundary.r0 := by
        rw [hcomponentTruncated]
        exact hlastF
      rcases data.precedes_or_eq_lastTruncatedNonRootCluster
          Lambda F boundary.r0 boundary.two_le_Lambda
          ⟨hlastTruncatedF, boundary.lastCluster_ne_root,
            boundary.lastDiscoveryIndex⟩
          hclusterTruncatedF hroot with hprecedesF | heq
      · have hprecedesG :=
          (data.discoveryPrecedes_iff_stopping_case2
            Lambda E G H boundary hFG hGE hdisjoint
              hclusterF hlastF hroot boundary.lastCluster_ne_root).mpr
            hprecedesF
        have hindexLt := data.discoveryIndex_lt_of_precedes
          G boundary.r0
          (data.rootComponentVertices_mono hFG boundary.r0 hclusterF)
          hroot hprecedesG
        omega
      · subst cluster
        rw [hlastIndex]
        have htwo := boundary.two_le_Lambda
        omega

omit [DecidableEq Edge] in
/-- A parent edge selected from `H` is also the chosen parent edge when
distances and candidates are recomputed in the selected forest itself. -/
theorem chosenParentEdge_in_selection
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (H : Finset Edge)
    {root : Root} {cluster : Cluster} {edge : Edge}
    (hclusterRoot : cluster ≠ data.rootCluster root)
    (hselected : data.SelectedByRoot Lambda H root cluster)
    (hchosen : data.IsChosenParentEdge H root cluster edge) :
    data.IsChosenParentEdge (data.selection Lambda H) root cluster edge := by
  rcases hchosen.1.2 with ⟨parent, hparentConnects, hparentStep⟩
  have hparentSelected : data.SelectedByRoot Lambda H root parent :=
    data.selectedByRoot_parent hclusterRoot hselected hchosen
      hparentConnects hparentStep
  have hedgeSelection : edge ∈ data.selection Lambda H :=
    (data.mem_selection_iff Lambda H edge).mpr
      ⟨hchosen.1.1, root, cluster, hclusterRoot, hselected, hchosen⟩
  have hclusterMetric := data.rootDistance_selection_eq
    Lambda H root cluster hselected
  have hparentMetric := data.rootDistance_selection_eq
    Lambda H root parent hparentSelected
  refine ⟨⟨hedgeSelection, parent, hparentConnects, by omega⟩, ?_⟩
  intro other hother
  rcases hother.2 with ⟨predecessor, hotherConnects, hotherStep⟩
  have hpredecessorSelected : data.SelectedByRoot Lambda H root predecessor :=
    data.selectedByRoot_of_selectionEdge_connects
      Lambda H hother.1 (data.clusterGraph.connects_symm hotherConnects)
        hselected
  have hpredecessorMetric := data.rootDistance_selection_eq
    Lambda H root predecessor hpredecessorSelected
  have hotherH : data.IsParentCandidate H root cluster other :=
    ⟨data.selection_subset Lambda H hother.1,
      predecessor, hotherConnects, by omega⟩
  exact hchosen.2 other hotherH

omit [DecidableEq Edge] in
/-- A leader of a component before `r0` remains its leader after an allowed
Case-2 enlargement. -/
theorem previousComponentLeader_preserved_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E G : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F)
    (hFG : F ⊆ G) (hGE : G ⊆ E)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G)
    {root : Root} (hroot : root < boundary.r0)
    (hleader : data.IsComponentLeader F root) :
    data.IsComponentLeader G root := by
  intro earlier hearlier hsameG
  have hcomponentEq := data.previousRootComponent_eq_case2
    E G boundary hFG hGE hdisjoint hroot
  have hearlierG : data.rootCluster earlier ∈
      data.rootComponentVertices G root :=
    (data.mem_rootComponentVertices_iff G root _).mpr hsameG.symm
  have hearlierF : data.rootCluster earlier ∈
      data.rootComponentVertices F root := by
    rw [← hcomponentEq]
    exact hearlierG
  exact hleader earlier hearlier
    ((data.mem_rootComponentVertices_iff F root _).mp hearlierF).symm

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] in
/-- Every active full leader lies strictly before the first oversized
leader. -/
theorem activeFullLeader_lt_firstOversized
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {G : Finset Edge} {root r0 : Root}
    (hactive : data.IsActiveFullLeader Lambda G root)
    (hfirst : data.IsFirstOversizedLeader Lambda G r0) :
    root < r0 := by
  rcases lt_trichotomy root r0 with hlt | heq | hgt
  · exact hlt
  · subst root
    have hsmall := hactive.2.1
    have hlarge := hfirst.1.2
    omega
  · exact False.elim (hactive.2.2 r0 hgt hfirst.1)

omit [DecidableEq Edge] in
/-- Reverse equation (5.20), Case 2.  A superset of a selected forest that
avoids its exact page-47 forbidden set reconstructs the same truncated
Penrose selection. -/
theorem selection_eq_of_subset_disjoint_forbiddenSet_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E H G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda H))
    (hGE : G ⊆ E)
    (hFG : data.selection Lambda H ⊆ G)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G) :
    data.selection Lambda G = data.selection Lambda H := by
  let F := data.selection Lambda H
  have hfirstH := data.firstOversizedLeader_original_of_case2_selection
    Lambda H boundary
  have hfirstG := data.firstOversizedLeader_preserved_case2
    Lambda E G H boundary hFG hGE hdisjoint
  have htruncatedEq :=
    data.truncatedRootComponentVertices_eq_stopping_case2
      Lambda E G H boundary hFG hGE hdisjoint
  ext edge
  constructor
  · intro hedgeSelectionG
    rcases (data.mem_selection_iff Lambda G edge).mp hedgeSelectionG with
      ⟨hedgeG, root, cluster, hclusterRoot, hselectedG, hchosenG⟩
    rcases hselectedG with hactiveData | hfirstData
    · have hrootLt := data.activeFullLeader_lt_firstOversized
        hactiveData.1 hfirstG
      have hleaderF : data.IsComponentLeader F root :=
        data.componentLeader_of_subset hFG hactiveData.1.1
      have hcomponentEq := data.previousRootComponent_eq_case2
        E G boundary hFG hGE hdisjoint hrootLt
      have hclusterF : cluster ∈ data.rootComponentVertices F root := by
        rw [← hcomponentEq]
        exact hactiveData.2
      rcases data.exists_chosenParentEdge F root cluster
          hclusterF hclusterRoot with ⟨selected, hselectedF⟩
      have hselectedG' := data.chosenParentEdge_previous_preserved_case2
        Lambda E G H boundary hFG hGE hdisjoint hrootLt hleaderF
          hclusterF hselectedF
      have hedgeEq : edge = selected :=
        data.chosenParentEdge_unique hchosenG hselectedG'
      rw [hedgeEq]
      exact hselectedF.1.1
    · have hrootEq : root = boundary.r0 :=
        data.firstOversizedLeader_unique hfirstData.1 hfirstG
      subst root
      have hclusterF : cluster ∈
          data.rootComponentVertices F boundary.r0 := by
        rw [← htruncatedEq]
        exact hfirstData.2
      rcases data.exists_chosenParentEdge F boundary.r0 cluster
          hclusterF hclusterRoot with ⟨selected, hselectedF⟩
      have hselectedG' := data.chosenParentEdge_stopping_preserved_case2
        Lambda E G H boundary hFG hGE hdisjoint hclusterF hselectedF
      have hedgeEq : edge = selected :=
        data.chosenParentEdge_unique hchosenG hselectedG'
      rw [hedgeEq]
      exact hselectedF.1.1
  · intro hedgeF
    rcases data.exists_chosenParent_of_mem_selection hedgeF with
      ⟨root, cluster, hclusterRoot, hselectedH, hchosenH⟩
    have hchosenF := data.chosenParentEdge_in_selection
      Lambda H hclusterRoot hselectedH hchosenH
    have hclusterF : cluster ∈ data.rootComponentVertices F root := by
      rw [data.mem_rootComponentVertices_iff]
      exact data.selectedByRoot_sameComponent_selection
        Lambda H root cluster hselectedH
    rcases hselectedH with hactiveData | hfirstData
    · have hrootLt := data.activeFullLeader_lt_firstOversized
        hactiveData.1 hfirstH
      have hleaderF : data.IsComponentLeader F root :=
        data.componentLeader_of_subset
          (data.selection_subset Lambda H) hactiveData.1.1
      have hleaderG := data.previousComponentLeader_preserved_case2
        E G boundary hFG hGE hdisjoint hrootLt hleaderF
      have hcomponentGF := data.previousRootComponent_eq_case2
        E G boundary hFG hGE hdisjoint hrootLt
      have hcomponentFH :=
        data.rootComponent_selection_eq_of_lt_firstOversized
          hfirstH hrootLt
      have hsmallG : (data.rootComponentVertices G root).card < Lambda := by
        rw [hcomponentGF, hcomponentFH]
        exact hactiveData.1.2.1
      have hactiveG : data.IsActiveFullLeader Lambda G root := by
        refine ⟨hleaderG, hsmallG, ?_⟩
        intro earlier hearlier
        exact hfirstG.2 earlier (hearlier.trans hrootLt)
      have hclusterG : cluster ∈ data.rootComponentVertices G root := by
        rw [hcomponentGF]
        exact hclusterF
      have hchosenG := data.chosenParentEdge_previous_preserved_case2
        Lambda E G H boundary hFG hGE hdisjoint hrootLt hleaderF
          hclusterF hchosenF
      exact (data.mem_selection_iff Lambda G edge).mpr
        ⟨hFG hedgeF, root, cluster, hclusterRoot,
          Or.inl ⟨hactiveG, hclusterG⟩, hchosenG⟩
    · have hrootEq : root = boundary.r0 :=
        data.firstOversizedLeader_unique hfirstData.1 hfirstH
      subst root
      have hclusterTruncatedG : cluster ∈
          data.truncatedRootComponentVertices Lambda G boundary.r0 := by
        rw [htruncatedEq]
        exact hclusterF
      have hchosenG := data.chosenParentEdge_stopping_preserved_case2
        Lambda E G H boundary hFG hGE hdisjoint hclusterF hchosenF
      exact (data.mem_selection_iff Lambda G edge).mpr
        ⟨hFG hedgeF, boundary.r0, cluster, hclusterRoot,
          Or.inr ⟨hfirstG, hclusterTruncatedG⟩, hchosenG⟩

omit [DecidableEq Edge] in
/-- Exact equation (5.20) in Case 2, with the output represented by an
arbitrary concrete range witness `H`. -/
theorem selection_eq_iff_subset_disjoint_forbiddenSet_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E H G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda H))
    (hGE : G ⊆ E) :
    data.selection Lambda G = data.selection Lambda H ↔
      data.selection Lambda H ⊆ G ∧
        Disjoint
          (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G := by
  constructor
  · intro hselection
    refine ⟨?_, data.disjoint_forbiddenSet_case2_of_selection_eq
      Lambda E G (data.selection Lambda H) hselection boundary⟩
    rw [← hselection]
    exact data.selection_subset Lambda G
  · rintro ⟨hFG, hdisjoint⟩
    exact data.selection_eq_of_subset_disjoint_forbiddenSet_case2
      Lambda E H G boundary hGE hFG hdisjoint

omit [DecidableEq Edge] in
/-- Exact equation (5.20), Case-2 form with a separately named range output
`F`. -/
theorem selection_eq_iff_named_subset_disjoint_forbiddenSet_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E H G F : Finset Edge)
    (houtput : data.selection Lambda H = F)
    (boundary : ForbiddenCase2Data data Lambda F)
    (hGE : G ⊆ E) :
    data.selection Lambda G = F ↔
      F ⊆ G ∧
        Disjoint
          (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G := by
  subst F
  exact data.selection_eq_iff_subset_disjoint_forbiddenSet_case2
    Lambda E H G boundary hGE

end

end RootedTruncatedPenroseData

end Boltzmann.Combinatorics
