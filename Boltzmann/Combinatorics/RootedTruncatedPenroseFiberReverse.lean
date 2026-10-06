module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseFiber

/-!
# Reverse fiber inclusion for the rooted and truncated Penrose map

This file proves the reverse direction of equation (5.20).  The Case-1
argument follows the three reconstruction steps printed on paper page 47:
clauses (1) and (4) reconstruct the rooted components, clause (2)
reconstructs their breadth-first layers, and clause (3) reconstructs the
least parent edge chosen for every non-root cluster.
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
/-- Disjointness from the finite forbidden set gives the pointwise
non-forbidden condition for every edge of `G`, provided `G` lies in the
ambient possible-edge set. -/
theorem not_isForbidden_of_mem_of_disjoint
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E G : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime data Lambda F)
    (hGE : G ⊆ E)
    (hdisjoint : Disjoint (data.forbiddenSet E regime) G)
    {edge : Edge} (hedgeG : edge ∈ G) :
    ¬ data.IsForbidden regime edge := by
  intro hforbidden
  have hedgeForbidden : edge ∈ data.forbiddenSet E regime :=
    (data.mem_forbiddenSet_iff E regime edge).mpr
      ⟨hGE hedgeG, hforbidden⟩
  exact (Finset.disjoint_left.mp hdisjoint) hedgeForbidden hedgeG

omit [DecidableEq Edge] in
/-- Under the absence of Case-1 forbidden edges, one edge of `G` cannot
leave a rooted component of `F`.  The two alternatives are exactly clauses
(1) and (4). -/
theorem rootComponentVertices_closed_under_nonforbidden_case1_edge
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F G : Finset Edge}
    (hall : data.AllRootComponentsSmall Lambda F)
    (hnone : ∀ {edge : Edge}, edge ∈ G →
      ¬ data.IsForbidden (ForbiddenRegime.case1 hall) edge)
    (root : Root) {first second : Cluster} {edge : Edge}
    (hfirst : first ∈ data.rootComponentVertices F root)
    (hedgeG : edge ∈ G)
    (hconnects : data.EdgeJoins edge first second) :
    second ∈ data.rootComponentVertices F root := by
  have hfirstRooted : first ∈ data.rootedComponentUnion F :=
    (data.mem_rootedComponentUnion_iff F first).mpr ⟨root, hfirst⟩
  by_cases hsecondRooted : second ∈ data.rootedComponentUnion F
  · by_cases hsame : data.SameComponentAt F first second
    · exact data.rootComponentVertices_closed F root hfirst hsame
    · exact False.elim <| hnone hedgeG <| Or.inl
        ⟨first, hfirstRooted, second, hsecondRooted, hsame, hconnects⟩
  · have houtside : ∀ otherRoot : Root,
        second ∉ data.rootComponentVertices F otherRoot := by
      intro otherRoot hsecond
      exact hsecondRooted
        ((data.mem_rootedComponentUnion_iff F second).mpr
          ⟨otherRoot, hsecond⟩)
    exact False.elim <| hnone hedgeG <| Or.inr <| Or.inr <| Or.inr
      ⟨root, first, hfirst, second, houtside, hconnects⟩

omit [DecidableEq Edge] in
/-- Hence membership in a rooted component of `F` is invariant along every
`Cl_G` connectivity chain. -/
theorem mem_rootComponentVertices_iff_of_sameComponent_nonforbidden_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F G : Finset Edge}
    (hall : data.AllRootComponentsSmall Lambda F)
    (hnone : ∀ {edge : Edge}, edge ∈ G →
      ¬ data.IsForbidden (ForbiddenRegime.case1 hall) edge)
    (root : Root) {first second : Cluster}
    (hsame : data.SameComponentAt G first second) :
    first ∈ data.rootComponentVertices F root ↔
      second ∈ data.rootComponentVertices F root := by
  induction hsame with
  | rel first second hadjacent =>
      rcases hadjacent with ⟨edge, hconnects⟩
      constructor
      · intro hfirst
        exact data.rootComponentVertices_closed_under_nonforbidden_case1_edge
          hall hnone root hfirst edge.2 hconnects
      · intro hsecond
        exact data.rootComponentVertices_closed_under_nonforbidden_case1_edge
          hall hnone root hsecond edge.2
            (data.clusterGraph.connects_symm hconnects)
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihFirst ihSecond => exact ihFirst.trans ihSecond

omit [DecidableEq Edge] in
/-- Clauses (1) and (4), together with `F subset G`, reconstruct every
rooted component exactly. -/
theorem rootComponentVertices_eq_of_nonforbidden_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F G : Finset Edge}
    (hall : data.AllRootComponentsSmall Lambda F)
    (hFG : F ⊆ G)
    (hnone : ∀ {edge : Edge}, edge ∈ G →
      ¬ data.IsForbidden (ForbiddenRegime.case1 hall) edge)
    (root : Root) :
    data.rootComponentVertices G root =
      data.rootComponentVertices F root := by
  apply Finset.Subset.antisymm
  · intro cluster hclusterG
    have hsameG := (data.mem_rootComponentVertices_iff G root cluster).mp
      hclusterG
    exact (data.mem_rootComponentVertices_iff_of_sameComponent_nonforbidden_case1
      hall hnone root hsameG).mp
        (data.rootCluster_mem_rootComponentVertices F root)
  · exact data.rootComponentVertices_mono hFG root

omit [DecidableEq Edge] in
/-- Component leaders are preserved after clauses (1) and (4) reconstruct
all rooted components. -/
theorem isComponentLeader_original_of_nonforbidden_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F G : Finset Edge}
    (hall : data.AllRootComponentsSmall Lambda F)
    (hFG : F ⊆ G)
    (hnone : ∀ {edge : Edge}, edge ∈ G →
      ¬ data.IsForbidden (ForbiddenRegime.case1 hall) edge)
    {root : Root} (hleaderF : data.IsComponentLeader F root) :
    data.IsComponentLeader G root := by
  intro earlier hearlier hsameG
  have hcomponentEq := data.rootComponentVertices_eq_of_nonforbidden_case1
    hall hFG hnone root
  have hearlierG : data.rootCluster earlier ∈
      data.rootComponentVertices G root :=
    (data.mem_rootComponentVertices_iff G root
      (data.rootCluster earlier)).mpr hsameG.symm
  have hearlierF : data.rootCluster earlier ∈
      data.rootComponentVertices F root := by
    rw [← hcomponentEq]
    exact hearlierG
  exact hleaderF earlier hearlier
    ((data.mem_rootComponentVertices_iff F root
      (data.rootCluster earlier)).mp hearlierF).symm

omit [DecidableEq Edge] in
/-- Clause (2) says that one `G`-edge changes the `F`-distance from an
operated root by at most one. -/
theorem rootDistance_step_le_of_nonforbidden_case1_edge
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F G : Finset Edge}
    (hall : data.AllRootComponentsSmall Lambda F)
    (hnone : ∀ {edge : Edge}, edge ∈ G →
      ¬ data.IsForbidden (ForbiddenRegime.case1 hall) edge)
    {root : Root} (hleaderF : data.IsComponentLeader F root)
    {first second : Cluster} {edge : Edge}
    (hfirst : first ∈ data.rootComponentVertices F root)
    (hsecond : second ∈ data.rootComponentVertices F root)
    (hedgeG : edge ∈ G)
    (hconnects : data.EdgeJoins edge first second) :
    data.rootDistance F root second ≤
      data.rootDistance F root first + 1 := by
  by_contra hnot
  have hgap : data.rootDistance F root first + 2 ≤
      data.rootDistance F root second := by omega
  have hfirstRegion : first ∈ data.rootedComponentUnion F :=
    (data.mem_rootedComponentUnion_iff F first).mpr ⟨root, hfirst⟩
  have hsecondRegion : second ∈ data.rootedComponentUnion F :=
    (data.mem_rootedComponentUnion_iff F second).mpr ⟨root, hsecond⟩
  have hfirstLayer : first ∈ data.rootLayerVertices F root
      (data.rootDistance F root first) :=
    (data.mem_rootLayerVertices_iff F root _ first).mpr ⟨hfirst, rfl⟩
  have hsecondLayer : second ∈ data.rootLayerVertices F root
      (data.rootDistance F root second) :=
    (data.mem_rootLayerVertices_iff F root _ second).mpr ⟨hsecond, rfl⟩
  exact hnone hedgeG <| Or.inr <| Or.inl
    ⟨root, hleaderF, data.rootDistance F root first,
      data.rootDistance F root second, first, hfirstRegion, second,
      hsecondRegion, hfirstLayer, hsecondLayer, Or.inl hgap, hconnects⟩

omit [DecidableEq Edge] in
/-- Along a `Cl_G` walk inside a reconstructed rooted component, the
`F`-distance can grow by at most the walk length. -/
theorem rootDistance_le_start_add_walkLength_nonforbidden_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F G : Finset Edge}
    (hall : data.AllRootComponentsSmall Lambda F)
    (hnone : ∀ {edge : Edge}, edge ∈ G →
      ¬ data.IsForbidden (ForbiddenRegime.case1 hall) edge)
    {root : Root} (hleaderF : data.IsComponentLeader F root)
    {first second : Cluster}
    (hfirst : first ∈ data.rootComponentVertices F root)
    (walk : (data.graphAt G).simpleGraph.Walk first second) :
    data.rootDistance F root second ≤
      data.rootDistance F root first + walk.length := by
  induction walk with
  | nil => simp
  | @cons first middle second hadjacent tail ih =>
      have hadjacentData := ((data.graphAt G).simpleGraph_adj
        first middle).mp hadjacent
      rcases hadjacentData.2 with ⟨edge, hconnects⟩
      have hmiddle : middle ∈ data.rootComponentVertices F root :=
        data.rootComponentVertices_closed_under_nonforbidden_case1_edge
          hall hnone root hfirst edge.2 hconnects
      have hstep := data.rootDistance_step_le_of_nonforbidden_case1_edge
        hall hnone hleaderF hfirst hmiddle edge.2 hconnects
      have htail := ih hmiddle
      simp only [SimpleGraph.Walk.length_cons]
      omega

omit [DecidableEq Edge] in
/-- Clause (2), after component reconstruction, makes the `F` and `G`
breadth-first distances identical on every operated rooted component. -/
theorem rootDistance_eq_of_nonforbidden_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F G : Finset Edge}
    (hall : data.AllRootComponentsSmall Lambda F)
    (hFG : F ⊆ G)
    (hnone : ∀ {edge : Edge}, edge ∈ G →
      ¬ data.IsForbidden (ForbiddenRegime.case1 hall) edge)
    {root : Root} (hleaderF : data.IsComponentLeader F root)
    {cluster : Cluster}
    (hclusterF : cluster ∈ data.rootComponentVertices F root) :
    data.rootDistance G root cluster = data.rootDistance F root cluster := by
  have hlower : data.rootDistance G root cluster ≤
      data.rootDistance F root cluster :=
    data.rootDistance_anti_of_subset hFG root cluster
      ((data.mem_rootComponentVertices_iff F root cluster).mp hclusterF)
  have hcomponentEq := data.rootComponentVertices_eq_of_nonforbidden_case1
    hall hFG hnone root
  have hclusterG : cluster ∈ data.rootComponentVertices G root := by
    rw [hcomponentEq]
    exact hclusterF
  have hreachableG : (data.graphAt G).simpleGraph.Reachable
      (data.rootCluster root) cluster :=
    ((data.graphAt G).simpleGraph_reachable_iff
      (data.rootCluster root) cluster).mpr
        ((data.mem_rootComponentVertices_iff G root cluster).mp hclusterG)
  rcases hreachableG.exists_walk_length_eq_dist with ⟨walk, hlength⟩
  have hupper := data.rootDistance_le_start_add_walkLength_nonforbidden_case1
    hall hnone hleaderF
      (data.rootCluster_mem_rootComponentVertices F root) walk
  have hrootDistance : data.rootDistance F root
      (data.rootCluster root) = 0 := by simp [rootDistance]
  rw [hrootDistance, zero_add, hlength] at hupper
  exact Nat.le_antisymm hlower hupper

omit [DecidableEq Edge] in
/-- In a full selected component, an edge of the selected forest that joins
the preceding layer to `K` is oriented by the construction toward `K`.
This is the structural uniqueness fact used in clause (3). -/
theorem selectedEdgeOrientation_child_eq_of_joinsLayer_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (H : Finset Edge) (hone : 1 ≤ Lambda)
    (hall : data.AllRootComponentsSmall Lambda (data.selection Lambda H))
    {root : Root}
    (hleaderSelection : data.IsComponentLeader
      (data.selection Lambda H) root)
    {q : ℕ} {K : Cluster}
    (hKLayer : K ∈ data.rootLayerVertices
      (data.selection Lambda H) root (q + 1))
    (edge : {edge : Edge // edge ∈ data.selection Lambda H})
    (hjoins : data.JoinsLayerToCluster
      (data.selection Lambda H) root q edge.1 K) :
    (data.selectedEdgeOrientation Lambda H edge).child = K := by
  let orientation := data.selectedEdgeOrientation Lambda H edge
  rcases hjoins with ⟨Q, hQLayer, hconnects⟩
  rcases hconnects.order_eq_or_swap orientation.connects with
    hsame | hswap
  · exact hsame.2.symm
  · have hactiveRoot := data.activeFullLeader_original_of_case1
      Lambda H hone hall hleaderSelection
    have hno := data.no_oversized_of_allRootComponentsSmall_selection
      Lambda H hone hall
    have hcomponentEq := data.rootComponent_selection_eq_of_no_oversized
      Lambda H hno root
    have hQData := (data.mem_rootLayerVertices_iff
      (data.selection Lambda H) root q Q).mp hQLayer
    have hKData := (data.mem_rootLayerVertices_iff
      (data.selection Lambda H) root (q + 1) K).mp hKLayer
    have hQH : Q ∈ data.rootComponentVertices H root := by
      rw [← hcomponentEq]
      exact hQData.1
    have hchildInRoot : orientation.child ∈
        data.rootComponentVertices H root := by
      rw [← hswap.1]
      exact hQH
    have horientationLeader : data.IsComponentLeader H orientation.root :=
      data.selectedByRoot_isComponentLeader orientation.child_selected
    have horientationChild : orientation.child ∈
        data.rootComponentVertices H orientation.root :=
      data.selectedByRoot_mem_component orientation.child_selected
    have hrootEq : root = orientation.root :=
      data.componentLeader_eq_of_common_cluster hactiveRoot.1
        horientationLeader hchildInRoot horientationChild
    have hparentSelected : data.SelectedByRoot Lambda H orientation.root
        orientation.parent :=
      data.selectedByRoot_parent orientation.child_ne_root
        orientation.child_selected orientation.chosen orientation.connects
          orientation.distance_step
    have hchildMetric := data.rootDistance_selection_eq Lambda H
      orientation.root orientation.child orientation.child_selected
    have hparentMetric := data.rootDistance_selection_eq Lambda H
      orientation.root orientation.parent hparentSelected
    have hQDistance := hQData.2
    have hKDistance := hKData.2
    rw [← hrootEq, ← hswap.1] at hchildMetric
    rw [← hrootEq, ← hswap.2] at hparentMetric
    rw [hQDistance] at hchildMetric
    rw [hKDistance] at hparentMetric
    have hstep := orientation.distance_step
    rw [← hrootEq, ← hswap.2, ← hswap.1] at hstep
    rw [← hchildMetric, ← hparentMetric] at hstep
    omega

omit [DecidableEq Edge] in
/-- The selected output contains exactly one edge joining a non-root cluster
to its preceding layer.  This is derived from the concrete orientation, not
assumed as a generic tree property. -/
theorem unique_selectionEdge_joinsLayer_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (H : Finset Edge) (hone : 1 ≤ Lambda)
    (hall : data.AllRootComponentsSmall Lambda (data.selection Lambda H))
    {root : Root}
    (hleaderSelection : data.IsComponentLeader
      (data.selection Lambda H) root)
    {q : ℕ} {K : Cluster}
    (hKLayer : K ∈ data.rootLayerVertices
      (data.selection Lambda H) root (q + 1))
    {selected : Edge} (hselected : selected ∈ data.selection Lambda H)
    (hselectedJoins : data.JoinsLayerToCluster
      (data.selection Lambda H) root q selected K) :
    ∀ other ∈ data.selection Lambda H,
      data.JoinsLayerToCluster
        (data.selection Lambda H) root q other K →
        other = selected := by
  intro other hother hotherJoins
  let selectedSubtype : {edge : Edge // edge ∈ data.selection Lambda H} :=
    ⟨selected, hselected⟩
  let otherSubtype : {edge : Edge // edge ∈ data.selection Lambda H} :=
    ⟨other, hother⟩
  have hselectedChild :=
    data.selectedEdgeOrientation_child_eq_of_joinsLayer_case1
      Lambda H hone hall hleaderSelection hKLayer selectedSubtype
        hselectedJoins
  have hotherChild :=
    data.selectedEdgeOrientation_child_eq_of_joinsLayer_case1
      Lambda H hone hall hleaderSelection hKLayer otherSubtype hotherJoins
  have hsubtype : otherSubtype = selectedSubtype :=
    data.selectedEdgeOrientation_child_injective Lambda H
      (hotherChild.trans hselectedChild.symm)
  exact congrArg Subtype.val hsubtype

omit [DecidableEq Edge] in
/-- Once clauses (1), (2), and (4) have reconstructed components and layers,
clause (3) says that the parent edge selected in `F = selection H` remains
the least parent candidate after the allowed edges of `G` are restored. -/
theorem isChosenParentEdge_original_of_nonforbidden_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (H G : Finset Edge) (hone : 1 ≤ Lambda)
    (hall : data.AllRootComponentsSmall Lambda (data.selection Lambda H))
    (hFG : data.selection Lambda H ⊆ G)
    (hnone : ∀ {edge : Edge}, edge ∈ G →
      ¬ data.IsForbidden (ForbiddenRegime.case1 hall) edge)
    {root : Root}
    (hleaderSelection : data.IsComponentLeader
      (data.selection Lambda H) root)
    {K : Cluster}
    (hKSelection : K ∈ data.rootComponentVertices
      (data.selection Lambda H) root)
    (hKNe : K ≠ data.rootCluster root)
    {selected : Edge}
    (hselectedH : data.IsChosenParentEdge H root K selected) :
    data.IsChosenParentEdge G root K selected := by
  let F := data.selection Lambda H
  have hnoH := data.no_oversized_of_allRootComponentsSmall_selection
    Lambda H hone hall
  have hcomponentH := data.rootComponent_selection_eq_of_no_oversized
    Lambda H hnoH root
  have hactiveH := data.activeFullLeader_original_of_case1
    Lambda H hone hall hleaderSelection
  have hKH : K ∈ data.rootComponentVertices H root := by
    rw [← hcomponentH]
    exact hKSelection
  have hKSelectedH : data.SelectedByRoot Lambda H root K :=
    Or.inl ⟨hactiveH, hKH⟩
  have hselectedF : selected ∈ F :=
    (data.mem_selection_iff Lambda H selected).mpr
      ⟨hselectedH.1.1, root, K, hKNe, hKSelectedH, hselectedH⟩
  rcases hselectedH.1.2 with
    ⟨parent, hparentConnects, hparentDistanceH⟩
  have hparentSelectedH : data.SelectedByRoot Lambda H root parent :=
    data.selectedByRoot_parent hKNe hKSelectedH hselectedH
      hparentConnects hparentDistanceH
  have hparentMetricH := data.rootDistance_selection_eq
    Lambda H root parent hparentSelectedH
  have hKMetricH := data.rootDistance_selection_eq
    Lambda H root K hKSelectedH
  change data.rootDistance F root parent =
    data.rootDistance H root parent at hparentMetricH
  change data.rootDistance F root K =
    data.rootDistance H root K at hKMetricH
  let q := data.rootDistance F root parent
  have hparentComponentF : parent ∈ data.rootComponentVertices F root := by
    rw [data.mem_rootComponentVertices_iff]
    exact data.selectedByRoot_sameComponent_selection
      Lambda H root parent hparentSelectedH
  have hparentLayerF : parent ∈ data.rootLayerVertices F root q :=
    (data.mem_rootLayerVertices_iff F root q parent).mpr
      ⟨hparentComponentF, rfl⟩
  have hKLayerF : K ∈ data.rootLayerVertices F root (q + 1) := by
    apply (data.mem_rootLayerVertices_iff F root (q + 1) K).mpr
    refine ⟨hKSelection, ?_⟩
    change data.rootDistance F root K =
      data.rootDistance F root parent + 1
    omega
  have hKDistanceF : data.rootDistance F root K = q + 1 :=
    ((data.mem_rootLayerVertices_iff F root (q + 1) K).mp
      hKLayerF).2
  have hselectedJoinsF : data.JoinsLayerToCluster F root q selected K :=
    ⟨parent, hparentLayerF, hparentConnects⟩
  have huniqueF := data.unique_selectionEdge_joinsLayer_case1
    Lambda H hone hall hleaderSelection hKLayerF hselectedF
      hselectedJoinsF
  have hcomponentG := data.rootComponentVertices_eq_of_nonforbidden_case1
    hall hFG hnone root
  have hKG : K ∈ data.rootComponentVertices G root := by
    rw [hcomponentG]
    exact hKSelection
  have hparentG : parent ∈ data.rootComponentVertices G root := by
    rw [hcomponentG]
    exact hparentComponentF
  have hparentMetricG := data.rootDistance_eq_of_nonforbidden_case1
    hall hFG hnone hleaderSelection hparentComponentF
  have hKMetricG := data.rootDistance_eq_of_nonforbidden_case1
    hall hFG hnone hleaderSelection hKSelection
  change data.rootDistance G root parent =
    data.rootDistance F root parent at hparentMetricG
  change data.rootDistance G root K =
    data.rootDistance F root K at hKMetricG
  refine ⟨⟨hFG hselectedF, parent, hparentConnects, ?_⟩, ?_⟩
  · rw [hparentMetricG, hKMetricG]
    exact ((data.mem_rootLayerVertices_iff F root (q + 1) K).mp
      hKLayerF).2.symm
  · intro other hotherCandidate
    by_contra hnotLe
    have hotherLt : other < selected := lt_of_not_ge hnotLe
    rcases hotherCandidate.2 with
      ⟨otherParent, hotherConnects, hotherDistanceG⟩
    have hsameG := data.sameComponentAt_of_mem_connects
      hotherCandidate.1 hotherConnects
    have hotherParentG : otherParent ∈
        data.rootComponentVertices G root :=
      data.rootComponentVertices_closed G root hKG hsameG.symm
    have hotherParentF : otherParent ∈
        data.rootComponentVertices F root := by
      rw [← hcomponentG]
      exact hotherParentG
    have hotherParentMetric := data.rootDistance_eq_of_nonforbidden_case1
      hall hFG hnone hleaderSelection hotherParentF
    change data.rootDistance G root otherParent =
      data.rootDistance F root otherParent at hotherParentMetric
    have hotherParentLayerF : otherParent ∈
        data.rootLayerVertices F root q := by
      apply (data.mem_rootLayerVertices_iff F root q otherParent).mpr
      refine ⟨hotherParentF, ?_⟩
      change data.rootDistance F root otherParent =
        data.rootDistance F root parent
      dsimp only [q] at hKDistanceF
      omega
    have hotherJoinsF : data.JoinsLayerToCluster F root q other K :=
      ⟨otherParent, hotherParentLayerF, hotherConnects⟩
    have hotherNotF : other ∉ F := by
      intro hotherF
      have hotherEq := huniqueF other hotherF hotherJoinsF
      subst other
      exact (lt_irrefl selected) hotherLt
    have hparentRegion : otherParent ∈ data.rootedComponentUnion F :=
      (data.mem_rootedComponentUnion_iff F otherParent).mpr
        ⟨root, hotherParentF⟩
    have hKRegion : K ∈ data.rootedComponentUnion F :=
      (data.mem_rootedComponentUnion_iff F K).mpr
        ⟨root, hKSelection⟩
    exact hnone hotherCandidate.1 <| Or.inr <| Or.inr <| Or.inl
      ⟨root, hleaderSelection, q, otherParent, hparentRegion,
        K, hKRegion, hotherParentLayerF, hKLayerF, hotherNotF,
        hotherConnects, selected, hselectedF, hselectedJoinsF,
        huniqueF, hotherLt⟩

omit [DecidableEq Edge] in
/-- Reverse equation (5.20) in Case 1, in pointwise forbidden-predicate
form.  Here `F` is kept definitionally as the concrete output
`selection Lambda H`; no generic forest assumption is substituted for that
range condition. -/
theorem selection_eq_of_subset_of_nonforbidden_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (H G : Finset Edge) (hone : 1 ≤ Lambda)
    (hall : data.AllRootComponentsSmall Lambda (data.selection Lambda H))
    (hFG : data.selection Lambda H ⊆ G)
    (hnone : ∀ {edge : Edge}, edge ∈ G →
      ¬ data.IsForbidden (ForbiddenRegime.case1 hall) edge) :
    data.selection Lambda G = data.selection Lambda H := by
  let F := data.selection Lambda H
  have hcomponentEq : ∀ root : Root,
      data.rootComponentVertices G root =
        data.rootComponentVertices F root := by
    intro root
    exact data.rootComponentVertices_eq_of_nonforbidden_case1
      hall hFG hnone root
  have hnoG : ∀ root : Root,
      ¬ data.IsOversizedLeader Lambda G root := by
    intro root hover
    have hsmall := hall root
    have hlarge := hover.2
    rw [hcomponentEq root] at hlarge
    exact (Nat.not_le_of_lt hsmall) hlarge
  apply Finset.Subset.antisymm
  · intro edge hedgeSelectionG
    rcases data.exists_chosenParent_of_mem_selection hedgeSelectionG with
      ⟨root, K, hKNe, hKSelectedG, hchosenG⟩
    have hleaderG : data.IsComponentLeader G root :=
      data.selectedByRoot_isComponentLeader hKSelectedG
    have hleaderF : data.IsComponentLeader F root :=
      data.componentLeader_of_subset hFG hleaderG
    have hKG := data.selectedByRoot_mem_component hKSelectedG
    have hKF : K ∈ data.rootComponentVertices F root := by
      rw [← hcomponentEq root]
      exact hKG
    have hnoH := data.no_oversized_of_allRootComponentsSmall_selection
      Lambda H hone hall
    have hcomponentH := data.rootComponent_selection_eq_of_no_oversized
      Lambda H hnoH root
    have hKH : K ∈ data.rootComponentVertices H root := by
      rw [← hcomponentH]
      exact hKF
    have hactiveH := data.activeFullLeader_original_of_case1
      Lambda H hone hall hleaderF
    have hKSelectedH : data.SelectedByRoot Lambda H root K :=
      Or.inl ⟨hactiveH, hKH⟩
    rcases data.exists_chosenParentEdge H root K hKH hKNe with
      ⟨selected, hselectedH⟩
    have hselectedG :=
      data.isChosenParentEdge_original_of_nonforbidden_case1
        Lambda H G hone hall hFG hnone hleaderF hKF hKNe hselectedH
    have hedgeEq : edge = selected :=
      data.chosenParentEdge_unique hchosenG hselectedG
    rw [hedgeEq]
    exact (data.mem_selection_iff Lambda H selected).mpr
      ⟨hselectedH.1.1, root, K, hKNe, hKSelectedH, hselectedH⟩
  · intro edge hedgeF
    change edge ∈ F at hedgeF
    rcases data.exists_chosenParent_of_mem_selection hedgeF with
      ⟨root, K, hKNe, hKSelectedH, hchosenH⟩
    have hleaderH : data.IsComponentLeader H root :=
      data.selectedByRoot_isComponentLeader hKSelectedH
    have hleaderF : data.IsComponentLeader F root :=
      data.componentLeader_of_subset
        (data.selection_subset Lambda H) hleaderH
    have hleaderG := data.isComponentLeader_original_of_nonforbidden_case1
      hall hFG hnone hleaderF
    have hKF : K ∈ data.rootComponentVertices F root := by
      rw [data.mem_rootComponentVertices_iff]
      exact data.selectedByRoot_sameComponent_selection
        Lambda H root K hKSelectedH
    have hKG : K ∈ data.rootComponentVertices G root := by
      rw [hcomponentEq root]
      exact hKF
    have hactiveG := data.isActiveFullLeader_of_no_oversized
      hleaderG hnoG
    have hKSelectedG : data.SelectedByRoot Lambda G root K :=
      Or.inl ⟨hactiveG, hKG⟩
    have hchosenG :=
      data.isChosenParentEdge_original_of_nonforbidden_case1
        Lambda H G hone hall hFG hnone hleaderF hKF hKNe hchosenH
    exact (data.mem_selection_iff Lambda G edge).mpr
      ⟨hFG hedgeF, root, K, hKNe, hKSelectedG, hchosenG⟩

omit [DecidableEq Edge] in
/-- Reverse equation (5.20), finite forbidden-set form, in Case 1. -/
theorem selection_eq_of_subset_of_disjoint_forbiddenSet_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E H G : Finset Edge) (hone : 1 ≤ Lambda)
    (hGE : G ⊆ E)
    (hall : data.AllRootComponentsSmall Lambda (data.selection Lambda H))
    (hFG : data.selection Lambda H ⊆ G)
    (hdisjoint : Disjoint
      (data.forbiddenSet E (ForbiddenRegime.case1 hall)) G) :
    data.selection Lambda G = data.selection Lambda H := by
  apply data.selection_eq_of_subset_of_nonforbidden_case1
    Lambda H G hone hall hFG
  intro edge hedgeG
  exact data.not_isForbidden_of_mem_of_disjoint
    E G (ForbiddenRegime.case1 hall) hGE hdisjoint hedgeG

omit [DecidableEq Edge] in
/-- Exact equation (5.20) in Case 1 for a named selected output. -/
theorem selection_eq_iff_subset_disjoint_forbiddenSet_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E H G : Finset Edge) (hone : 1 ≤ Lambda)
    (hGE : G ⊆ E)
    (hall : data.AllRootComponentsSmall Lambda (data.selection Lambda H)) :
    data.selection Lambda G = data.selection Lambda H ↔
      data.selection Lambda H ⊆ G ∧
        Disjoint
          (data.forbiddenSet E (ForbiddenRegime.case1 hall)) G := by
  constructor
  · intro hselection
    constructor
    · intro edge hedge
      apply data.selection_subset Lambda G
      rw [hselection]
      exact hedge
    · exact data.disjoint_forbiddenSet_case1_of_selection_eq
        Lambda E G (data.selection Lambda H) hone hselection hall
  · rintro ⟨hFG, hdisjoint⟩
    exact data.selection_eq_of_subset_of_disjoint_forbiddenSet_case1
      Lambda E H G hone hGE hall hFG hdisjoint

omit [DecidableEq Edge] in
/-- Exact equation (5.20), Case-1 form with a separately named range output
`F`. -/
theorem selection_eq_iff_named_subset_disjoint_forbiddenSet_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E H G F : Finset Edge) (hone : 1 ≤ Lambda)
    (hGE : G ⊆ E)
    (houtput : data.selection Lambda H = F)
    (hall : data.AllRootComponentsSmall Lambda F) :
    data.selection Lambda G = F ↔
      F ⊆ G ∧
        Disjoint
          (data.forbiddenSet E (ForbiddenRegime.case1 hall)) G := by
  subst F
  exact data.selection_eq_iff_subset_disjoint_forbiddenSet_case1
    Lambda E H G hone hGE hall

end

end RootedTruncatedPenroseData

end Boltzmann.Combinatorics
