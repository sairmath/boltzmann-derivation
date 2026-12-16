module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseMetric

/-!
# Fiber invariants of the rooted and truncated Penrose map

This file develops the two directions of equation (5.20) directly from the
six page-47 forbidden clauses.  It starts with the forward Case-1 direction:
an edge present in the original set `G` cannot satisfy any Case-1 forbidden
clause for the concrete output `F = selection Lambda G`.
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

omit [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root] in
/-- Membership in the union of rooted components exposes one root label. -/
theorem mem_rootedComponentUnion_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (cluster : Cluster) :
    cluster ∈ data.rootedComponentUnion F ↔
      ∃ root : Root, cluster ∈ data.rootComponentVertices F root := by
  classical
  simp [rootedComponentUnion]

omit [DecidableEq Edge] in
/-- In a Case-1 output, every selected-component leader is the corresponding
active full leader of the original graph. -/
theorem activeFullLeader_original_of_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (hone : 1 ≤ Lambda)
    (hall : data.AllRootComponentsSmall Lambda
      (data.selection Lambda G)) {root : Root}
    (hleaderSelection : data.IsComponentLeader
      (data.selection Lambda G) root) :
    data.IsActiveFullLeader Lambda G root := by
  have hno := data.no_oversized_of_allRootComponentsSmall_selection
    Lambda G hone hall
  have hleaderG :=
    data.componentLeader_original_of_selection_of_no_oversized
      Lambda G hno hleaderSelection
  exact data.isActiveFullLeader_of_no_oversized hleaderG hno

omit [DecidableEq Edge] in
/-- Forward (5.20), Case-1 clause (1): an edge of `G` cannot join two
different rooted components of its selected output. -/
theorem not_forbiddenClause1_case1_of_mem_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (hone : 1 ≤ Lambda)
    (hall : data.AllRootComponentsSmall Lambda
      (data.selection Lambda G)) {region : Finset Cluster} {edge : Edge}
    (hregion : region ⊆
      data.rootedComponentUnion (data.selection Lambda G))
    (hedgeG : edge ∈ G) :
    ¬ data.ForbiddenClause1Within
      (data.selection Lambda G) region edge := by
  have hno := data.no_oversized_of_allRootComponentsSmall_selection
    Lambda G hone hall
  rintro ⟨first, hfirstRegion, second, hsecondRegion,
    hnotSame, hconnects⟩
  have hfirstRooted := hregion hfirstRegion
  rcases (data.mem_rootedComponentUnion_iff
    (data.selection Lambda G) first).mp hfirstRooted with
    ⟨root, hfirstSelection⟩
  have hcomponentEq := data.rootComponent_selection_eq_of_no_oversized
    Lambda G hno root
  have hfirstG : first ∈ data.rootComponentVertices G root := by
    rw [← hcomponentEq]
    exact hfirstSelection
  have hsameG := data.sameComponentAt_of_mem_connects hedgeG hconnects
  have hsecondG : second ∈ data.rootComponentVertices G root :=
    data.rootComponentVertices_closed G root hfirstG hsameG
  have hsecondSelection : second ∈
      data.rootComponentVertices (data.selection Lambda G) root := by
    rw [hcomponentEq]
    exact hsecondG
  have hrootFirst := (data.mem_rootComponentVertices_iff
    (data.selection Lambda G) root first).mp hfirstSelection
  have hrootSecond := (data.mem_rootComponentVertices_iff
    (data.selection Lambda G) root second).mp hsecondSelection
  exact hnotSame
    (Relation.EqvGen.trans _ _ _ hrootFirst.symm hrootSecond)

omit [DecidableEq Edge] in
/-- Forward (5.20), Case-1 clause (2): a `G`-edge cannot connect selected
BFS layers whose indices differ by at least two. -/
theorem not_forbiddenClause2_case1_of_mem_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (hone : 1 ≤ Lambda)
    (hall : data.AllRootComponentsSmall Lambda
      (data.selection Lambda G)) {region : Finset Cluster} {edge : Edge}
    (hedgeG : edge ∈ G) :
    ¬ data.ForbiddenClause2Within
      (data.selection Lambda G) region edge := by
  rintro ⟨root, hleaderSelection, q, q', first, _, second, _,
    hfirstLayer, hsecondLayer, hgap, hconnects⟩
  have hactive := data.activeFullLeader_original_of_case1
    Lambda G hone hall hleaderSelection
  have hno := data.no_oversized_of_allRootComponentsSmall_selection
    Lambda G hone hall
  have hcomponentEq := data.rootComponent_selection_eq_of_no_oversized
    Lambda G hno root
  have hfirstLayerData := (data.mem_rootLayerVertices_iff
    (data.selection Lambda G) root q first).mp hfirstLayer
  have hsecondLayerData := (data.mem_rootLayerVertices_iff
    (data.selection Lambda G) root q' second).mp hsecondLayer
  have hfirstG : first ∈ data.rootComponentVertices G root := by
    rw [← hcomponentEq]
    exact hfirstLayerData.1
  have hsecondG : second ∈ data.rootComponentVertices G root := by
    rw [← hcomponentEq]
    exact hsecondLayerData.1
  have hfirstSelected : data.SelectedByRoot Lambda G root first :=
    Or.inl ⟨hactive, hfirstG⟩
  have hsecondSelected : data.SelectedByRoot Lambda G root second :=
    Or.inl ⟨hactive, hsecondG⟩
  have hfirstMetric := data.rootDistance_selection_eq
    Lambda G root first hfirstSelected
  have hsecondMetric := data.rootDistance_selection_eq
    Lambda G root second hsecondSelected
  by_cases heq : first = second
  · subst second
    omega
  · have hadjacent : (data.graphAt G).simpleGraph.Adj first second :=
      ((data.graphAt G).simpleGraph_adj first second).mpr
        ⟨heq, ⟨⟨edge, hedgeG⟩, hconnects⟩⟩
    have hdiff := hadjacent.diff_dist_adj (u := data.rootCluster root)
    change data.rootDistance G root second =
        data.rootDistance G root first ∨
      data.rootDistance G root second =
          data.rootDistance G root first + 1 ∨
      data.rootDistance G root second =
          data.rootDistance G root first - 1 at hdiff
    omega

omit [DecidableEq Edge] in
/-- Forward (5.20), Case-1 clause (3): if an earlier `G`-edge reached `K`
from the preceding layer, the algorithm would have chosen it instead of the
unique displayed selected edge. -/
theorem not_forbiddenClause3_case1_of_mem_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (hone : 1 ≤ Lambda)
    (hall : data.AllRootComponentsSmall Lambda
      (data.selection Lambda G)) {region : Finset Cluster} {edge : Edge}
    (hedgeG : edge ∈ G) :
    ¬ data.ForbiddenClause3Within
      (data.selection Lambda G) region edge := by
  rintro ⟨root, hleaderSelection, q, Q, _, K, _, hQLayer,
    hKLayer, _, hconnects, selected, hselectedF, hselectedJoins,
    hunique, hedgeEarlier⟩
  have hactive := data.activeFullLeader_original_of_case1
    Lambda G hone hall hleaderSelection
  have hno := data.no_oversized_of_allRootComponentsSmall_selection
    Lambda G hone hall
  have hcomponentEq := data.rootComponent_selection_eq_of_no_oversized
    Lambda G hno root
  have hQData := (data.mem_rootLayerVertices_iff
    (data.selection Lambda G) root q Q).mp hQLayer
  have hKData := (data.mem_rootLayerVertices_iff
    (data.selection Lambda G) root (q + 1) K).mp hKLayer
  have hQG : Q ∈ data.rootComponentVertices G root := by
    rw [← hcomponentEq]
    exact hQData.1
  have hKG : K ∈ data.rootComponentVertices G root := by
    rw [← hcomponentEq]
    exact hKData.1
  have hQSelected : data.SelectedByRoot Lambda G root Q :=
    Or.inl ⟨hactive, hQG⟩
  have hKSelected : data.SelectedByRoot Lambda G root K :=
    Or.inl ⟨hactive, hKG⟩
  have hQMetric := data.rootDistance_selection_eq
    Lambda G root Q hQSelected
  have hKMetric := data.rootDistance_selection_eq
    Lambda G root K hKSelected
  have hKNe : K ≠ data.rootCluster root := by
    intro hroot
    subst K
    have hzero : data.rootDistance (data.selection Lambda G) root
        (data.rootCluster root) = 0 := by
      simp [rootDistance]
    omega
  rcases data.exists_chosenParentEdge G root K hKG hKNe with
    ⟨chosen, hchosen⟩
  have hchosenF : chosen ∈ data.selection Lambda G :=
    (data.mem_selection_iff Lambda G chosen).mpr
      ⟨hchosen.1.1, root, K, hKNe, hKSelected, hchosen⟩
  rcases hchosen.1.2 with
    ⟨parent, hparentConnects, hparentDistance⟩
  have hparentSelected : data.SelectedByRoot Lambda G root parent :=
    data.selectedByRoot_parent hKNe hKSelected hchosen
      hparentConnects hparentDistance
  have hparentMetric := data.rootDistance_selection_eq
    Lambda G root parent hparentSelected
  have hparentComponentSelection : parent ∈
      data.rootComponentVertices (data.selection Lambda G) root := by
    rw [data.mem_rootComponentVertices_iff]
    exact data.selectedByRoot_sameComponent_selection
      Lambda G root parent hparentSelected
  have hparentLayer : parent ∈ data.rootLayerVertices
      (data.selection Lambda G) root q :=
    (data.mem_rootLayerVertices_iff
      (data.selection Lambda G) root q parent).mpr
      ⟨hparentComponentSelection, by omega⟩
  have hchosenJoins : data.JoinsLayerToCluster
      (data.selection Lambda G) root q chosen K :=
    ⟨parent, hparentLayer, hparentConnects⟩
  have hchosenEq : chosen = selected :=
    hunique chosen hchosenF hchosenJoins
  have hedgeCandidate : data.IsParentCandidate G root K edge :=
    ⟨hedgeG, Q, hconnects, by omega⟩
  have hselectedLe : chosen ≤ edge := hchosen.2 edge hedgeCandidate
  have hedgeLtChosen : edge < chosen := by
    rw [hchosenEq]
    exact hedgeEarlier
  exact (not_lt_of_ge hselectedLe) hedgeLtChosen

omit [DecidableEq Edge] in
/-- Forward (5.20), Case-1 clause (4): a `G`-edge from a rooted selected
component cannot end outside every rooted selected component. -/
theorem not_forbiddenClause4_case1_of_mem_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (hone : 1 ≤ Lambda)
    (hall : data.AllRootComponentsSmall Lambda
      (data.selection Lambda G)) {edge : Edge}
    (hedgeG : edge ∈ G) :
    ¬ data.ForbiddenClause4 (data.selection Lambda G) edge := by
  have hno := data.no_oversized_of_allRootComponentsSmall_selection
    Lambda G hone hall
  rintro ⟨root, inside, hinside, outside, houtside, hconnects⟩
  have hcomponentEq := data.rootComponent_selection_eq_of_no_oversized
    Lambda G hno root
  have hinsideG : inside ∈ data.rootComponentVertices G root := by
    rw [← hcomponentEq]
    exact hinside
  have hsameG := data.sameComponentAt_of_mem_connects hedgeG hconnects
  have houtsideG : outside ∈ data.rootComponentVertices G root :=
    data.rootComponentVertices_closed G root hinsideG hsameG
  have houtsideSelection : outside ∈
      data.rootComponentVertices (data.selection Lambda G) root := by
    rw [hcomponentEq]
    exact houtsideG
  exact houtside root houtsideSelection

omit [DecidableEq Edge] in
/-- Forward equation (5.20) in Case 1: the exact page-47 forbidden predicate
contains no edge of the original preimage `G`. -/
theorem not_isForbidden_case1_of_mem_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (hone : 1 ≤ Lambda)
    (hall : data.AllRootComponentsSmall Lambda
      (data.selection Lambda G)) {edge : Edge} (hedgeG : edge ∈ G) :
    ¬ data.IsForbidden (ForbiddenRegime.case1 hall) edge := by
  rintro (hclause1 | hclause2 | hclause3 | hclause4)
  · exact data.not_forbiddenClause1_case1_of_mem_original
      Lambda G hone hall (fun _ h => h) hedgeG hclause1
  · exact data.not_forbiddenClause2_case1_of_mem_original
      Lambda G hone hall hedgeG hclause2
  · exact data.not_forbiddenClause3_case1_of_mem_original
      Lambda G hone hall hedgeG hclause3
  · exact data.not_forbiddenClause4_case1_of_mem_original
      Lambda G hone hall hedgeG hclause4

omit [DecidableEq Edge] in
/-- Forward equation (5.20), finite-set form, in Case 1. -/
theorem disjoint_forbiddenSet_original_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E G : Finset Edge) (hone : 1 ≤ Lambda)
    (hall : data.AllRootComponentsSmall Lambda
      (data.selection Lambda G)) :
    Disjoint (data.forbiddenSet E (ForbiddenRegime.case1 hall)) G := by
  rw [Finset.disjoint_left]
  intro edge hedgeForbidden hedgeG
  have hforbidden :=
    (data.mem_forbiddenSet_iff E (ForbiddenRegime.case1 hall) edge).mp
      hedgeForbidden |>.2
  exact data.not_isForbidden_case1_of_mem_original
    Lambda G hone hall hedgeG hforbidden

omit [DecidableEq Edge] in
/-- Forward equation (5.20), Case-1 form with an explicitly named output
`F = pi(G)`. -/
theorem not_isForbidden_case1_of_selection_eq
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G F : Finset Edge) (hone : 1 ≤ Lambda)
    (hselection : data.selection Lambda G = F)
    (hall : data.AllRootComponentsSmall Lambda F)
    {edge : Edge} (hedgeG : edge ∈ G) :
    ¬ data.IsForbidden (ForbiddenRegime.case1 hall) edge := by
  subst F
  exact data.not_isForbidden_case1_of_mem_original
    Lambda G hone hall hedgeG

omit [DecidableEq Edge] in
/-- Forward equation (5.20), finite-set Case-1 form with an explicitly named
output. -/
theorem disjoint_forbiddenSet_case1_of_selection_eq
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E G F : Finset Edge) (hone : 1 ≤ Lambda)
    (hselection : data.selection Lambda G = F)
    (hall : data.AllRootComponentsSmall Lambda F) :
    Disjoint (data.forbiddenSet E (ForbiddenRegime.case1 hall)) G := by
  rw [Finset.disjoint_left]
  intro edge hedgeForbidden hedgeG
  exact data.not_isForbidden_case1_of_selection_eq
    Lambda G F hone hselection hall hedgeG
      ((data.mem_forbiddenSet_iff E
        (ForbiddenRegime.case1 hall) edge).mp hedgeForbidden).2

omit [DecidableEq Edge] in
/-- Before the Case-2 stopping component, connectivity in the original graph
is already connectivity in the selected graph. -/
theorem sameComponent_selection_of_mem_componentsBefore_of_same_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {G : Finset Edge} {r0 : Root}
    (hfirstOversized : data.IsFirstOversizedLeader Lambda G r0)
    {first second : Cluster}
    (hfirst : first ∈
      data.componentsBefore (data.selection Lambda G) r0)
    (hsame : data.SameComponentAt G first second) :
    data.SameComponentAt (data.selection Lambda G) first second := by
  classical
  rw [componentsBefore, Finset.mem_biUnion] at hfirst
  rcases hfirst with ⟨root, hroot, hfirstSelection⟩
  have hrootLt : root < r0 := (Finset.mem_filter.mp hroot).2
  have hcomponentEq :=
    data.rootComponent_selection_eq_of_lt_firstOversized
      hfirstOversized hrootLt
  have hfirstG : first ∈ data.rootComponentVertices G root := by
    rw [← hcomponentEq]
    exact hfirstSelection
  have hsecondG : second ∈ data.rootComponentVertices G root :=
    data.rootComponentVertices_closed G root hfirstG hsame
  have hsecondSelection : second ∈
      data.rootComponentVertices (data.selection Lambda G) root := by
    rw [hcomponentEq]
    exact hsecondG
  have hrootFirst := (data.mem_rootComponentVertices_iff
    (data.selection Lambda G) root first).mp hfirstSelection
  have hrootSecond := (data.mem_rootComponentVertices_iff
    (data.selection Lambda G) root second).mp hsecondSelection
  exact Relation.EqvGen.trans _ _ _ hrootFirst.symm hrootSecond

omit [DecidableEq Edge] in
/-- Inside the Case-2 operated region `Cl_F(<= r0)`, any original
connectivity between two displayed clusters is already present in the
selected graph. -/
theorem sameComponent_selection_of_mem_componentsThrough_of_same_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {G : Finset Edge} {r0 : Root}
    (hfirstOversized : data.IsFirstOversizedLeader Lambda G r0)
    {first second : Cluster}
    (hfirst : first ∈
      data.componentsThrough (data.selection Lambda G) r0)
    (hsecond : second ∈
      data.componentsThrough (data.selection Lambda G) r0)
    (hsame : data.SameComponentAt G first second) :
    data.SameComponentAt (data.selection Lambda G) first second := by
  rw [componentsThrough, Finset.mem_union] at hfirst hsecond
  rcases hfirst with hfirstBefore | hfirstR0
  · exact data.sameComponent_selection_of_mem_componentsBefore_of_same_original
      hfirstOversized hfirstBefore hsame
  · rcases hsecond with hsecondBefore | hsecondR0
    · exact (data.sameComponent_selection_of_mem_componentsBefore_of_same_original
        hfirstOversized hsecondBefore hsame.symm).symm
    · have hrootFirst := (data.mem_rootComponentVertices_iff
        (data.selection Lambda G) r0 first).mp hfirstR0
      have hrootSecond := (data.mem_rootComponentVertices_iff
        (data.selection Lambda G) r0 second).mp hsecondR0
      exact Relation.EqvGen.trans _ _ _ hrootFirst.symm hrootSecond

omit [DecidableEq Edge] in
/-- An actually operated component leader appearing in the Case-2 region is
either a full leader before `r0` or `r0` itself.  In both cases every cluster
of its selected component is reached by that same original root. -/
theorem selectedByRoot_original_of_case2_operated_component
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda G))
    {root : Root} (hleaderSelection : data.IsComponentLeader
      (data.selection Lambda G) root)
    {cluster : Cluster}
    (hclusterThrough : cluster ∈
      data.componentsThrough (data.selection Lambda G) boundary.r0)
    (hclusterComponent : cluster ∈
      data.rootComponentVertices (data.selection Lambda G) root) :
    data.SelectedByRoot Lambda G root cluster := by
  have hfirstOriginal :=
    data.firstOversizedLeader_original_of_case2_selection
      Lambda G boundary
  have hrootClusterThrough : data.rootCluster root ∈
      data.componentsThrough (data.selection Lambda G) boundary.r0 := by
    have hrootClusterSame := (data.mem_rootComponentVertices_iff
      (data.selection Lambda G) root cluster).mp hclusterComponent
    exact data.componentsThrough_closed
      (data.selection Lambda G) boundary.r0 hclusterThrough
        hrootClusterSame.symm
  rw [componentsThrough, Finset.mem_union] at hrootClusterThrough
  rcases hrootClusterThrough with hrootBefore | hrootR0
  · classical
    rw [componentsBefore, Finset.mem_biUnion] at hrootBefore
    rcases hrootBefore with ⟨prior, hprior, hrootInPrior⟩
    have hpriorLt : prior < boundary.r0 :=
      (Finset.mem_filter.mp hprior).2
    have hsameSelection : data.SameComponentAt
        (data.selection Lambda G)
        (data.rootCluster prior) (data.rootCluster root) :=
      (data.mem_rootComponentVertices_iff
        (data.selection Lambda G) prior
        (data.rootCluster root)).mp hrootInPrior
    have hrootLePrior : root ≤ prior :=
      data.componentLeader_le_of_same hleaderSelection
        hsameSelection.symm
    have hrootLt : root < boundary.r0 := hrootLePrior.trans_lt hpriorLt
    have hcomponentEq :=
      data.rootComponent_selection_eq_of_lt_firstOversized
        hfirstOriginal hrootLt
    have hleaderOriginal : data.IsComponentLeader G root := by
      intro earlier hearlier hsameOriginal
      have hearlierG : data.rootCluster earlier ∈
          data.rootComponentVertices G root :=
        (data.mem_rootComponentVertices_iff G root
          (data.rootCluster earlier)).mpr hsameOriginal.symm
      have hearlierSelection : data.rootCluster earlier ∈
          data.rootComponentVertices (data.selection Lambda G) root := by
        rw [hcomponentEq]
        exact hearlierG
      exact hleaderSelection earlier hearlier
        ((data.mem_rootComponentVertices_iff
          (data.selection Lambda G) root
          (data.rootCluster earlier)).mp hearlierSelection).symm
    have hnotOversized :
        ¬ data.IsOversizedLeader Lambda G root :=
      hfirstOriginal.2 root hrootLt
    have hactive : data.IsActiveFullLeader Lambda G root := by
      refine ⟨hleaderOriginal,
        Nat.lt_of_not_ge (fun hlarge ↦
          hnotOversized ⟨hleaderOriginal, hlarge⟩), ?_⟩
      intro earlier hearlier
      exact hfirstOriginal.2 earlier (hearlier.trans hrootLt)
    apply Or.inl
    refine ⟨hactive, ?_⟩
    rw [← hcomponentEq]
    exact hclusterComponent
  · have hsameSelection := (data.mem_rootComponentVertices_iff
      (data.selection Lambda G) boundary.r0
      (data.rootCluster root)).mp hrootR0
    have hrootEq : root = boundary.r0 :=
      data.componentLeader_eq_of_same hleaderSelection
        boundary.firstOversized.1.1 hsameSelection.symm
    subst root
    apply Or.inr
    refine ⟨hfirstOriginal, ?_⟩
    rw [← data.rootComponent_selection_eq_of_firstOversizedLeader
      Lambda G boundary.r0 hfirstOriginal]
    exact hclusterComponent

omit [DecidableEq Edge] in
/-- Forward (5.20), Case-2 clause (1) inside `Cl_F(<= r0)`. -/
theorem not_forbiddenClause1_case2_of_mem_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda G)) {edge : Edge}
    (hedgeG : edge ∈ G) :
    ¬ data.ForbiddenClause1Within (data.selection Lambda G)
      (data.componentsThrough (data.selection Lambda G) boundary.r0)
      edge := by
  have hfirstOriginal :=
    data.firstOversizedLeader_original_of_case2_selection
      Lambda G boundary
  rintro ⟨first, hfirst, second, hsecond, hnotSame, hconnects⟩
  exact hnotSame
    (data.sameComponent_selection_of_mem_componentsThrough_of_same_original
      hfirstOriginal hfirst hsecond
      (data.sameComponentAt_of_mem_connects hedgeG hconnects))

omit [DecidableEq Edge] in
/-- Forward (5.20), Case-2 clause (2) inside `Cl_F(<= r0)`: exact metric
preservation for each operated root excludes a gap of two BFS layers. -/
theorem not_forbiddenClause2_case2_of_mem_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda G)) {edge : Edge}
    (hedgeG : edge ∈ G) :
    ¬ data.ForbiddenClause2Within (data.selection Lambda G)
      (data.componentsThrough (data.selection Lambda G) boundary.r0)
      edge := by
  rintro ⟨root, hleaderSelection, q, q', first, hfirstThrough,
    second, hsecondThrough, hfirstLayer, hsecondLayer, hgap,
    hconnects⟩
  have hfirstData := (data.mem_rootLayerVertices_iff
    (data.selection Lambda G) root q first).mp hfirstLayer
  have hsecondData := (data.mem_rootLayerVertices_iff
    (data.selection Lambda G) root q' second).mp hsecondLayer
  have hfirstSelected :=
    data.selectedByRoot_original_of_case2_operated_component
      Lambda G boundary hleaderSelection hfirstThrough hfirstData.1
  have hsecondSelected :=
    data.selectedByRoot_original_of_case2_operated_component
      Lambda G boundary hleaderSelection hsecondThrough hsecondData.1
  have hfirstMetric := data.rootDistance_selection_eq
    Lambda G root first hfirstSelected
  have hsecondMetric := data.rootDistance_selection_eq
    Lambda G root second hsecondSelected
  by_cases heq : first = second
  · subst second
    omega
  · have hadjacent : (data.graphAt G).simpleGraph.Adj first second :=
      ((data.graphAt G).simpleGraph_adj first second).mpr
        ⟨heq, ⟨⟨edge, hedgeG⟩, hconnects⟩⟩
    have hdiff := hadjacent.diff_dist_adj (u := data.rootCluster root)
    change data.rootDistance G root second =
        data.rootDistance G root first ∨
      data.rootDistance G root second =
          data.rootDistance G root first + 1 ∨
      data.rootDistance G root second =
          data.rootDistance G root first - 1 at hdiff
    omega

omit [DecidableEq Edge] in
/-- Forward (5.20), Case-2 clause (3) inside `Cl_F(<= r0)`: an earlier
original edge would be the selected parent edge instead. -/
theorem not_forbiddenClause3_case2_of_mem_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda G)) {edge : Edge}
    (hedgeG : edge ∈ G) :
    ¬ data.ForbiddenClause3Within (data.selection Lambda G)
      (data.componentsThrough (data.selection Lambda G) boundary.r0)
      edge := by
  rintro ⟨root, hleaderSelection, q, Q, hQThrough, K, hKThrough,
    hQLayer, hKLayer, _, hconnects, selected, hselectedF,
    hselectedJoins, hunique, hedgeEarlier⟩
  have hQData := (data.mem_rootLayerVertices_iff
    (data.selection Lambda G) root q Q).mp hQLayer
  have hKData := (data.mem_rootLayerVertices_iff
    (data.selection Lambda G) root (q + 1) K).mp hKLayer
  have hQSelected :=
    data.selectedByRoot_original_of_case2_operated_component
      Lambda G boundary hleaderSelection hQThrough hQData.1
  have hKSelected :=
    data.selectedByRoot_original_of_case2_operated_component
      Lambda G boundary hleaderSelection hKThrough hKData.1
  have hQMetric := data.rootDistance_selection_eq
    Lambda G root Q hQSelected
  have hKMetric := data.rootDistance_selection_eq
    Lambda G root K hKSelected
  have hKNe : K ≠ data.rootCluster root := by
    intro hroot
    subst K
    have hzero : data.rootDistance (data.selection Lambda G) root
        (data.rootCluster root) = 0 := by
      simp [rootDistance]
    omega
  have hKG := data.selectedByRoot_mem_component hKSelected
  rcases data.exists_chosenParentEdge G root K hKG hKNe with
    ⟨chosen, hchosen⟩
  have hchosenF : chosen ∈ data.selection Lambda G :=
    (data.mem_selection_iff Lambda G chosen).mpr
      ⟨hchosen.1.1, root, K, hKNe, hKSelected, hchosen⟩
  rcases hchosen.1.2 with
    ⟨parent, hparentConnects, hparentDistance⟩
  have hparentSelected : data.SelectedByRoot Lambda G root parent :=
    data.selectedByRoot_parent hKNe hKSelected hchosen
      hparentConnects hparentDistance
  have hparentMetric := data.rootDistance_selection_eq
    Lambda G root parent hparentSelected
  have hparentComponentSelection : parent ∈
      data.rootComponentVertices (data.selection Lambda G) root := by
    rw [data.mem_rootComponentVertices_iff]
    exact data.selectedByRoot_sameComponent_selection
      Lambda G root parent hparentSelected
  have hparentLayer : parent ∈ data.rootLayerVertices
      (data.selection Lambda G) root q :=
    (data.mem_rootLayerVertices_iff
      (data.selection Lambda G) root q parent).mpr
      ⟨hparentComponentSelection, by omega⟩
  have hchosenJoins : data.JoinsLayerToCluster
      (data.selection Lambda G) root q chosen K :=
    ⟨parent, hparentLayer, hparentConnects⟩
  have hchosenEq : chosen = selected :=
    hunique chosen hchosenF hchosenJoins
  have hedgeCandidate : data.IsParentCandidate G root K edge :=
    ⟨hedgeG, Q, hconnects, by omega⟩
  have hselectedLe : chosen ≤ edge := hchosen.2 edge hedgeCandidate
  have hedgeLtChosen : edge < chosen := by
    rw [hchosenEq]
    exact hedgeEarlier
  exact (not_lt_of_ge hselectedLe) hedgeLtChosen

omit [DecidableEq Edge] in
/-- Forward (5.20), Case-2 clause (5), combining the exact restrictions of
clauses (1)--(3) to `Cl_F(<= r0)`. -/
theorem not_forbiddenClause5_case2_of_mem_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda G)) {edge : Edge}
    (hedgeG : edge ∈ G) :
    ¬ data.ForbiddenClause5 boundary edge := by
  rintro (hclause1 | hclause2 | hclause3)
  · exact data.not_forbiddenClause1_case2_of_mem_original
      Lambda G boundary hedgeG hclause1
  · exact data.not_forbiddenClause2_case2_of_mem_original
      Lambda G boundary hedgeG hclause2
  · exact data.not_forbiddenClause3_case2_of_mem_original
      Lambda G boundary hedgeG hclause3

omit [DecidableEq Edge] in
/-- If an edge is the least parent edge in the selected graph for a reached
cluster, then it is already the least parent edge in the original graph.
Any smaller original candidate would itself have been selected. -/
theorem chosenParentEdge_original_of_selection
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) {root : Root} {cluster : Cluster}
    {edge : Edge} (hselected : data.SelectedByRoot Lambda G root cluster)
    (hchosenSelection : data.IsChosenParentEdge
      (data.selection Lambda G) root cluster edge) :
    data.IsChosenParentEdge G root cluster edge := by
  have hclusterMetric := data.rootDistance_selection_eq
    Lambda G root cluster hselected
  rcases hchosenSelection.1.2 with
    ⟨selectionParent, hselectionConnects, hselectionDistance⟩
  have hselectionParentSame : data.SameComponentAt
      (data.selection Lambda G) cluster selectionParent :=
    (data.sameComponentAt_of_mem_connects
      hchosenSelection.1.1 hselectionConnects).symm
  have hselectionParentSelected :
      data.SelectedByRoot Lambda G root selectionParent :=
    (data.selectedByRoot_iff_of_sameComponent_selection
      Lambda G hselectionParentSame root).mp hselected
  have hselectionParentMetric := data.rootDistance_selection_eq
    Lambda G root selectionParent hselectionParentSelected
  have hedgeCandidateOriginal : data.IsParentCandidate
      G root cluster edge :=
    ⟨data.selection_subset Lambda G hchosenSelection.1.1,
      selectionParent, hselectionConnects, by omega⟩
  have hclusterNe : cluster ≠ data.rootCluster root := by
    intro hroot
    subst cluster
    have hzero : data.rootDistance (data.selection Lambda G) root
        (data.rootCluster root) = 0 := by
      simp [rootDistance]
    omega
  have hclusterComponent := data.selectedByRoot_mem_component hselected
  rcases data.exists_chosenParentEdge G root cluster
      hclusterComponent hclusterNe with ⟨original, horiginal⟩
  rcases horiginal.1.2 with
    ⟨originalParent, horiginalConnects, horiginalDistance⟩
  have horiginalParentSelected :
      data.SelectedByRoot Lambda G root originalParent :=
    data.selectedByRoot_parent hclusterNe hselected horiginal
      horiginalConnects horiginalDistance
  have horiginalParentMetric := data.rootDistance_selection_eq
    Lambda G root originalParent horiginalParentSelected
  have horiginalSelection : original ∈ data.selection Lambda G :=
    (data.mem_selection_iff Lambda G original).mpr
      ⟨horiginal.1.1, root, cluster, hclusterNe, hselected, horiginal⟩
  have horiginalCandidateSelection : data.IsParentCandidate
      (data.selection Lambda G) root cluster original :=
    ⟨horiginalSelection, originalParent, horiginalConnects, by omega⟩
  have hedgeLeOriginal : edge ≤ original :=
    hchosenSelection.2 original horiginalCandidateSelection
  have horiginalLeEdge : original ≤ edge :=
    horiginal.2 edge hedgeCandidateOriginal
  have hedgeEq : edge = original := le_antisymm hedgeLeOriginal horiginalLeEdge
  rw [hedgeEq]
  exact horiginal

omit [DecidableEq Edge] in
/-- The Case-2 boundary's displayed last cluster was reached from the same
first oversized leader in the original graph. -/
theorem case2_lastCluster_selected_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda G)) :
    data.SelectedByRoot Lambda G boundary.r0 boundary.lastCluster := by
  have hlastData := (data.mem_rootLayerVertices_iff
    (data.selection Lambda G) boundary.r0 boundary.q0
    boundary.lastCluster).mp boundary.lastCluster_mem
  have hlastThrough : boundary.lastCluster ∈
      data.componentsThrough (data.selection Lambda G) boundary.r0 := by
    rw [componentsThrough, Finset.mem_union]
    exact Or.inr hlastData.1
  exact data.selectedByRoot_original_of_case2_operated_component
    Lambda G boundary boundary.firstOversized.1.1
      hlastThrough hlastData.1

omit [DecidableEq Edge] in
/-- Every original non-root cluster strictly preceding the Case-2 boundary
cluster lies among the first `Lambda` discoveries and hence in the selected
`r0` component. -/
theorem mem_rootComponent_selection_of_precedes_case2_last
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda G)) {cluster : Cluster}
    (hclusterG : cluster ∈ data.rootComponentVertices G boundary.r0)
    (hclusterNe : cluster ≠ data.rootCluster boundary.r0)
    (hprecedes : data.DiscoveryPrecedes G boundary.r0
      cluster boundary.lastCluster) :
    cluster ∈ data.rootComponentVertices
      (data.selection Lambda G) boundary.r0 := by
  classical
  have hfirstOriginal :=
    data.firstOversizedLeader_original_of_case2_selection
      Lambda G boundary
  have hcomponentEq :=
    data.rootComponent_selection_eq_of_firstOversizedLeader
      Lambda G boundary.r0 hfirstOriginal
  have hlastSelectionComponent :=
    (data.mem_rootLayerVertices_iff
      (data.selection Lambda G) boundary.r0 boundary.q0
      boundary.lastCluster).mp boundary.lastCluster_mem |>.1
  have hlastTruncated : boundary.lastCluster ∈
      data.truncatedRootComponentVertices Lambda G boundary.r0 := by
    rw [← hcomponentEq]
    exact hlastSelectionComponent
  have hlastRank : data.discoveryIndex G boundary.r0
      boundary.lastCluster < Lambda - 1 := by
    rw [truncatedRootComponentVertices] at hlastTruncated
    rcases Finset.mem_insert.mp hlastTruncated with hroot | hfiltered
    · exact False.elim (boundary.lastCluster_ne_root hroot)
    · exact (Finset.mem_filter.mp hfiltered).2
  have hclusterRank : data.discoveryIndex G boundary.r0 cluster <
      data.discoveryIndex G boundary.r0 boundary.lastCluster :=
    data.discoveryIndex_lt_of_precedes G boundary.r0 hclusterG
      hclusterNe hprecedes
  rw [hcomponentEq, truncatedRootComponentVertices]
  apply Finset.mem_insert.mpr
  apply Or.inr
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_erase.mpr ⟨hclusterNe, hclusterG⟩,
    hclusterRank.trans hlastRank⟩

omit [DecidableEq Edge] in
/-- All original clusters at strictly smaller root distance than the
boundary cluster were exhausted before Case 2 stopped. -/
theorem mem_rootComponent_selection_of_distance_lt_case2_last
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda G)) {cluster : Cluster}
    (hclusterG : cluster ∈ data.rootComponentVertices G boundary.r0)
    (hdistance : data.rootDistance G boundary.r0 cluster < boundary.q0) :
    cluster ∈ data.rootComponentVertices
      (data.selection Lambda G) boundary.r0 := by
  by_cases hclusterRoot : cluster = data.rootCluster boundary.r0
  · subst cluster
    exact data.rootCluster_mem_rootComponentVertices
      (data.selection Lambda G) boundary.r0
  · have hlastSelected :=
      data.case2_lastCluster_selected_original Lambda G boundary
    have hlastMetric := data.rootDistance_selection_eq
      Lambda G boundary.r0 boundary.lastCluster hlastSelected
    have hlastDistance := (data.mem_rootLayerVertices_iff
      (data.selection Lambda G) boundary.r0 boundary.q0
      boundary.lastCluster).mp boundary.lastCluster_mem |>.2
    apply data.mem_rootComponent_selection_of_precedes_case2_last
      Lambda G boundary hclusterG hclusterRoot
    exact Or.inl (by omega)

omit [DecidableEq Edge] in
/-- Forward (5.20), Case-2 clause (6).  An original edge cannot reach from
outside `Cl_F(<= r0)` into a previous component, an exhausted lower layer,
or the boundary layer earlier than `o0`. -/
theorem not_forbiddenClause6_case2_of_mem_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda G)) {edge : Edge}
    (hedgeG : edge ∈ G) :
    ¬ data.ForbiddenClause6 boundary edge := by
  rintro ⟨outside, houtside, Q, hconnects,
    hQBefore | hQLower | hQBoundary⟩
  · have hfirstOriginal :=
      data.firstOversizedLeader_original_of_case2_selection
        Lambda G boundary
    have hsameG := data.sameComponentAt_of_mem_connects hedgeG hconnects
    have hsameSelection :=
      data.sameComponent_selection_of_mem_componentsBefore_of_same_original
        hfirstOriginal hQBefore hsameG.symm
    have hQThrough : Q ∈ data.componentsThrough
        (data.selection Lambda G) boundary.r0 := by
      rw [componentsThrough, Finset.mem_union]
      exact Or.inl hQBefore
    exact houtside (data.componentsThrough_closed
      (data.selection Lambda G) boundary.r0 hQThrough hsameSelection)
  · rcases hQLower with ⟨q, hq, hQLayer⟩
    have hQData := (data.mem_rootLayerVertices_iff
      (data.selection Lambda G) boundary.r0 q Q).mp hQLayer
    have hQThrough : Q ∈ data.componentsThrough
        (data.selection Lambda G) boundary.r0 := by
      rw [componentsThrough, Finset.mem_union]
      exact Or.inr hQData.1
    have hQSelected :=
      data.selectedByRoot_original_of_case2_operated_component
        Lambda G boundary boundary.firstOversized.1.1
          hQThrough hQData.1
    have hQMetric := data.rootDistance_selection_eq
      Lambda G boundary.r0 Q hQSelected
    have hQG := data.selectedByRoot_mem_component hQSelected
    have hsameG := data.sameComponentAt_of_mem_connects hedgeG hconnects
    have houtsideG : outside ∈
        data.rootComponentVertices G boundary.r0 :=
      data.rootComponentVertices_closed G boundary.r0 hQG hsameG.symm
    have houtsideNeQ : outside ≠ Q := by
      intro heq
      subst outside
      exact houtside hQThrough
    have hadjacent : (data.graphAt G).simpleGraph.Adj outside Q :=
      ((data.graphAt G).simpleGraph_adj outside Q).mpr
        ⟨houtsideNeQ, ⟨⟨edge, hedgeG⟩, hconnects⟩⟩
    have hdiff := hadjacent.diff_dist_adj
      (u := data.rootCluster boundary.r0)
    change data.rootDistance G boundary.r0 Q =
        data.rootDistance G boundary.r0 outside ∨
      data.rootDistance G boundary.r0 Q =
          data.rootDistance G boundary.r0 outside + 1 ∨
      data.rootDistance G boundary.r0 Q =
          data.rootDistance G boundary.r0 outside - 1 at hdiff
    have houtsideDistance :
        data.rootDistance G boundary.r0 outside < boundary.q0 := by
      omega
    have houtsideSelection :=
      data.mem_rootComponent_selection_of_distance_lt_case2_last
        Lambda G boundary houtsideG houtsideDistance
    exact houtside (by
      rw [componentsThrough, Finset.mem_union]
      exact Or.inr houtsideSelection)
  · rcases hQBoundary with ⟨hQLayer, hedgeEarlier⟩
    have hlastDistance := (data.mem_rootLayerVertices_iff
      (data.selection Lambda G) boundary.r0 boundary.q0
      boundary.lastCluster).mp boundary.lastCluster_mem |>.2
    rcases boundary.o0_chosen.1.2 with
      ⟨lastParent, _, hlastParentDistance⟩
    have hq0Positive : 0 < boundary.q0 := by
      omega
    have hQData := (data.mem_rootLayerVertices_iff
      (data.selection Lambda G) boundary.r0 (boundary.q0 - 1) Q).mp
        hQLayer
    have hQThrough : Q ∈ data.componentsThrough
        (data.selection Lambda G) boundary.r0 := by
      rw [componentsThrough, Finset.mem_union]
      exact Or.inr hQData.1
    have hQSelected :=
      data.selectedByRoot_original_of_case2_operated_component
        Lambda G boundary boundary.firstOversized.1.1
          hQThrough hQData.1
    have hQMetric := data.rootDistance_selection_eq
      Lambda G boundary.r0 Q hQSelected
    have hQG := data.selectedByRoot_mem_component hQSelected
    have hsameG := data.sameComponentAt_of_mem_connects hedgeG hconnects
    have houtsideG : outside ∈
        data.rootComponentVertices G boundary.r0 :=
      data.rootComponentVertices_closed G boundary.r0 hQG hsameG.symm
    have houtsideNeQ : outside ≠ Q := by
      intro heq
      subst outside
      exact houtside hQThrough
    have hadjacent : (data.graphAt G).simpleGraph.Adj outside Q :=
      ((data.graphAt G).simpleGraph_adj outside Q).mpr
        ⟨houtsideNeQ, ⟨⟨edge, hedgeG⟩, hconnects⟩⟩
    have hdiff := hadjacent.diff_dist_adj
      (u := data.rootCluster boundary.r0)
    change data.rootDistance G boundary.r0 Q =
        data.rootDistance G boundary.r0 outside ∨
      data.rootDistance G boundary.r0 Q =
          data.rootDistance G boundary.r0 outside + 1 ∨
      data.rootDistance G boundary.r0 Q =
          data.rootDistance G boundary.r0 outside - 1 at hdiff
    have houtsideLe : data.rootDistance G boundary.r0 outside ≤
        boundary.q0 := by
      omega
    have houtsideNotLower : ¬
        data.rootDistance G boundary.r0 outside < boundary.q0 := by
      intro hlower
      have houtsideSelection :=
        data.mem_rootComponent_selection_of_distance_lt_case2_last
          Lambda G boundary houtsideG hlower
      exact houtside (by
        rw [componentsThrough, Finset.mem_union]
        exact Or.inr houtsideSelection)
    have houtsideDistance : data.rootDistance G boundary.r0 outside =
        boundary.q0 := by
      omega
    have houtsideNeRoot : outside ≠ data.rootCluster boundary.r0 := by
      intro hroot
      subst outside
      have hzero : data.rootDistance G boundary.r0
          (data.rootCluster boundary.r0) = 0 := by
        simp [rootDistance]
      omega
    have hedgeCandidate : data.IsParentCandidate G boundary.r0
        outside edge :=
      ⟨hedgeG, Q, data.clusterGraph.connects_symm hconnects, by omega⟩
    rcases data.exists_chosenParentEdge G boundary.r0 outside
        houtsideG houtsideNeRoot with ⟨outsideEdge, houtsideChosen⟩
    have houtsideEdgeLt : outsideEdge < boundary.o0 :=
      (houtsideChosen.2 edge hedgeCandidate).trans_lt hedgeEarlier
    have hlastSelected :=
      data.case2_lastCluster_selected_original Lambda G boundary
    have hlastMetric := data.rootDistance_selection_eq
      Lambda G boundary.r0 boundary.lastCluster hlastSelected
    have ho0Original := data.chosenParentEdge_original_of_selection
      Lambda G hlastSelected boundary.o0_chosen
    have hprecedes : data.DiscoveryPrecedes G boundary.r0
        outside boundary.lastCluster :=
      Or.inr ⟨by omega, outsideEdge, boundary.o0,
        houtsideChosen, ho0Original, houtsideEdgeLt⟩
    have houtsideSelection :=
      data.mem_rootComponent_selection_of_precedes_case2_last
        Lambda G boundary houtsideG houtsideNeRoot hprecedes
    exact houtside (by
      rw [componentsThrough, Finset.mem_union]
      exact Or.inr houtsideSelection)

omit [DecidableEq Edge] in
/-- Forward equation (5.20) in Case 2: no edge of the original preimage
belongs to either exact page-47 forbidden clause (5) or (6). -/
theorem not_isForbidden_case2_of_mem_original
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda G)) {edge : Edge} (hedgeG : edge ∈ G) :
    ¬ data.IsForbidden (ForbiddenRegime.case2 boundary) edge := by
  rintro (hclause5 | hclause6)
  · exact data.not_forbiddenClause5_case2_of_mem_original
      Lambda G boundary hedgeG hclause5
  · exact data.not_forbiddenClause6_case2_of_mem_original
      Lambda G boundary hedgeG hclause6

omit [DecidableEq Edge] in
/-- Forward equation (5.20), finite-set form, in Case 2. -/
theorem disjoint_forbiddenSet_original_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda G)) :
    Disjoint (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G := by
  rw [Finset.disjoint_left]
  intro edge hedgeForbidden hedgeG
  have hforbidden :=
    (data.mem_forbiddenSet_iff E (ForbiddenRegime.case2 boundary) edge).mp
      hedgeForbidden |>.2
  exact data.not_isForbidden_case2_of_mem_original
    Lambda G boundary hedgeG hforbidden

omit [DecidableEq Edge] in
/-- Forward equation (5.20), Case-2 form with an explicitly named output
`F = pi(G)`. -/
theorem not_isForbidden_case2_of_selection_eq
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G F : Finset Edge)
    (hselection : data.selection Lambda G = F)
    (boundary : ForbiddenCase2Data data Lambda F)
    {edge : Edge} (hedgeG : edge ∈ G) :
    ¬ data.IsForbidden (ForbiddenRegime.case2 boundary) edge := by
  subst F
  exact data.not_isForbidden_case2_of_mem_original
    Lambda G boundary hedgeG

omit [DecidableEq Edge] in
/-- Forward equation (5.20), finite-set Case-2 form with an explicitly named
output. -/
theorem disjoint_forbiddenSet_case2_of_selection_eq
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E G F : Finset Edge)
    (hselection : data.selection Lambda G = F)
    (boundary : ForbiddenCase2Data data Lambda F) :
    Disjoint (data.forbiddenSet E (ForbiddenRegime.case2 boundary)) G := by
  rw [Finset.disjoint_left]
  intro edge hedgeForbidden hedgeG
  exact data.not_isForbidden_case2_of_selection_eq
    Lambda G F hselection boundary hedgeG
      ((data.mem_forbiddenSet_iff E
        (ForbiddenRegime.case2 boundary) edge).mp hedgeForbidden).2

end

end RootedTruncatedPenroseData

end Boltzmann.Combinatorics
