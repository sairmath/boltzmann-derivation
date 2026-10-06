module

public import Boltzmann.Combinatorics.RootedTruncatedPenrose

/-!
# Forest property of the rooted and truncated Penrose selection

This file proves the forest assertion in proof part 4 of Proposition 5.10.
Every selected literal O-atom is oriented from its predecessor cluster to the
cluster it first discovers.  The discovering root is the unique least root in
that connected component, root distance strictly increases across the
orientation, and two selected edge identities cannot discover the same
cluster.  The resulting ranked orientation proves that the selected
multigraph is a forest without collapsing parallel edge identities.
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

omit [DecidableEq Edge] [LinearOrder Root] in
/-- The truncated component is literally a subset of the full component of
the same root. -/
theorem truncatedRootComponentVertices_subset
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (root : Root) :
    data.truncatedRootComponentVertices Lambda G root ⊆
      data.rootComponentVertices G root := by
  classical
  apply Finset.insert_subset
  · exact data.rootCluster_mem_rootComponentVertices G root
  · exact (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)

omit [DecidableEq Edge] in
/-- Every cluster reached by an active root lies in that root's full
`Cl_G` component, including in the truncated case. -/
theorem selectedByRoot_mem_component
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {G : Finset Edge} {root : Root} {cluster : Cluster}
    (hselected : data.SelectedByRoot Lambda G root cluster) :
    cluster ∈ data.rootComponentVertices G root := by
  rcases hselected with hfull | htruncated
  · exact hfull.2
  · exact data.truncatedRootComponentVertices_subset Lambda G root
      htruncated.2

omit [DecidableEq Edge] in
/-- A root that reaches a cluster is the least root label in its component. -/
theorem selectedByRoot_isComponentLeader
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {G : Finset Edge} {root : Root} {cluster : Cluster}
    (hselected : data.SelectedByRoot Lambda G root cluster) :
    data.IsComponentLeader G root := by
  rcases hselected with hfull | htruncated
  · exact hfull.1.1
  · exact htruncated.1.1.1

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] in
/-- Two component leaders whose root clusters are connected are the same root
label. -/
theorem componentLeader_eq_of_same
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {G : Finset Edge} {first second : Root}
    (hfirst : data.IsComponentLeader G first)
    (hsecond : data.IsComponentLeader G second)
    (hsame : data.SameComponentAt G
      (data.rootCluster first) (data.rootCluster second)) :
    first = second := by
  rcases lt_trichotomy first second with hlt | heq | hgt
  · exact False.elim (hsecond first hlt hsame)
  · exact heq
  · exact False.elim (hfirst second hgt hsame.symm)

omit [DecidableEq Cluster] [DecidableEq Edge]
    [LinearOrder Edge] [LinearOrder Root] in
/-- One edge of `G` connects its two endpoint clusters in `Cl_G`. -/
theorem sameComponentAt_of_mem_connects
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {G : Finset Edge} {edge : Edge} {first second : Cluster}
    (hedge : edge ∈ G)
    (hconnects : data.clusterGraph.Connects edge first second) :
    data.SameComponentAt G first second := by
  exact Relation.EqvGen.rel _ _
    ⟨⟨edge, hedge⟩, hconnects⟩

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] in
/-- Two least roots whose components both contain one cluster coincide. -/
theorem componentLeader_eq_of_common_cluster
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {G : Finset Edge} {first second : Root} {cluster : Cluster}
    (hfirstLeader : data.IsComponentLeader G first)
    (hsecondLeader : data.IsComponentLeader G second)
    (hfirstMem : cluster ∈ data.rootComponentVertices G first)
    (hsecondMem : cluster ∈ data.rootComponentVertices G second) :
    first = second := by
  have hfirstSame :=
    (data.mem_rootComponentVertices_iff G first cluster).mp hfirstMem
  have hsecondSame :=
    (data.mem_rootComponentVertices_iff G second cluster).mp hsecondMem
  apply data.componentLeader_eq_of_same hfirstLeader hsecondLeader
  exact Relation.EqvGen.trans _ _ _ hfirstSame hsecondSame.symm

omit [DecidableEq Edge] [LinearOrder Root] in
/-- Discovery indices strictly increase along the discovery order. -/
theorem discoveryIndex_lt_of_precedes
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) {first second : Cluster}
    (hfirstMem : first ∈ data.rootComponentVertices G root)
    (hfirstNe : first ≠ data.rootCluster root)
    (hprecedes : data.DiscoveryPrecedes G root first second) :
    data.discoveryIndex G root first <
      data.discoveryIndex G root second := by
  classical
  unfold discoveryIndex
  let base := (data.rootComponentVertices G root).erase
    (data.rootCluster root)
  let predecessors := fun cluster : Cluster ↦
    base.filter fun earlier ↦ data.DiscoveryPrecedes G root earlier cluster
  have hsubset : predecessors first ⊆ predecessors second := by
    intro earlier hearlier
    have hearlierData := Finset.mem_filter.mp hearlier
    exact Finset.mem_filter.mpr
      ⟨hearlierData.1,
        data.discoveryPrecedes_trans G root hearlierData.2 hprecedes⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset hsubset]
  refine ⟨first, ?_, ?_⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hfirstNe, hfirstMem⟩, hprecedes⟩
  · intro hfirstEarlier
    exact data.discoveryPrecedes_irrefl G root first
      (Finset.mem_filter.mp hfirstEarlier).2

omit [DecidableEq Edge] in
/-- The predecessor of a reached non-root cluster is reached by the same
active root.  In the truncated case this is the downward-closure of the first
`Lambda` discovery indices. -/
theorem selectedByRoot_parent
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {G : Finset Edge} {root : Root} {child parent : Cluster}
    {edge : Edge}
    (hchildNe : child ≠ data.rootCluster root)
    (hchildSelected : data.SelectedByRoot Lambda G root child)
    (hchosen : data.IsChosenParentEdge G root child edge)
    (hconnects : data.clusterGraph.Connects edge parent child)
    (hdistance : data.rootDistance G root parent + 1 =
      data.rootDistance G root child) :
    data.SelectedByRoot Lambda G root parent := by
  have hchildMem := data.selectedByRoot_mem_component hchildSelected
  have hparentChild : data.SameComponentAt G parent child :=
    data.sameComponentAt_of_mem_connects hchosen.1.1 hconnects
  have hrootChild :=
    (data.mem_rootComponentVertices_iff G root child).mp hchildMem
  have hparentMem : parent ∈ data.rootComponentVertices G root := by
    rw [data.mem_rootComponentVertices_iff]
    exact Relation.EqvGen.trans _ _ _ hrootChild hparentChild.symm
  rcases hchildSelected with hfull | htruncated
  · exact Or.inl ⟨hfull.1, hparentMem⟩
  · refine Or.inr ⟨htruncated.1, ?_⟩
    classical
    by_cases hparentRoot : parent = data.rootCluster root
    · exact Finset.mem_insert.mpr (Or.inl hparentRoot)
    · apply Finset.mem_insert.mpr
      apply Or.inr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_erase.mpr ⟨hparentRoot, hparentMem⟩, ?_⟩
      have hchildFiltered : child ∈
          ((data.rootComponentVertices G root).erase
            (data.rootCluster root)).filter
              (fun cluster ↦
                data.discoveryIndex G root cluster < Lambda - 1) := by
        have hchildTruncated := htruncated.2
        rw [truncatedRootComponentVertices] at hchildTruncated
        rcases Finset.mem_insert.mp hchildTruncated with hroot | hfiltered
        · exact False.elim (hchildNe hroot)
        · exact hfiltered
      have hprecedes : data.DiscoveryPrecedes G root parent child :=
        Or.inl (by omega)
      exact (data.discoveryIndex_lt_of_precedes G root hparentMem
        hparentRoot hprecedes).trans
        (Finset.mem_filter.mp hchildFiltered).2

omit [DecidableEq Edge] in
/-- Every reached cluster is connected to its discovering root using only the
selected parent edges.  This proves that every nontrivial selected component
is rooted, not merely connected in the larger graph `Cl_G`. -/
theorem selectedByRoot_sameComponent_selection
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (root : Root) (cluster : Cluster)
    (hselected : data.SelectedByRoot Lambda G root cluster) :
    data.SameComponentAt (data.selection Lambda G)
      (data.rootCluster root) cluster := by
  generalize hn : data.rootDistance G root cluster = n
  induction n using Nat.strong_induction_on generalizing cluster with
  | h n ih =>
      by_cases hroot : cluster = data.rootCluster root
      · subst cluster
        exact Relation.EqvGen.refl _
      · have hcomponent := data.selectedByRoot_mem_component hselected
        rcases data.exists_chosenParentEdge G root cluster hcomponent hroot with
          ⟨edge, hchosen⟩
        rcases hchosen.1.2 with ⟨parent, hconnects, hdistance⟩
        have hparentSelected :
            data.SelectedByRoot Lambda G root parent :=
          data.selectedByRoot_parent hroot hselected hchosen
            hconnects hdistance
        have hparentDistance : data.rootDistance G root parent < n := by
          omega
        have hrootParent : data.SameComponentAt (data.selection Lambda G)
            (data.rootCluster root) parent :=
          ih (data.rootDistance G root parent) hparentDistance parent
            hparentSelected rfl
        have hedgeSelection : edge ∈ data.selection Lambda G :=
          (data.mem_selection_iff Lambda G edge).mpr
            ⟨hchosen.1.1, root, cluster, hroot, hselected, hchosen⟩
        have hparentChild : data.SameComponentAt
            (data.selection Lambda G) parent cluster :=
          data.sameComponentAt_of_mem_connects hedgeSelection hconnects
        exact Relation.EqvGen.trans _ _ _ hrootParent hparentChild

omit [DecidableEq Edge] in
/-- Reachedness by a fixed active root propagates across one selected edge. -/
theorem selectedByRoot_of_selectionEdge_connects
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) {edge : Edge} {first second : Cluster}
    (hedge : edge ∈ data.selection Lambda G)
    (hconnects : data.clusterGraph.Connects edge first second)
    {root : Root} (hfirstSelected :
      data.SelectedByRoot Lambda G root first) :
    data.SelectedByRoot Lambda G root second := by
  rcases data.exists_chosenParent_of_mem_selection hedge with
    ⟨edgeRoot, child, hchildNe, hchildSelected, hchosen⟩
  rcases hchosen.1.2 with ⟨parent, hparentConnects, hdistance⟩
  have hparentSelected : data.SelectedByRoot Lambda G edgeRoot parent :=
    data.selectedByRoot_parent hchildNe hchildSelected hchosen
      hparentConnects hdistance
  have hendpoint := hconnects.order_eq_or_swap hparentConnects
  have hfirstMem : first ∈ data.rootComponentVertices G root :=
    data.selectedByRoot_mem_component hfirstSelected
  have horientationFirstMem : first ∈
      data.rootComponentVertices G edgeRoot := by
    rcases hendpoint with hsame | hswap
    · rw [hsame.1]
      exact data.selectedByRoot_mem_component hparentSelected
    · rw [hswap.1]
      exact data.selectedByRoot_mem_component hchildSelected
  have hroot : root = edgeRoot :=
    data.componentLeader_eq_of_common_cluster
      (data.selectedByRoot_isComponentLeader hfirstSelected)
      (data.selectedByRoot_isComponentLeader hchildSelected)
      hfirstMem horientationFirstMem
  subst root
  rcases hendpoint with hsame | hswap
  · rw [hsame.2]
    exact hchildSelected
  · rw [hswap.2]
    exact hparentSelected

omit [DecidableEq Edge] in
/-- Reachedness by one active root is invariant across one selected edge. -/
theorem selectedByRoot_iff_of_selectionEdge_connects
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) {edge : Edge} {first second : Cluster}
    (hedge : edge ∈ data.selection Lambda G)
    (hconnects : data.clusterGraph.Connects edge first second)
    (root : Root) :
    data.SelectedByRoot Lambda G root first ↔
      data.SelectedByRoot Lambda G root second := by
  constructor
  · exact data.selectedByRoot_of_selectionEdge_connects Lambda G hedge
      hconnects
  · exact data.selectedByRoot_of_selectionEdge_connects Lambda G hedge
      (data.clusterGraph.connects_symm hconnects)

omit [DecidableEq Edge] in
/-- Reachedness by one active root is constant on every connected component
of the selected graph. -/
theorem selectedByRoot_iff_of_sameComponent_selection
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) {first second : Cluster}
    (hsame : data.SameComponentAt (data.selection Lambda G) first second)
    (root : Root) :
    data.SelectedByRoot Lambda G root first ↔
      data.SelectedByRoot Lambda G root second := by
  induction hsame with
  | rel first second hadjacent =>
      rcases hadjacent with ⟨edge, hconnects⟩
      exact data.selectedByRoot_iff_of_selectionEdge_connects Lambda G
        edge.2 hconnects root
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihFirst ihSecond => exact ihFirst.trans ihSecond

omit [DecidableEq Edge] in
/-- Once a root itself is active, its selected-graph component consists
exactly of the clusters reached by that root. -/
theorem mem_rootComponent_selection_iff_selectedByRoot
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (root : Root)
    (hrootSelected : data.SelectedByRoot Lambda G root
      (data.rootCluster root)) (cluster : Cluster) :
    cluster ∈ data.rootComponentVertices (data.selection Lambda G) root ↔
      data.SelectedByRoot Lambda G root cluster := by
  constructor
  · intro hcluster
    have hsame := (data.mem_rootComponentVertices_iff
      (data.selection Lambda G) root cluster).mp hcluster
    exact (data.selectedByRoot_iff_of_sameComponent_selection
      Lambda G hsame root).mp hrootSelected
  · intro hselected
    rw [data.mem_rootComponentVertices_iff]
    exact data.selectedByRoot_sameComponent_selection Lambda G root cluster
      hselected

omit [DecidableEq Edge] in
/-- A fully processed root component is unchanged when `G` is replaced by
the selected forest. -/
theorem rootComponent_selection_eq_of_activeFullLeader
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (root : Root)
    (hactive : data.IsActiveFullLeader Lambda G root) :
    data.rootComponentVertices (data.selection Lambda G) root =
      data.rootComponentVertices G root := by
  have hrootSelected : data.SelectedByRoot Lambda G root
      (data.rootCluster root) :=
    Or.inl ⟨hactive, data.rootCluster_mem_rootComponentVertices G root⟩
  ext cluster
  rw [data.mem_rootComponent_selection_iff_selectedByRoot
    Lambda G root hrootSelected cluster]
  constructor
  · exact data.selectedByRoot_mem_component
  · intro hcluster
    exact Or.inl ⟨hactive, hcluster⟩

omit [DecidableEq Edge] in
/-- At the first oversized leader, the selected-graph component is exactly
the first `Lambda` clusters in discovery order. -/
theorem rootComponent_selection_eq_of_firstOversizedLeader
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (root : Root)
    (hfirst : data.IsFirstOversizedLeader Lambda G root) :
    data.rootComponentVertices (data.selection Lambda G) root =
      data.truncatedRootComponentVertices Lambda G root := by
  have hrootSelected : data.SelectedByRoot Lambda G root
      (data.rootCluster root) :=
    Or.inr ⟨hfirst, Finset.mem_insert_self _ _⟩
  ext cluster
  rw [data.mem_rootComponent_selection_iff_selectedByRoot
    Lambda G root hrootSelected cluster]
  constructor
  · rintro (hfull | htruncated)
    · exact False.elim (by
        have hsmall := hfull.1.2.1
        have hlarge := hfirst.1.2
        omega)
    · exact htruncated.2
  · intro hcluster
    exact Or.inr ⟨hfirst, hcluster⟩

/-- A global natural-valued rank: on every rooted component it is distance
from the unique component leader; outside rooted components it is zero. -/
def rootedSelectionRank
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (cluster : Cluster) : ℕ := by
  classical
  exact if h : ∃ root : Root,
      data.IsComponentLeader G root ∧
        cluster ∈ data.rootComponentVertices G root then
    data.rootDistance G (Classical.choose h) cluster
  else 0

omit [DecidableEq Edge] [LinearOrder Edge] in
/-- On a component with a displayed leader, the global rank is exactly the
distance from that leader. -/
theorem rootedSelectionRank_eq_rootDistance
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {G : Finset Edge} {root : Root} {cluster : Cluster}
    (hleader : data.IsComponentLeader G root)
    (hmem : cluster ∈ data.rootComponentVertices G root) :
    data.rootedSelectionRank G cluster =
      data.rootDistance G root cluster := by
  classical
  let hexists : ∃ candidate : Root,
      data.IsComponentLeader G candidate ∧
        cluster ∈ data.rootComponentVertices G candidate :=
    ⟨root, hleader, hmem⟩
  rw [rootedSelectionRank, dite_eq_left hexists]
  have hchosen := Classical.choose_spec hexists
  have hroot : Classical.choose hexists = root :=
    data.componentLeader_eq_of_common_cluster
      hchosen.1 hleader hchosen.2 hmem
  rw [hroot]

/-- Complete orientation data extracted from one selected literal edge. -/
structure SelectedEdgeOrientation
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (edge : {edge : Edge // edge ∈ data.selection Lambda G}) where
  root : Root
  child : Cluster
  parent : Cluster
  child_ne_root : child ≠ data.rootCluster root
  child_selected : data.SelectedByRoot Lambda G root child
  chosen : data.IsChosenParentEdge G root child edge.1
  connects : data.clusterGraph.Connects edge.1 parent child
  distance_step : data.rootDistance G root parent + 1 =
    data.rootDistance G root child

omit [DecidableEq Edge] in
/-- Every selected edge has a parent/child orientation furnished by its
chosen-parent witness. -/
theorem selectedEdgeOrientation_nonempty
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (edge : {edge : Edge // edge ∈ data.selection Lambda G}) :
    Nonempty (SelectedEdgeOrientation data Lambda G edge) := by
  rcases data.exists_chosenParent_of_mem_selection edge.2 with
    ⟨root, child, hne, hselected, hchosen⟩
  rcases hchosen.1.2 with ⟨parent, hconnects, hdistance⟩
  exact ⟨⟨root, child, parent, hne, hselected, hchosen,
    hconnects, hdistance⟩⟩

/-- A fixed orientation witness for one selected edge. -/
def selectedEdgeOrientation
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (edge : {edge : Edge // edge ∈ data.selection Lambda G}) :
    SelectedEdgeOrientation data Lambda G edge :=
  Classical.choice (data.selectedEdgeOrientation_nonempty Lambda G edge)

omit [DecidableEq Edge] in
/-- The orientation parent lies in the same full `Cl_G` component as the
discovering root. -/
theorem selectedEdgeOrientation_parent_mem
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (edge : {edge : Edge // edge ∈ data.selection Lambda G}) :
    (data.selectedEdgeOrientation Lambda G edge).parent ∈
      data.rootComponentVertices G
        (data.selectedEdgeOrientation Lambda G edge).root := by
  let orientation := data.selectedEdgeOrientation Lambda G edge
  have hrootChild : data.SameComponentAt G
      (data.rootCluster orientation.root) orientation.child :=
    (data.mem_rootComponentVertices_iff G orientation.root
      orientation.child).mp
      (data.selectedByRoot_mem_component orientation.child_selected)
  have hparentChild : data.SameComponentAt G
      orientation.parent orientation.child :=
    data.sameComponentAt_of_mem_connects orientation.chosen.1.1
      orientation.connects
  rw [data.mem_rootComponentVertices_iff]
  exact Relation.EqvGen.trans _ _ _ hrootChild hparentChild.symm

omit [DecidableEq Edge] in
/-- The roots appearing in orientations of two edges with the same child are
equal. -/
theorem selectedEdgeOrientation_root_eq_of_child_eq
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (first second : {edge : Edge // edge ∈ data.selection Lambda G})
    (hchild : (data.selectedEdgeOrientation Lambda G first).child =
      (data.selectedEdgeOrientation Lambda G second).child) :
    (data.selectedEdgeOrientation Lambda G first).root =
      (data.selectedEdgeOrientation Lambda G second).root := by
  let firstOrientation := data.selectedEdgeOrientation Lambda G first
  let secondOrientation := data.selectedEdgeOrientation Lambda G second
  have hfirstLeader : data.IsComponentLeader G firstOrientation.root :=
    data.selectedByRoot_isComponentLeader firstOrientation.child_selected
  have hsecondLeader : data.IsComponentLeader G secondOrientation.root :=
    data.selectedByRoot_isComponentLeader secondOrientation.child_selected
  have hfirstMem : firstOrientation.child ∈
      data.rootComponentVertices G firstOrientation.root :=
    data.selectedByRoot_mem_component firstOrientation.child_selected
  have hsecondMem : firstOrientation.child ∈
      data.rootComponentVertices G secondOrientation.root := by
    rw [hchild]
    exact data.selectedByRoot_mem_component secondOrientation.child_selected
  exact data.componentLeader_eq_of_common_cluster
    hfirstLeader hsecondLeader hfirstMem hsecondMem

omit [DecidableEq Edge] in
/-- Distinct selected edge identities have distinct discovered child
clusters. -/
theorem selectedEdgeOrientation_child_injective
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) :
    Function.Injective
      (fun edge : {edge : Edge // edge ∈ data.selection Lambda G} ↦
        (data.selectedEdgeOrientation Lambda G edge).child) := by
  intro first second hchild
  have hroot := data.selectedEdgeOrientation_root_eq_of_child_eq
    Lambda G first second hchild
  let firstOrientation := data.selectedEdgeOrientation Lambda G first
  let secondOrientation := data.selectedEdgeOrientation Lambda G second
  have hchosenSecond : data.IsChosenParentEdge G firstOrientation.root
      firstOrientation.child second.1 := by
    simpa only [firstOrientation, secondOrientation, hroot, hchild] using
      secondOrientation.chosen
  have hedge : first.1 = second.1 :=
    data.chosenParentEdge_unique firstOrientation.chosen hchosenSecond
  exact Subtype.ext hedge

/-- The selected O-atoms carry an injective orientation whose global rank
strictly increases from parent to child. -/
def selectionRankedForestCertificate
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) :
    (data.graphAt (data.selection Lambda G)).RankedForestCertificate where
  rank := data.rootedSelectionRank G
  edgeParent := fun edge ↦
    (data.selectedEdgeOrientation Lambda G edge).parent
  edgeChild := fun edge ↦
    (data.selectedEdgeOrientation Lambda G edge).child
  connects := fun edge ↦
    (data.selectedEdgeOrientation Lambda G edge).connects
  rank_decreases := by
    intro edge
    let orientation := data.selectedEdgeOrientation Lambda G edge
    have hleader : data.IsComponentLeader G orientation.root :=
      data.selectedByRoot_isComponentLeader orientation.child_selected
    have hchildMem : orientation.child ∈
        data.rootComponentVertices G orientation.root :=
      data.selectedByRoot_mem_component orientation.child_selected
    have hparentMem : orientation.parent ∈
        data.rootComponentVertices G orientation.root :=
      data.selectedEdgeOrientation_parent_mem Lambda G edge
    rw [data.rootedSelectionRank_eq_rootDistance hleader hparentMem,
      data.rootedSelectionRank_eq_rootDistance hleader hchildMem]
    have hstep := orientation.distance_step
    omega
  edgeChild_injective :=
    data.selectedEdgeOrientation_child_injective Lambda G

omit [DecidableEq Edge] in
/-- The literal multigraph selected by the rooted and truncated Penrose
algorithm is a forest. -/
theorem selection_isForest
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) :
    (data.graphAt (data.selection Lambda G)).IsForest :=
  (data.graphAt (data.selection Lambda G)).isForest_of_rankedCertificate
    (data.selectionRankedForestCertificate Lambda G)

end

end RootedTruncatedPenroseData

end Boltzmann.Combinatorics
