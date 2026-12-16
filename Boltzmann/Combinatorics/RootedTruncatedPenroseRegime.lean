module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseCapacity
public import Boltzmann.Combinatorics.RootedTruncatedPenroseForbidden

/-!
# Forbidden-set regime produced by the rooted Penrose selection

This file proves that every concrete selected forest falls into exactly the
kind of regime used on paper page 47.  If no rooted component of `Cl_G` has
`Lambda` vertices, all selected rooted components are small.  Otherwise the
first oversized leader has an output component of exactly `Lambda` vertices;
the finite discovery-rank theorem supplies its last cluster and chosen edge.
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

omit [DecidableEq Cluster] [DecidableEq Edge]
    [LinearOrder Edge] [LinearOrder Root] in
/-- Connectivity is monotone when literal edge identities are added. -/
theorem sameComponentAt_mono
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {F G : Finset Edge} (hFG : F ⊆ G) {first second : Cluster}
    (hsame : data.SameComponentAt F first second) :
    data.SameComponentAt G first second := by
  induction hsame with
  | rel first second hadjacent =>
      rcases hadjacent with ⟨edge, hconnects⟩
      exact Relation.EqvGen.rel _ _
        ⟨⟨edge.1, hFG edge.2⟩, hconnects⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

omit [DecidableEq Cluster] [DecidableEq Edge]
    [LinearOrder Edge] [LinearOrder Root] in
/-- Root-component vertex sets are monotone when literal edges are added. -/
theorem rootComponentVertices_mono
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {F G : Finset Edge} (hFG : F ⊆ G) (root : Root) :
    data.rootComponentVertices F root ⊆
      data.rootComponentVertices G root := by
  intro cluster hcluster
  rw [data.mem_rootComponentVertices_iff] at hcluster ⊢
  exact data.sameComponentAt_mono hFG hcluster

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] in
/-- A component leader remains a leader after edges are removed. -/
theorem componentLeader_of_subset
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {F G : Finset Edge} (hFG : F ⊆ G) {root : Root}
    (hleader : data.IsComponentLeader G root) :
    data.IsComponentLeader F root := by
  intro earlier hearlier hsameF
  exact hleader earlier hearlier (data.sameComponentAt_mono hFG hsameF)

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] in
/-- Every rooted `Cl_G` component has a unique least root label, hence a
component leader in the same component as any displayed root. -/
theorem exists_componentLeader_same
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (G : Finset Edge) (root : Root) :
    ∃ leader : Root, data.IsComponentLeader G leader ∧
      data.SameComponentAt G
        (data.rootCluster leader) (data.rootCluster root) := by
  classical
  let candidates : Finset Root := Finset.univ.filter fun candidate ↦
    data.SameComponentAt G
      (data.rootCluster candidate) (data.rootCluster root)
  have hnonempty : candidates.Nonempty := by
    refine ⟨root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Relation.EqvGen.refl _
  let leader := candidates.min' hnonempty
  have hleaderMem : leader ∈ candidates :=
    Finset.min'_mem candidates hnonempty
  have hleaderSame : data.SameComponentAt G
      (data.rootCluster leader) (data.rootCluster root) :=
    (Finset.mem_filter.mp hleaderMem).2
  refine ⟨leader, ?_, hleaderSame⟩
  intro earlier hearlier hsameEarlier
  have hearlierRoot : data.SameComponentAt G
      (data.rootCluster earlier) (data.rootCluster root) :=
    Relation.EqvGen.trans _ _ _ hsameEarlier hleaderSame
  have hearlierMem : earlier ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hearlierRoot⟩
  exact (not_lt_of_ge (Finset.min'_le candidates earlier hearlierMem))
    hearlier

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] in
/-- A component leader in the same component as `root` cannot occur after
`root` in the root-label order. -/
theorem componentLeader_le_of_same
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {G : Finset Edge} {leader root : Root}
    (hleader : data.IsComponentLeader G leader)
    (hsame : data.SameComponentAt G
      (data.rootCluster leader) (data.rootCluster root)) :
    leader ≤ root := by
  by_contra hnot
  have hrootLeader : root < leader := lt_of_not_ge hnot
  exact hleader root hrootLeader hsame.symm

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] in
/-- With no oversized component, every component leader is active in full. -/
theorem isActiveFullLeader_of_no_oversized
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {G : Finset Edge} {root : Root}
    (hleader : data.IsComponentLeader G root)
    (hno : ∀ candidate : Root,
      ¬ data.IsOversizedLeader Lambda G candidate) :
    data.IsActiveFullLeader Lambda G root := by
  refine ⟨hleader, ?_, ?_⟩
  · exact Nat.lt_of_not_ge (fun hlarge ↦ hno root ⟨hleader, hlarge⟩)
  · intro earlier _
    exact hno earlier

omit [DecidableEq Edge] in
/-- If the original graph has no oversized rooted component, every rooted
component of the selected graph is strictly smaller than `Lambda`. -/
theorem allRootComponentsSmall_selection_of_no_oversized
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (hno : ∀ root : Root,
      ¬ data.IsOversizedLeader Lambda G root) :
    data.AllRootComponentsSmall Lambda (data.selection Lambda G) := by
  intro root
  rcases data.exists_componentLeader_same G root with
    ⟨leader, hleader, hleaderRoot⟩
  have hactive := data.isActiveFullLeader_of_no_oversized hleader hno
  have hrootReached : data.SelectedByRoot Lambda G leader
      (data.rootCluster root) := by
    apply Or.inl
    refine ⟨hactive, ?_⟩
    rw [data.mem_rootComponentVertices_iff]
    exact hleaderRoot
  have hsameSelection := data.selectedByRoot_sameComponent_selection
    Lambda G leader (data.rootCluster root) hrootReached
  have hcomponents := data.rootComponentVertices_eq_of_same
    (data.selection Lambda G) hsameSelection
  rw [← hcomponents,
    data.rootComponent_selection_eq_of_activeFullLeader Lambda G leader hactive]
  exact hactive.2.1

omit [DecidableEq Edge] in
/-- With no oversized component, the selected forest preserves the full
`Cl_G` component of every root label, including labels skipped because an
earlier root lies in the same component. -/
theorem rootComponent_selection_eq_of_no_oversized
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (hno : ∀ candidate : Root,
      ¬ data.IsOversizedLeader Lambda G candidate)
    (root : Root) :
    data.rootComponentVertices (data.selection Lambda G) root =
      data.rootComponentVertices G root := by
  rcases data.exists_componentLeader_same G root with
    ⟨leader, hleader, hleaderRoot⟩
  have hactive := data.isActiveFullLeader_of_no_oversized hleader hno
  have hrootReached : data.SelectedByRoot Lambda G leader
      (data.rootCluster root) :=
    Or.inl ⟨hactive,
      (data.mem_rootComponentVertices_iff G leader
        (data.rootCluster root)).mpr hleaderRoot⟩
  have hsameSelection := data.selectedByRoot_sameComponent_selection
    Lambda G leader (data.rootCluster root) hrootReached
  have hselectionComponents := data.rootComponentVertices_eq_of_same
    (data.selection Lambda G) hsameSelection
  have horiginalComponents := data.rootComponentVertices_eq_of_same
    G hleaderRoot
  calc
    data.rootComponentVertices (data.selection Lambda G) root =
        data.rootComponentVertices (data.selection Lambda G) leader :=
      hselectionComponents.symm
    _ = data.rootComponentVertices G leader :=
      data.rootComponent_selection_eq_of_activeFullLeader
        Lambda G leader hactive
    _ = data.rootComponentVertices G root := horiginalComponents

omit [DecidableEq Edge] in
/-- A Case-1 output rules out every oversized component in its original
preimage graph. -/
theorem no_oversized_of_allRootComponentsSmall_selection
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (hone : 1 ≤ Lambda)
    (hall : data.AllRootComponentsSmall Lambda
      (data.selection Lambda G)) :
    ∀ root : Root, ¬ data.IsOversizedLeader Lambda G root := by
  intro root hover
  have hexists : ∃ candidate : Root,
      data.IsOversizedLeader Lambda G candidate := ⟨root, hover⟩
  rcases data.exists_firstOversizedLeader Lambda G hexists with
    ⟨first, hfirst⟩
  have hcomponentEq :=
    data.rootComponent_selection_eq_of_firstOversizedLeader
      Lambda G first hfirst
  have hcard : (data.rootComponentVertices
      (data.selection Lambda G) first).card = Lambda := by
    rw [hcomponentEq]
    exact data.card_truncatedRootComponentVertices Lambda G first
      hone hfirst.1.2
  have hsmall := hall first
  omega

omit [DecidableEq Edge] in
/-- In the full-processing regime, a leader of the selected component was
already the leader of the identical original component. -/
theorem componentLeader_original_of_selection_of_no_oversized
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (hno : ∀ candidate : Root,
      ¬ data.IsOversizedLeader Lambda G candidate)
    {root : Root}
    (hleaderSelection : data.IsComponentLeader
      (data.selection Lambda G) root) :
    data.IsComponentLeader G root := by
  intro earlier hearlier hsameG
  have hcomponentEq := data.rootComponent_selection_eq_of_no_oversized
    Lambda G hno root
  have hearlierMemG : data.rootCluster earlier ∈
      data.rootComponentVertices G root :=
    (data.mem_rootComponentVertices_iff G root
      (data.rootCluster earlier)).mpr hsameG.symm
  have hearlierMemSelection : data.rootCluster earlier ∈
      data.rootComponentVertices (data.selection Lambda G) root := by
    rw [hcomponentEq]
    exact hearlierMemG
  exact hleaderSelection earlier hearlier
    ((data.mem_rootComponentVertices_iff
      (data.selection Lambda G) root
      (data.rootCluster earlier)).mp hearlierMemSelection).symm

omit [DecidableEq Edge] in
/-- Every root before the first oversized leader has a small component in the
selected graph. -/
theorem rootComponent_selection_card_lt_of_lt_firstOversized
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {G : Finset Edge} {r0 root : Root}
    (hfirst : data.IsFirstOversizedLeader Lambda G r0)
    (hroot : root < r0) :
    (data.rootComponentVertices (data.selection Lambda G) root).card <
      Lambda := by
  rcases data.exists_componentLeader_same G root with
    ⟨leader, hleader, hleaderRoot⟩
  have hleaderLe : leader ≤ root :=
    data.componentLeader_le_of_same hleader hleaderRoot
  have hleaderLt : leader < r0 := hleaderLe.trans_lt hroot
  have hleaderNotOversized :
      ¬ data.IsOversizedLeader Lambda G leader :=
    hfirst.2 leader hleaderLt
  have hactive : data.IsActiveFullLeader Lambda G leader := by
    refine ⟨hleader,
      Nat.lt_of_not_ge (fun hlarge ↦
        hleaderNotOversized ⟨hleader, hlarge⟩), ?_⟩
    intro earlier hearlier
    exact hfirst.2 earlier (hearlier.trans hleaderLt)
  have hrootReached : data.SelectedByRoot Lambda G leader
      (data.rootCluster root) := by
    exact Or.inl ⟨hactive,
      (data.mem_rootComponentVertices_iff G leader
        (data.rootCluster root)).mpr hleaderRoot⟩
  have hsameSelection := data.selectedByRoot_sameComponent_selection
    Lambda G leader (data.rootCluster root) hrootReached
  have hcomponents := data.rootComponentVertices_eq_of_same
    (data.selection Lambda G) hsameSelection
  rw [← hcomponents,
    data.rootComponent_selection_eq_of_activeFullLeader Lambda G leader hactive]
  exact hactive.2.1

omit [DecidableEq Edge] in
/-- Every component operated before the first oversized leader is preserved
in full by the selected forest. -/
theorem rootComponent_selection_eq_of_lt_firstOversized
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {G : Finset Edge} {r0 root : Root}
    (hfirst : data.IsFirstOversizedLeader Lambda G r0)
    (hroot : root < r0) :
    data.rootComponentVertices (data.selection Lambda G) root =
      data.rootComponentVertices G root := by
  rcases data.exists_componentLeader_same G root with
    ⟨leader, hleader, hleaderRoot⟩
  have hleaderLe : leader ≤ root :=
    data.componentLeader_le_of_same hleader hleaderRoot
  have hleaderLt : leader < r0 := hleaderLe.trans_lt hroot
  have hleaderNotOversized :
      ¬ data.IsOversizedLeader Lambda G leader :=
    hfirst.2 leader hleaderLt
  have hactive : data.IsActiveFullLeader Lambda G leader := by
    refine ⟨hleader,
      Nat.lt_of_not_ge (fun hlarge ↦
        hleaderNotOversized ⟨hleader, hlarge⟩), ?_⟩
    intro earlier hearlier
    exact hfirst.2 earlier (hearlier.trans hleaderLt)
  have hrootReached : data.SelectedByRoot Lambda G leader
      (data.rootCluster root) :=
    Or.inl ⟨hactive,
      (data.mem_rootComponentVertices_iff G leader
        (data.rootCluster root)).mpr hleaderRoot⟩
  have hsameSelection := data.selectedByRoot_sameComponent_selection
    Lambda G leader (data.rootCluster root) hrootReached
  have hselectionComponents := data.rootComponentVertices_eq_of_same
    (data.selection Lambda G) hsameSelection
  have horiginalComponents := data.rootComponentVertices_eq_of_same
    G hleaderRoot
  calc
    data.rootComponentVertices (data.selection Lambda G) root =
        data.rootComponentVertices (data.selection Lambda G) leader :=
      hselectionComponents.symm
    _ = data.rootComponentVertices G leader :=
      data.rootComponent_selection_eq_of_activeFullLeader
        Lambda G leader hactive
    _ = data.rootComponentVertices G root := horiginalComponents

omit [DecidableEq Edge] in
/-- The first oversized leader of `G` remains the first oversized leader in
the selected graph, and its selected component has exactly `Lambda` vertices. -/
theorem firstOversizedLeader_selection
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {G : Finset Edge} {r0 : Root}
    (hone : 1 ≤ Lambda)
    (hfirst : data.IsFirstOversizedLeader Lambda G r0) :
    data.IsFirstOversizedLeader Lambda (data.selection Lambda G) r0 ∧
      (data.rootComponentVertices
        (data.selection Lambda G) r0).card = Lambda := by
  have hleaderSelection : data.IsComponentLeader
      (data.selection Lambda G) r0 :=
    data.componentLeader_of_subset (data.selection_subset Lambda G)
      hfirst.1.1
  have hcomponentEq :=
    data.rootComponent_selection_eq_of_firstOversizedLeader
      Lambda G r0 hfirst
  have hcard : (data.rootComponentVertices
      (data.selection Lambda G) r0).card = Lambda := by
    rw [hcomponentEq]
    exact data.card_truncatedRootComponentVertices Lambda G r0
      hone hfirst.1.2
  refine ⟨⟨⟨hleaderSelection, hcard.ge⟩, ?_⟩, hcard⟩
  intro earlier hearlier hover
  have hsmall := data.rootComponent_selection_card_lt_of_lt_firstOversized
    hfirst hearlier
  exact (Nat.not_le_of_lt hsmall) hover.2

omit [DecidableEq Edge] in
/-- Conversely, an exact Case-2 boundary on a concrete selected output
identifies the first oversized leader of its original preimage graph. -/
theorem firstOversizedLeader_original_of_case2_selection
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge)
    (boundary : ForbiddenCase2Data data Lambda
      (data.selection Lambda G)) :
    data.IsFirstOversizedLeader Lambda G boundary.r0 := by
  have hcomponentSubset := data.rootComponentVertices_mono
    (data.selection_subset Lambda G) boundary.r0
  have hlargeR0 : Lambda ≤
      (data.rootComponentVertices G boundary.r0).card := by
    have hcard := Finset.card_le_card hcomponentSubset
    rw [boundary.component_card_eq] at hcard
    exact hcard
  rcases data.exists_componentLeader_same G boundary.r0 with
    ⟨leader, hleader, hleaderSame⟩
  have hcomponentEq := data.rootComponentVertices_eq_of_same G hleaderSame
  have hlargeLeader : Lambda ≤
      (data.rootComponentVertices G leader).card := by
    rw [hcomponentEq]
    exact hlargeR0
  have hexists : ∃ candidate : Root,
      data.IsOversizedLeader Lambda G candidate :=
    ⟨leader, hleader, hlargeLeader⟩
  rcases data.exists_firstOversizedLeader Lambda G hexists with
    ⟨first, hfirst⟩
  have hfirstSelection :=
    (data.firstOversizedLeader_selection boundary.one_le_Lambda hfirst).1
  have hfirstEq : first = boundary.r0 :=
    data.firstOversizedLeader_unique hfirstSelection
      boundary.firstOversized
  subst first
  exact hfirst

/-- Concrete page-47 Case-2 data for the selected output at the first
oversized component. -/
def forbiddenCase2Data_selection
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} (G : Finset Edge) {r0 : Root}
    (htwo : 2 ≤ Lambda)
    (hfirst : data.IsFirstOversizedLeader Lambda G r0) :
    ForbiddenCase2Data data Lambda (data.selection Lambda G) := by
  classical
  have hfirstSelection := data.firstOversizedLeader_selection
    (le_trans (by omega) htwo) hfirst
  let F := data.selection Lambda G
  have hlastExists := data.existsUnique_lastTruncatedNonRootCluster
    Lambda F r0 htwo hfirstSelection.2.ge
  let lastCluster := Classical.choose hlastExists
  have hlast := Classical.choose_spec hlastExists |>.1
  have hlastComponent : lastCluster ∈ data.rootComponentVertices F r0 :=
    data.truncatedRootComponentVertices_subset Lambda F r0 hlast.1
  let q0 := data.rootDistance F r0 lastCluster
  have hlastLayer : lastCluster ∈ data.rootLayerVertices F r0 q0 :=
    (data.mem_rootLayerVertices_iff F r0 q0 lastCluster).mpr
      ⟨hlastComponent, rfl⟩
  let o0Exists := data.exists_chosenParentEdge F r0 lastCluster
    hlastComponent hlast.2.1
  let o0 := Classical.choose o0Exists
  have ho0 := Classical.choose_spec o0Exists
  exact
    { two_le_Lambda := htwo
      r0 := r0
      firstOversized := hfirstSelection.1
      component_card_eq := hfirstSelection.2
      q0 := q0
      lastCluster := lastCluster
      lastCluster_mem := hlastLayer
      lastCluster_ne_root := hlast.2.1
      lastDiscoveryIndex := hlast.2.2
      o0 := o0
      o0_chosen := ho0 }

/-- Every concrete rooted selection determines one of the two exact
forbidden-set regimes. -/
def forbiddenRegime_selection
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (htwo : 2 ≤ Lambda) :
    ForbiddenRegime data Lambda (data.selection Lambda G) := by
  classical
  by_cases hexists : ∃ root : Root,
      data.IsOversizedLeader Lambda G root
  · let firstExists := data.exists_firstOversizedLeader Lambda G hexists
    let r0 := Classical.choose firstExists
    have hfirst := Classical.choose_spec firstExists
    exact .case2 (data.forbiddenCase2Data_selection G htwo hfirst)
  · push Not at hexists
    exact .case1
      (data.allRootComponentsSmall_selection_of_no_oversized
        Lambda G hexists)

end

end RootedTruncatedPenroseData

end Boltzmann.Combinatorics
