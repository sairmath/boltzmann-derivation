module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseBridge

/-!
# Allowed-edge decomposition for the rooted Penrose construction

This file specializes equations (5.21) and (5.22) to the concrete rooted and
truncated Penrose selection.  For a selected forest `F`, the retained region
is the union of the `Cl_F` components containing a root.  Its complement is
the exact cluster carrier of the discarded C-molecule `M'`; this file does
not construct `M'` as a standalone `MoleculeData`.  Possible edges internal
to that complement form the second term in (5.21); every other allowed edge
is `AL'(F)`.

In Case 1, which is the source family `F`, every edge of `AL'(F)` has both
endpoints in one rooted component.  This is the literal graph statement in
(5.22).  The proof uses clauses (1) and (4) of the printed forbidden set,
while the internal-discarded inclusion uses all six clauses so that (5.21)
also applies to the Case-2 error family.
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

/-- The clusters in the discarded C-molecule `M'`: precisely those outside
every component of `Cl_F` that contains a root cluster. -/
def discardedClusters
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) : Finset Cluster :=
  Finset.univ \ data.rootedComponentUnion F

/-- A possible O-atom has both endpoints in a displayed cluster region. -/
def EdgeInternalTo
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (region : Finset Cluster) (edge : Edge) : Prop :=
  ∃ first ∈ region, ∃ second ∈ region,
    data.EdgeJoins edge first second

/-- The possible overlaps whose two endpoint clusters lie in `M'`. -/
def discardedInternalEdges
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E F : Finset Edge) : Finset Edge := by
  classical
  exact E.filter fun edge ↦
    data.EdgeInternalTo (data.discardedClusters F) edge

/-- An edge is internal to one of the retained, root-containing components
of `Cl_F`.  The root label is existential because several root particles may
belong to the same component. -/
def EdgeInternalToRootedComponent
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (edge : Edge) : Prop :=
  ∃ root : Root, ∃ first ∈ data.rootComponentVertices F root,
    ∃ second ∈ data.rootComponentVertices F root,
      data.EdgeJoins edge first second

omit [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root] in
@[simp]
theorem mem_discardedClusters_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (cluster : Cluster) :
    cluster ∈ data.discardedClusters F ↔
      cluster ∉ data.rootedComponentUnion F := by
  simp [discardedClusters]

omit [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root] in
@[simp]
theorem mem_discardedInternalEdges_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E F : Finset Edge) (edge : Edge) :
    edge ∈ data.discardedInternalEdges E F ↔
      edge ∈ E ∧
        data.EdgeInternalTo (data.discardedClusters F) edge := by
  simp [discardedInternalEdges]

omit [DecidableEq Cluster] [DecidableEq Edge]
    [LinearOrder Edge] [LinearOrder Root] in
/-- Every literal multigraph edge has an unordered endpoint realization. -/
theorem exists_edgeJoins
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (edge : Edge) :
    ∃ first second : Cluster, data.EdgeJoins edge first second := by
  generalize hp : data.clusterGraph.endpoints edge = pair
  induction pair using Sym2.inductionOn with
  | _ first second =>
      exact ⟨first, second, hp⟩

omit [DecidableEq Cluster] [DecidableEq Edge]
    [LinearOrder Edge] [LinearOrder Root] in
/-- If one presentation of an edge has both endpoints outside a region,
then every presentation of that same unordered endpoint pair does too. -/
theorem edgeJoins_endpoints_not_mem
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {region : Finset Cluster} {edge : Edge}
    {first second third fourth : Cluster}
    (hconnects : data.EdgeJoins edge first second)
    (hfirst : first ∉ region) (hsecond : second ∉ region)
    (hother : data.EdgeJoins edge third fourth) :
    third ∉ region ∧ fourth ∉ region := by
  rcases hconnects.order_eq_or_swap hother with hsame | hswap
  · simpa [hsame.1, hsame.2] using And.intro hfirst hsecond
  · simpa [hswap.1, hswap.2] using And.intro hsecond hfirst

omit [DecidableEq Edge] [LinearOrder Edge] in
/-- The operated Case-2 region is contained in the union of all rooted
components of `Cl_F`. -/
theorem componentsThrough_subset_rootedComponentUnion
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (r0 : Root) :
    data.componentsThrough F r0 ⊆ data.rootedComponentUnion F := by
  classical
  intro cluster hcluster
  rw [componentsThrough, Finset.mem_union] at hcluster
  rw [data.mem_rootedComponentUnion_iff]
  rcases hcluster with hbefore | hr0
  · rw [componentsBefore, Finset.mem_biUnion] at hbefore
    rcases hbefore with ⟨root, _, hroot⟩
    exact ⟨root, hroot⟩
  · exact ⟨r0, hr0⟩

omit [DecidableEq Edge] in
/-- Every selected O-atom has both endpoint clusters in a root-containing
component of the selected graph. -/
theorem selection_edge_endpoints_mem_rootedComponentUnion
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) {edge : Edge}
    {first second : Cluster}
    (hedge : edge ∈ data.selection Lambda G)
    (hconnects : data.EdgeJoins edge first second) :
    first ∈ data.rootedComponentUnion (data.selection Lambda G) ∧
      second ∈ data.rootedComponentUnion (data.selection Lambda G) := by
  rcases data.exists_chosenParent_of_mem_selection hedge with
    ⟨root, child, hchildNe, hchildSelected, hchosen⟩
  rcases hchosen.1.2 with ⟨parent, hparentConnects, hdistance⟩
  have hparentSelected : data.SelectedByRoot Lambda G root parent :=
    data.selectedByRoot_parent hchildNe hchildSelected hchosen
      hparentConnects hdistance
  have hchildComponent :
      child ∈ data.rootComponentVertices (data.selection Lambda G) root :=
    (data.mem_rootComponentVertices_iff
      (data.selection Lambda G) root child).mpr
        (data.selectedByRoot_sameComponent_selection
          Lambda G root child hchildSelected)
  have hparentComponent :
      parent ∈ data.rootComponentVertices (data.selection Lambda G) root :=
    (data.mem_rootComponentVertices_iff
      (data.selection Lambda G) root parent).mpr
        (data.selectedByRoot_sameComponent_selection
          Lambda G root parent hparentSelected)
  have hchildUnion :
      child ∈ data.rootedComponentUnion (data.selection Lambda G) :=
    (data.mem_rootedComponentUnion_iff _ child).mpr
      ⟨root, hchildComponent⟩
  have hparentUnion :
      parent ∈ data.rootedComponentUnion (data.selection Lambda G) :=
    (data.mem_rootedComponentUnion_iff _ parent).mpr
      ⟨root, hparentComponent⟩
  rcases hconnects.order_eq_or_swap hparentConnects with hsame | hswap
  · simpa [hsame.1, hsame.2] using And.intro hparentUnion hchildUnion
  · simpa [hswap.1, hswap.2] using And.intro hchildUnion hparentUnion

/-- Range-subtype form of the selected-endpoint theorem. -/
theorem selectionForest_edge_endpoints_mem_rootedComponentUnion
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E) {edge : Edge}
    {first second : Cluster} (hedge : edge ∈ F.1)
    (hconnects : data.EdgeJoins edge first second) :
    first ∈ data.rootedComponentUnion F.1 ∧
      second ∈ data.rootedComponentUnion F.1 := by
  classical
  rcases Finset.mem_image.mp F.2 with ⟨G, _, hselection⟩
  rw [← hselection] at hedge ⊢
  exact data.selection_edge_endpoints_mem_rootedComponentUnion
    Lambda G hedge hconnects

/-- An edge internal to the discarded molecule cannot be selected. -/
theorem not_mem_selectionForest_of_edgeInternalTo_discarded
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E) {edge : Edge}
    (hinternal :
      data.EdgeInternalTo (data.discardedClusters F.1) edge) :
    edge ∉ F.1 := by
  rintro hedge
  rcases hinternal with ⟨first, hfirst, second, _, hconnects⟩
  have hfirstNotRooted :=
    (data.mem_discardedClusters_iff F.1 first).mp hfirst
  exact hfirstNotRooted
    (data.selectionForest_edge_endpoints_mem_rootedComponentUnion
      Lambda E F hedge hconnects).1

omit [DecidableEq Edge] in
/-- None of the six printed forbidden clauses applies to an edge whose two
endpoints both lie in the discarded molecule. -/
theorem not_isForbidden_of_edgeInternalTo_discarded
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime data Lambda F) {edge : Edge}
    (hinternal :
      data.EdgeInternalTo (data.discardedClusters F) edge) :
    ¬ data.IsForbidden regime edge := by
  rcases hinternal with
    ⟨first, hfirstDiscarded, second, hsecondDiscarded, hconnects⟩
  have hfirstNotRooted :=
    (data.mem_discardedClusters_iff F first).mp hfirstDiscarded
  have hsecondNotRooted :=
    (data.mem_discardedClusters_iff F second).mp hsecondDiscarded
  have houtside : ∀ {third fourth : Cluster},
      data.EdgeJoins edge third fourth →
        third ∉ data.rootedComponentUnion F ∧
          fourth ∉ data.rootedComponentUnion F := by
    intro third fourth hother
    exact data.edgeJoins_endpoints_not_mem hconnects
      hfirstNotRooted hsecondNotRooted hother
  cases regime with
  | case1 hall =>
      rintro (hclause1 | hclause2 | hclause3 | hclause4)
      · rcases hclause1 with
          ⟨third, hthird, fourth, hfourth, _, hother⟩
        exact (houtside hother).1 hthird
      · rcases hclause2 with
          ⟨root, _, q, q', third, hthird, fourth, hfourth,
            _, _, _, hother⟩
        exact (houtside hother).1 hthird
      · rcases hclause3 with
          ⟨root, _, q, third, hthird, fourth, hfourth,
            _, _, _, hother, _⟩
        exact (houtside hother).1 hthird
      · rcases hclause4 with
          ⟨root, inside, hinside, outside, _, hother⟩
        have hinsideRooted : inside ∈ data.rootedComponentUnion F :=
          (data.mem_rootedComponentUnion_iff F inside).mpr
            ⟨root, hinside⟩
        exact (houtside hother).1 hinsideRooted
  | case2 boundary =>
      rintro (hclause5 | hclause6)
      · rcases hclause5 with hclause1 | hclause2 | hclause3
        · rcases hclause1 with
            ⟨third, hthird, fourth, hfourth, _, hother⟩
          exact (houtside hother).1
            (data.componentsThrough_subset_rootedComponentUnion
              F boundary.r0 hthird)
        · rcases hclause2 with
            ⟨root, _, q, q', third, hthird, fourth, hfourth,
              _, _, _, hother⟩
          exact (houtside hother).1
            (data.componentsThrough_subset_rootedComponentUnion
              F boundary.r0 hthird)
        · rcases hclause3 with
            ⟨root, _, q, third, hthird, fourth, hfourth,
              _, _, _, hother, _⟩
          exact (houtside hother).1
            (data.componentsThrough_subset_rootedComponentUnion
              F boundary.r0 hthird)
      · rcases hclause6 with
          ⟨outside, _, Q, hother, hQ⟩
        have hQRooted : Q ∈ data.rootedComponentUnion F := by
          rcases hQ with hbefore | hlayer
          · exact data.componentsThrough_subset_rootedComponentUnion
              F boundary.r0 (Finset.mem_union_left _ hbefore)
          · rcases hlayer with hlower | hequal
            · rcases hlower with ⟨q, _, hQlayer⟩
              exact (data.mem_rootedComponentUnion_iff F Q).mpr
                ⟨boundary.r0,
                  (data.mem_rootLayerVertices_iff
                    F boundary.r0 q Q).mp hQlayer |>.1⟩
            · exact (data.mem_rootedComponentUnion_iff F Q).mpr
                ⟨boundary.r0,
                  (data.mem_rootLayerVertices_iff
                    F boundary.r0 (boundary.q0 - 1) Q).mp
                      hequal.1 |>.1⟩
        exact (houtside hother).2 hQRooted

/-- The edge pairs internal to `M'` are all in `AL(F)`, in both the regular
and truncated-error regimes.  This is the source-specific premise needed by
equation (5.21). -/
theorem discardedInternalEdges_subset_allowedSet
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (regime : ForbiddenRegime data Lambda F.1) :
    data.discardedInternalEdges E F.1 ⊆
      penroseAllowedSet E F.1 (data.forbiddenSet E regime) := by
  intro edge hedge
  have hparts :=
    (data.mem_discardedInternalEdges_iff E F.1 edge).mp hedge
  apply Finset.mem_sdiff.mpr
  refine ⟨hparts.1, ?_⟩
  intro hunion
  rcases Finset.mem_union.mp hunion with hedgeSelected | hedgeForbidden
  · exact (data.not_mem_selectionForest_of_edgeInternalTo_discarded
      Lambda E F hparts.2) hedgeSelected
  · exact data.not_isForbidden_of_edgeInternalTo_discarded regime hparts.2
      ((data.mem_forbiddenSet_iff E regime edge).mp hedgeForbidden).2

/-- Equation (5.21) for one literal output of the rooted Penrose map. -/
theorem equation521_rootedTruncatedAllowedSet
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (regime : ForbiddenRegime data Lambda F.1) :
    penroseAllowedSet E F.1 (data.forbiddenSet E regime) =
      data.discardedInternalEdges E F.1 ∪
        penroseAllowedPrime E F.1 (data.forbiddenSet E regime)
          (data.discardedInternalEdges E F.1) :=
  equation521_allowedSet_decomposition E F.1
    (data.forbiddenSet E regime)
    (data.discardedInternalEdges E F.1)
    (data.discardedInternalEdges_subset_allowedSet
      Lambda E F regime)

/-- In Case 1, an allowed edge with at least one retained endpoint has both
endpoints in one root-containing component of `Cl_F`. -/
theorem edgeInternalToRootedComponent_of_case1_allowed_of_not_discarded
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {E F : Finset Edge}
    (hall : data.AllRootComponentsSmall Lambda F) {edge : Edge}
    (hallowed :
      edge ∈ penroseAllowedSet E F
        (data.forbiddenSet E (.case1 hall)))
    (hnotDiscarded :
      ¬ data.EdgeInternalTo (data.discardedClusters F) edge) :
    data.EdgeInternalToRootedComponent F edge := by
  have hallowedParts := Finset.mem_sdiff.mp hallowed
  have hedgeE : edge ∈ E := hallowedParts.1
  have hedgeNotForbidden : ¬ data.IsForbidden (.case1 hall) edge := by
    intro hforbidden
    exact hallowedParts.2 (Finset.mem_union_right F
      ((data.mem_forbiddenSet_iff E (.case1 hall) edge).mpr
        ⟨hedgeE, hforbidden⟩))
  rcases data.exists_edgeJoins edge with ⟨first, second, hconnects⟩
  have honeRooted : first ∈ data.rootedComponentUnion F ∨
      second ∈ data.rootedComponentUnion F := by
    by_contra hneither
    apply hnotDiscarded
    exact ⟨first,
      (data.mem_discardedClusters_iff F first).mpr
        (fun hfirst ↦ hneither (Or.inl hfirst)),
      second,
      (data.mem_discardedClusters_iff F second).mpr
        (fun hsecond ↦ hneither (Or.inr hsecond)),
      hconnects⟩
  have orient
      {inside outside : Cluster}
      (hinside : inside ∈ data.rootedComponentUnion F)
      (hjoins : data.EdgeJoins edge inside outside) :
      ∃ root : Root,
        inside ∈ data.rootComponentVertices F root ∧
          outside ∈ data.rootComponentVertices F root := by
    rcases (data.mem_rootedComponentUnion_iff F inside).mp hinside with
      ⟨root, hinsideRoot⟩
    have houtsideRooted : outside ∈ data.rootedComponentUnion F := by
      by_contra houtside
      apply hedgeNotForbidden
      exact Or.inr (Or.inr (Or.inr
        ⟨root, inside, hinsideRoot, outside,
          by
            intro otherRoot hother
            exact houtside
              ((data.mem_rootedComponentUnion_iff F outside).mpr
                ⟨otherRoot, hother⟩),
          hjoins⟩))
    have hsame : data.SameComponentAt F inside outside := by
      by_contra hnotsame
      apply hedgeNotForbidden
      exact Or.inl
        ⟨inside, hinside, outside, houtsideRooted, hnotsame, hjoins⟩
    exact ⟨root, hinsideRoot,
      data.rootComponentVertices_closed F root hinsideRoot hsame⟩
  rcases honeRooted with hfirst | hsecond
  · rcases orient hfirst hconnects with
      ⟨root, hfirstRoot, hsecondRoot⟩
    exact ⟨root, first, hfirstRoot, second, hsecondRoot, hconnects⟩
  · rcases orient hsecond (data.clusterGraph.connects_symm hconnects) with
      ⟨root, hsecondRoot, hfirstRoot⟩
    exact ⟨root, first, hfirstRoot, second, hsecondRoot, hconnects⟩

/-- Equation (5.22): in the regular Case-1 family, every edge of `AL'(F)`
is internal to one retained component of `M`. -/
theorem equation522_penroseAllowedPrime_internal
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {E : Finset Edge}
    (F : data.SelectionForest Lambda E)
    (hall : data.AllRootComponentsSmall Lambda F.1) {edge : Edge}
    (hedge : edge ∈
      penroseAllowedPrime E F.1 (data.forbiddenSet E (.case1 hall))
        (data.discardedInternalEdges E F.1)) :
    data.EdgeInternalToRootedComponent F.1 edge := by
  have hparts := Finset.mem_sdiff.mp hedge
  apply data.edgeInternalToRootedComponent_of_case1_allowed_of_not_discarded
    hall hparts.1
  intro hinternal
  exact hparts.2
    ((data.mem_discardedInternalEdges_iff E F.1 edge).mpr
      ⟨(Finset.mem_sdiff.mp hparts.1).1, hinternal⟩)

end

end RootedTruncatedPenroseData

end Boltzmann.Combinatorics
