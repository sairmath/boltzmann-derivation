module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseAllowed

/-!
# Component sizes of rooted truncated Penrose outputs

This file proves the connected-component size classification used after the
rooted and truncated Penrose selection in Proposition 5.10.  Components are
the literal quotient components of `graphAt F`; root labels only identify
components containing their root clusters and are never used as component
identities.

In Case 1, every rooted component has fewer than `Lambda` vertices.  Every
other selected-graph component is isolated, because every selected edge has
both endpoints in the union of rooted components.  Hence all components have
size strictly below `Lambda` when `2 <= Lambda`.

In Case 2, selected edges have both endpoints in the components processed
through the first oversized leader `r0`.  Components before `r0` are small,
the component of `r0` has exactly `Lambda` vertices, and every component
outside the processed region is isolated.  Thus all components have size at
most `Lambda`, with the component of `r0` uniquely attaining `Lambda`.
Parallel edge identities remain literal throughout; only connectivity
forgets edge identity.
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
/-- A quotient component containing a displayed root cluster is exactly the
root component attached to that root label. -/
theorem componentVertices_eq_rootComponentVertices_of_root_mem
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (component : (data.graphAt F).Component)
    (root : Root)
    (hroot : data.rootCluster root ∈
      (data.graphAt F).componentVertices component) :
    (data.graphAt F).componentVertices component =
      data.rootComponentVertices F root := by
  ext cluster
  rw [(data.graphAt F).mem_componentVertices_iff,
    data.mem_rootComponentVertices_iff]
  have hrootComponent :
      (data.graphAt F).componentOf (data.rootCluster root) = component :=
    ((data.graphAt F).mem_componentVertices_iff component
      (data.rootCluster root)).mp hroot
  constructor
  · intro hclusterComponent
    exact ((data.graphAt F).componentOf_eq_iff
      (data.rootCluster root) cluster).mp
        (hrootComponent.trans hclusterComponent.symm)
  · intro hsame
    have hcomponentEq := ((data.graphAt F).componentOf_eq_iff
      (data.rootCluster root) cluster).mpr hsame
    exact hcomponentEq.symm.trans hrootComponent

omit [DecidableEq Cluster] [DecidableEq Edge]
    [LinearOrder Edge] [LinearOrder Root] in
/-- If one vertex of a quotient component lies in a displayed root
component, the quotient component is that root component. -/
theorem componentVertices_eq_rootComponentVertices_of_common_mem
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (component : (data.graphAt F).Component)
    (root : Root) {cluster : Cluster}
    (hcomponent : cluster ∈
      (data.graphAt F).componentVertices component)
    (hrootComponent : cluster ∈ data.rootComponentVertices F root) :
    (data.graphAt F).componentVertices component =
      data.rootComponentVertices F root := by
  have hclusterQuotient :
      (data.graphAt F).componentOf cluster = component :=
    ((data.graphAt F).mem_componentVertices_iff component cluster).mp
      hcomponent
  have hrootClusterSame : data.SameComponentAt F
      (data.rootCluster root) cluster :=
    (data.mem_rootComponentVertices_iff F root cluster).mp hrootComponent
  have hrootQuotient :
      (data.graphAt F).componentOf (data.rootCluster root) = component :=
    ((data.graphAt F).componentOf_eq_iff
      (data.rootCluster root) cluster).mpr hrootClusterSame |>.trans
        hclusterQuotient
  apply data.componentVertices_eq_rootComponentVertices_of_root_mem
    F component root
  rw [(data.graphAt F).mem_componentVertices_iff]
  exact hrootQuotient

/-- Connectivity in a selected output either stays inside the union of
root-containing components or is reflexive at one isolated outside vertex. -/
theorem sameComponentAt_rooted_or_eq_of_selectionForest
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E) {first second : Cluster}
    (hsame : data.SameComponentAt F.1 first second) :
    (first ∈ data.rootedComponentUnion F.1 ∧
        second ∈ data.rootedComponentUnion F.1) ∨
      first = second := by
  induction hsame with
  | rel first second hadjacent =>
      rcases hadjacent with ⟨edge, hconnects⟩
      exact Or.inl
        (data.selectionForest_edge_endpoints_mem_rootedComponentUnion
          Lambda E F edge.2 hconnects)
  | refl vertex => exact Or.inr rfl
  | symm first second _ ih =>
      rcases ih with hrooted | heq
      · exact Or.inl ⟨hrooted.2, hrooted.1⟩
      · exact Or.inr heq.symm
  | trans first middle last _ _ ihFirst ihSecond =>
      rcases ihFirst with hfirstRooted | hfirstEq
      · rcases ihSecond with hsecondRooted | hsecondEq
        · exact Or.inl ⟨hfirstRooted.1, hsecondRooted.2⟩
        · subst last
          exact Or.inl hfirstRooted
      · subst middle
        exact ihSecond

/-- A connected vertex outside every root-containing component of a selected
output is the same vertex. -/
theorem sameComponentAt_eq_of_not_mem_rootedComponentUnion
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E) {first second : Cluster}
    (hfirst : first ∉ data.rootedComponentUnion F.1)
    (hsame : data.SameComponentAt F.1 first second) :
    first = second := by
  rcases data.sameComponentAt_rooted_or_eq_of_selectionForest
    Lambda E F hsame with hrooted | heq
  · exact False.elim (hfirst hrooted.1)
  · exact heq

/-- A quotient component whose representative lies outside every rooted
component of a selected output is a singleton. -/
theorem componentVertices_eq_singleton_of_not_mem_rootedComponentUnion
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (component : (data.graphAt F.1).Component)
    (houtside : (data.graphAt F.1).componentRepresentative component ∉
      data.rootedComponentUnion F.1) :
    (data.graphAt F.1).componentVertices component =
      {(data.graphAt F.1).componentRepresentative component} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨(data.graphAt F.1).componentRepresentative_mem_componentVertices
    component, ?_⟩
  intro cluster hcluster
  have hrepresentativeComponent :
      (data.graphAt F.1).componentOf
          ((data.graphAt F.1).componentRepresentative component) =
        component :=
    ((data.graphAt F.1).mem_componentVertices_iff component _).mp
      ((data.graphAt F.1).componentRepresentative_mem_componentVertices
        component)
  have hclusterComponent :
      (data.graphAt F.1).componentOf cluster = component :=
    ((data.graphAt F.1).mem_componentVertices_iff component cluster).mp
      hcluster
  have hsame : data.SameComponentAt F.1
      ((data.graphAt F.1).componentRepresentative component) cluster :=
    ((data.graphAt F.1).componentOf_eq_iff _ _).mp
      (hrepresentativeComponent.trans hclusterComponent.symm)
  exact (data.sameComponentAt_eq_of_not_mem_rootedComponentUnion
    Lambda E F (first :=
      (data.graphAt F.1).componentRepresentative component)
      (second := cluster) houtside hsame).symm

/-- Case 1 of the rooted construction: every connected component of the
selected graph has strictly fewer than `Lambda` cluster vertices. -/
theorem output_component_card_lt_case1
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} (E : Finset Edge) (htwo : 2 ≤ Lambda)
    (F : data.SelectionForest Lambda E)
    (hall : data.AllRootComponentsSmall Lambda F.1)
    (component : (data.graphAt F.1).Component) :
    ((data.graphAt F.1).componentVertices component).card < Lambda := by
  let representative :=
    (data.graphAt F.1).componentRepresentative component
  by_cases hrooted : representative ∈ data.rootedComponentUnion F.1
  · rcases (data.mem_rootedComponentUnion_iff F.1 representative).mp
      hrooted with ⟨root, hroot⟩
    have hcomponent :=
      (data.graphAt F.1).componentRepresentative_mem_componentVertices
        component
    rw [data.componentVertices_eq_rootComponentVertices_of_common_mem
      F.1 component root hcomponent hroot]
    exact hall root
  · rw [data.componentVertices_eq_singleton_of_not_mem_rootedComponentUnion
      Lambda E F component hrooted, Finset.card_singleton]
    omega

omit [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] in
/-- In any graph, every root component strictly before the first oversized
leader has fewer than `Lambda` vertices.  The root itself need not be the
leader of its component. -/
theorem rootComponent_card_lt_of_lt_firstOversized
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge} {r0 root : Root}
    (hfirst : data.IsFirstOversizedLeader Lambda F r0)
    (hroot : root < r0) :
    (data.rootComponentVertices F root).card < Lambda := by
  rcases data.exists_componentLeader_same F root with
    ⟨leader, hleader, hleaderRoot⟩
  have hleaderLe : leader ≤ root :=
    data.componentLeader_le_of_same hleader hleaderRoot
  have hleaderLt : leader < r0 := hleaderLe.trans_lt hroot
  have hnotOversized := hfirst.2 leader hleaderLt
  have hsmall : (data.rootComponentVertices F leader).card < Lambda :=
    Nat.lt_of_not_ge (fun hlarge ↦ hnotOversized ⟨hleader, hlarge⟩)
  rw [← data.rootComponentVertices_eq_of_same F hleaderRoot]
  exact hsmall

omit [DecidableEq Edge] in
/-- Before truncation is transferred to a range output, every selected edge
has both endpoints in the components processed through the first oversized
leader. -/
theorem selection_edge_endpoints_mem_componentsThrough_of_firstOversized
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {G : Finset Edge} {r0 : Root}
    (hfirst : data.IsFirstOversizedLeader Lambda G r0)
    {edge : Edge} {first second : Cluster}
    (hedge : edge ∈ data.selection Lambda G)
    (hconnects : data.EdgeJoins edge first second) :
    first ∈ data.componentsThrough (data.selection Lambda G) r0 ∧
      second ∈ data.componentsThrough (data.selection Lambda G) r0 := by
  rcases data.exists_chosenParent_of_mem_selection hedge with
    ⟨root, child, hchildNe, hchildSelected, hchosen⟩
  rcases hchosen.1.2 with ⟨parent, hparentConnects, hdistance⟩
  have hparentSelected : data.SelectedByRoot Lambda G root parent :=
    data.selectedByRoot_parent hchildNe hchildSelected hchosen
      hparentConnects hdistance
  have selectedMemThrough : ∀ {selectedRoot : Root} {cluster : Cluster},
      data.SelectedByRoot Lambda G selectedRoot cluster →
        cluster ∈ data.componentsThrough
          (data.selection Lambda G) r0 := by
    intro selectedRoot cluster hselected
    have hclusterComponent : cluster ∈
        data.rootComponentVertices
          (data.selection Lambda G) selectedRoot :=
      (data.mem_rootComponentVertices_iff
        (data.selection Lambda G) selectedRoot cluster).mpr
          (data.selectedByRoot_sameComponent_selection
            Lambda G selectedRoot cluster hselected)
    rcases hselected with hactive | hstopping
    · have hrootLt := data.activeFullLeader_lt_firstOversized
        hactive.1 hfirst
      apply Finset.mem_union.mpr
      apply Or.inl
      rw [componentsBefore, Finset.mem_biUnion]
      exact ⟨selectedRoot, Finset.mem_filter.mpr
        ⟨Finset.mem_univ selectedRoot, hrootLt⟩, hclusterComponent⟩
    · have hrootEq : selectedRoot = r0 :=
        data.firstOversizedLeader_unique hstopping.1 hfirst
      subst selectedRoot
      exact Finset.mem_union.mpr (Or.inr hclusterComponent)
  have hchildThrough := selectedMemThrough hchildSelected
  have hparentThrough := selectedMemThrough hparentSelected
  rcases hconnects.order_eq_or_swap hparentConnects with hsame | hswap
  · simpa [hsame.1, hsame.2] using
      And.intro hparentThrough hchildThrough
  · simpa [hswap.1, hswap.2] using
      And.intro hchildThrough hparentThrough

/-- Range-subtype form of the Case-2 endpoint theorem.  The Case-2 boundary
on the selected output determines the same first oversized leader in any
chosen preimage of that output. -/
theorem selectionForest_case2_edge_endpoints_mem_componentsThrough
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (boundary : ForbiddenCase2Data data Lambda F.1)
    {edge : Edge} {first second : Cluster} (hedge : edge ∈ F.1)
    (hconnects : data.EdgeJoins edge first second) :
    first ∈ data.componentsThrough F.1 boundary.r0 ∧
      second ∈ data.componentsThrough F.1 boundary.r0 := by
  classical
  rcases F with ⟨F, hF⟩
  rcases Finset.mem_image.mp hF with ⟨G, _, hselection⟩
  subst F
  have hfirstG := data.firstOversizedLeader_original_of_case2_selection
    Lambda G boundary
  exact
    data.selection_edge_endpoints_mem_componentsThrough_of_firstOversized
      hfirstG hedge hconnects

/-- Case-2 connectivity either stays in the region processed through `r0`
or is reflexive at one isolated outside vertex. -/
theorem sameComponentAt_componentsThrough_or_eq_of_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (boundary : ForbiddenCase2Data data Lambda F.1)
    {first second : Cluster}
    (hsame : data.SameComponentAt F.1 first second) :
    (first ∈ data.componentsThrough F.1 boundary.r0 ∧
        second ∈ data.componentsThrough F.1 boundary.r0) ∨
      first = second := by
  induction hsame with
  | rel first second hadjacent =>
      rcases hadjacent with ⟨edge, hconnects⟩
      exact Or.inl
        (data.selectionForest_case2_edge_endpoints_mem_componentsThrough
          Lambda E F boundary edge.2 hconnects)
  | refl vertex => exact Or.inr rfl
  | symm first second _ ih =>
      rcases ih with hthrough | heq
      · exact Or.inl ⟨hthrough.2, hthrough.1⟩
      · exact Or.inr heq.symm
  | trans first middle last _ _ ihFirst ihSecond =>
      rcases ihFirst with hfirstThrough | hfirstEq
      · rcases ihSecond with hsecondThrough | hsecondEq
        · exact Or.inl ⟨hfirstThrough.1, hsecondThrough.2⟩
        · subst last
          exact Or.inl hfirstThrough
      · subst middle
        exact ihSecond

/-- A connected vertex outside the Case-2 operated region is the same
vertex. -/
theorem sameComponentAt_eq_of_not_mem_componentsThrough_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (boundary : ForbiddenCase2Data data Lambda F.1)
    {first second : Cluster}
    (hfirst : first ∉ data.componentsThrough F.1 boundary.r0)
    (hsame : data.SameComponentAt F.1 first second) :
    first = second := by
  rcases data.sameComponentAt_componentsThrough_or_eq_of_case2
    Lambda E F boundary hsame with hthrough | heq
  · exact False.elim (hfirst hthrough.1)
  · exact heq

/-- A quotient component outside the Case-2 operated region is a singleton. -/
theorem componentVertices_eq_singleton_of_not_mem_componentsThrough_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (boundary : ForbiddenCase2Data data Lambda F.1)
    (component : (data.graphAt F.1).Component)
    (houtside : (data.graphAt F.1).componentRepresentative component ∉
      data.componentsThrough F.1 boundary.r0) :
    (data.graphAt F.1).componentVertices component =
      {(data.graphAt F.1).componentRepresentative component} := by
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨(data.graphAt F.1).componentRepresentative_mem_componentVertices
    component, ?_⟩
  intro cluster hcluster
  have hrepresentativeComponent :
      (data.graphAt F.1).componentOf
          ((data.graphAt F.1).componentRepresentative component) =
        component :=
    ((data.graphAt F.1).mem_componentVertices_iff component _).mp
      ((data.graphAt F.1).componentRepresentative_mem_componentVertices
        component)
  have hclusterComponent :
      (data.graphAt F.1).componentOf cluster = component :=
    ((data.graphAt F.1).mem_componentVertices_iff component cluster).mp
      hcluster
  have hsame : data.SameComponentAt F.1
      ((data.graphAt F.1).componentRepresentative component) cluster :=
    ((data.graphAt F.1).componentOf_eq_iff _ _).mp
      (hrepresentativeComponent.trans hclusterComponent.symm)
  exact (data.sameComponentAt_eq_of_not_mem_componentsThrough_case2
    Lambda E F boundary
      (first := (data.graphAt F.1).componentRepresentative component)
      (second := cluster) houtside hsame).symm

/-- Case 2: every connected component of the selected graph has at most
`Lambda` cluster vertices. -/
theorem output_component_card_le_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (boundary : ForbiddenCase2Data data Lambda F.1)
    (component : (data.graphAt F.1).Component) :
    ((data.graphAt F.1).componentVertices component).card ≤ Lambda := by
  let representative :=
    (data.graphAt F.1).componentRepresentative component
  by_cases hthrough : representative ∈
      data.componentsThrough F.1 boundary.r0
  · rcases Finset.mem_union.mp hthrough with hbefore | hr0
    · rw [componentsBefore, Finset.mem_biUnion] at hbefore
      rcases hbefore with ⟨root, hrootIndex, hrootComponent⟩
      have hrootLt := (Finset.mem_filter.mp hrootIndex).2
      have hcomponent :=
        (data.graphAt F.1).componentRepresentative_mem_componentVertices
          component
      rw [data.componentVertices_eq_rootComponentVertices_of_common_mem
        F.1 component root hcomponent hrootComponent]
      exact (data.rootComponent_card_lt_of_lt_firstOversized
        boundary.firstOversized hrootLt).le
    · have hcomponent :=
        (data.graphAt F.1).componentRepresentative_mem_componentVertices
          component
      rw [data.componentVertices_eq_rootComponentVertices_of_common_mem
        F.1 component boundary.r0 hcomponent hr0,
        boundary.component_card_eq]
  · rw [data.componentVertices_eq_singleton_of_not_mem_componentsThrough_case2
      Lambda E F boundary component hthrough, Finset.card_singleton]
    exact boundary.one_le_Lambda

omit [DecidableEq Edge] in
/-- The quotient component containing the first oversized root is exactly
its displayed root-component finset. -/
theorem boundaryComponentVertices_eq_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F) :
    (data.graphAt F).componentVertices
        ((data.graphAt F).componentOf (data.rootCluster boundary.r0)) =
      data.rootComponentVertices F boundary.r0 := by
  apply data.componentVertices_eq_rootComponentVertices_of_root_mem
    F ((data.graphAt F).componentOf (data.rootCluster boundary.r0))
      boundary.r0
  rw [(data.graphAt F).mem_componentVertices_iff]

omit [DecidableEq Edge] in
/-- The quotient component containing the first oversized root has exactly
`Lambda` cluster vertices. -/
theorem boundaryComponent_card_eq_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge}
    (boundary : ForbiddenCase2Data data Lambda F) :
    ((data.graphAt F).componentVertices
      ((data.graphAt F).componentOf
        (data.rootCluster boundary.r0))).card = Lambda := by
  rw [data.boundaryComponentVertices_eq_case2 boundary,
    boundary.component_card_eq]

/-- Any Case-2 component attaining the capacity is the component containing
the first oversized root. -/
theorem component_eq_boundary_of_card_eq_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (boundary : ForbiddenCase2Data data Lambda F.1)
    (component : (data.graphAt F.1).Component)
    (hcard : ((data.graphAt F.1).componentVertices component).card =
      Lambda) :
    component = (data.graphAt F.1).componentOf
      (data.rootCluster boundary.r0) := by
  let representative :=
    (data.graphAt F.1).componentRepresentative component
  by_cases hthrough : representative ∈
      data.componentsThrough F.1 boundary.r0
  · rcases Finset.mem_union.mp hthrough with hbefore | hr0
    · rw [componentsBefore, Finset.mem_biUnion] at hbefore
      rcases hbefore with ⟨root, hrootIndex, hrootComponent⟩
      have hrootLt := (Finset.mem_filter.mp hrootIndex).2
      have hcomponent :=
        (data.graphAt F.1).componentRepresentative_mem_componentVertices
          component
      have hcomponentEq :=
        data.componentVertices_eq_rootComponentVertices_of_common_mem
          F.1 component root hcomponent hrootComponent
      have hsmall := data.rootComponent_card_lt_of_lt_firstOversized
        boundary.firstOversized hrootLt
      rw [hcomponentEq] at hcard
      exact False.elim (by omega)
    · have hrepresentativeComponent :
          (data.graphAt F.1).componentOf representative = component :=
        ((data.graphAt F.1).mem_componentVertices_iff component
          representative).mp
            ((data.graphAt F.1).componentRepresentative_mem_componentVertices
              component)
      have hsame : data.SameComponentAt F.1
          (data.rootCluster boundary.r0) representative :=
        (data.mem_rootComponentVertices_iff F.1 boundary.r0
          representative).mp hr0
      have hrootRepresentative := ((data.graphAt F.1).componentOf_eq_iff
        (data.rootCluster boundary.r0) representative).mpr hsame
      exact hrepresentativeComponent.symm.trans hrootRepresentative.symm
  · have hsingleton :=
      data.componentVertices_eq_singleton_of_not_mem_componentsThrough_case2
        Lambda E F boundary component hthrough
    rw [hsingleton, Finset.card_singleton] at hcard
    have htwo := boundary.two_le_Lambda
    exact False.elim (by omega)

/-- Case 2 has a unique quotient component of cardinality exactly
`Lambda`, namely the component containing the first oversized root. -/
theorem existsUnique_output_component_card_eq_case2
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (F : data.SelectionForest Lambda E)
    (boundary : ForbiddenCase2Data data Lambda F.1) :
    ∃! component : (data.graphAt F.1).Component,
      ((data.graphAt F.1).componentVertices component).card = Lambda := by
  refine ⟨(data.graphAt F.1).componentOf
      (data.rootCluster boundary.r0),
    data.boundaryComponent_card_eq_case2 boundary, ?_⟩
  intro component hcard
  exact data.component_eq_boundary_of_card_eq_case2
    Lambda E F boundary component hcard

end

end RootedTruncatedPenroseData

end Boltzmann.Combinatorics
