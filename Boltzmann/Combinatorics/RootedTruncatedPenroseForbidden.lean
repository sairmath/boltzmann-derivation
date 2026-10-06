module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseForest

/-!
# Disjointness of the rooted Penrose forbidden set

The six forbidden clauses on paper page 47 never classify an edge already in
the selected forest `F` as forbidden.  This file proves that fact directly
from literal multigraph connectivity and graph distance.  Consequently
`F ∩ FB(F) = empty` for either printed forbidden-set regime.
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
/-- A rooted component is closed under `Cl_F` connectivity. -/
theorem rootComponentVertices_closed
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (root : Root) {first second : Cluster}
    (hfirst : first ∈ data.rootComponentVertices F root)
    (hsame : data.SameComponentAt F first second) :
    second ∈ data.rootComponentVertices F root := by
  rw [data.mem_rootComponentVertices_iff] at hfirst ⊢
  exact Relation.EqvGen.trans _ _ _ hfirst hsame

omit [DecidableEq Edge] [LinearOrder Edge] in
/-- The union of components processed before a root cutoff is closed under
`Cl_F` connectivity. -/
theorem componentsBefore_closed
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (cutoff : Root) {first second : Cluster}
    (hfirst : first ∈ data.componentsBefore F cutoff)
    (hsame : data.SameComponentAt F first second) :
    second ∈ data.componentsBefore F cutoff := by
  classical
  rw [componentsBefore, Finset.mem_biUnion] at hfirst ⊢
  rcases hfirst with ⟨root, hroot, hfirst⟩
  exact ⟨root, hroot,
    data.rootComponentVertices_closed F root hfirst hsame⟩

omit [DecidableEq Edge] [LinearOrder Edge] in
/-- The Case-2 operated region `Cl_F(<= r0)` is closed under `Cl_F`
connectivity. -/
theorem componentsThrough_closed
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (r0 : Root) {first second : Cluster}
    (hfirst : first ∈ data.componentsThrough F r0)
    (hsame : data.SameComponentAt F first second) :
    second ∈ data.componentsThrough F r0 := by
  rw [componentsThrough, Finset.mem_union] at hfirst ⊢
  rcases hfirst with hbefore | hr0
  · exact Or.inl (data.componentsBefore_closed F r0 hbefore hsame)
  · exact Or.inr (data.rootComponentVertices_closed F r0 hr0 hsame)

omit [DecidableEq Cluster] [DecidableEq Edge]
    [LinearOrder Edge] [LinearOrder Root] in
/-- Clause (1) cannot contain an edge already in `F`, because that edge
itself connects its endpoints in `Cl_F`. -/
theorem not_forbiddenClause1Within_of_mem
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {F : Finset Edge} {region : Finset Cluster} {edge : Edge}
    (hedge : edge ∈ F) :
    ¬ data.ForbiddenClause1Within F region edge := by
  rintro ⟨first, _, second, _, hnotSame, hconnects⟩
  exact hnotSame (data.sameComponentAt_of_mem_connects hedge hconnects)

omit [DecidableEq Edge] [LinearOrder Edge] in
/-- Clause (2) cannot contain an edge of `F`: adjacent vertices have root
distances differing by at most one. -/
theorem not_forbiddenClause2Within_of_mem
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {F : Finset Edge} {region : Finset Cluster} {edge : Edge}
    (hedge : edge ∈ F) :
    ¬ data.ForbiddenClause2Within F region edge := by
  rintro ⟨root, _, q, q', first, _, second, _, hfirstLayer,
    hsecondLayer, hgap, hconnects⟩
  have hfirstDistance :=
    (data.mem_rootLayerVertices_iff F root q first).mp hfirstLayer |>.2
  have hsecondDistance :=
    (data.mem_rootLayerVertices_iff F root q' second).mp hsecondLayer |>.2
  by_cases heq : first = second
  · subst second
    omega
  · have hadj : (data.graphAt F).simpleGraph.Adj first second :=
      ((data.graphAt F).simpleGraph_adj first second).mpr
        ⟨heq, ⟨⟨edge, hedge⟩, hconnects⟩⟩
    have hdiff := hadj.diff_dist_adj (u := data.rootCluster root)
    change data.rootDistance F root second =
        data.rootDistance F root first ∨
      data.rootDistance F root second =
          data.rootDistance F root first + 1 ∨
      data.rootDistance F root second =
          data.rootDistance F root first - 1 at hdiff
    omega

omit [DecidableEq Cluster] [DecidableEq Edge] in
/-- Clause (3) explicitly requires an edge outside `F`. -/
theorem not_forbiddenClause3Within_of_mem
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {F : Finset Edge} {region : Finset Cluster} {edge : Edge}
    (hedge : edge ∈ F) :
    ¬ data.ForbiddenClause3Within F region edge := by
  rintro ⟨_, _, _, _, _, _, _, _, _, hedgeNotF, _⟩
  exact hedgeNotF hedge

omit [DecidableEq Cluster] [DecidableEq Edge]
    [LinearOrder Edge] [LinearOrder Root] in
/-- Clause (4) cannot contain an edge of `F`, since its outside endpoint would
then belong to the displayed rooted component. -/
theorem not_forbiddenClause4_of_mem
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {F : Finset Edge} {edge : Edge} (hedge : edge ∈ F) :
    ¬ data.ForbiddenClause4 F edge := by
  rintro ⟨root, inside, hinside, outside, houtside, hconnects⟩
  have hsame := data.sameComponentAt_of_mem_connects hedge hconnects
  exact houtside root
    (data.rootComponentVertices_closed F root hinside hsame)

omit [DecidableEq Edge] in
/-- Clause (5), being the restriction of clauses (1)--(3), cannot contain an
edge already in `F`. -/
theorem not_forbiddenClause5_of_mem
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge}
    (case2 : ForbiddenCase2Data data Lambda F) {edge : Edge}
    (hedge : edge ∈ F) :
    ¬ data.ForbiddenClause5 case2 edge := by
  rintro (hclause1 | hclause2 | hclause3)
  · exact data.not_forbiddenClause1Within_of_mem hedge hclause1
  · exact data.not_forbiddenClause2Within_of_mem hedge hclause2
  · exact data.not_forbiddenClause3Within_of_mem hedge hclause3

omit [DecidableEq Edge] in
/-- Clause (6) cannot contain an edge of `F`: its inside target would connect
the alleged outside endpoint back into the operated region. -/
theorem not_forbiddenClause6_of_mem
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge}
    (case2 : ForbiddenCase2Data data Lambda F) {edge : Edge}
    (hedge : edge ∈ F) :
    ¬ data.ForbiddenClause6 case2 edge := by
  rintro ⟨outside, houtside, Q, hconnects, hQ⟩
  have hQThrough : Q ∈ data.componentsThrough F case2.r0 := by
    rw [componentsThrough, Finset.mem_union]
    rcases hQ with hbefore | hremaining
    · exact Or.inl hbefore
    · rcases hremaining with hlower | hequal
      · rcases hlower with ⟨q, _, hQlayer⟩
        exact Or.inr
          ((data.mem_rootLayerVertices_iff F case2.r0 q Q).mp
            hQlayer).1
      · exact Or.inr
          ((data.mem_rootLayerVertices_iff F case2.r0 _ Q).mp hequal.1).1
  have hsame : data.SameComponentAt F Q outside :=
    (data.sameComponentAt_of_mem_connects hedge hconnects).symm
  exact houtside
    (data.componentsThrough_closed F case2.r0 hQThrough hsame)

omit [DecidableEq Edge] in
/-- No selected edge satisfies the printed forbidden predicate in either
regime. -/
theorem not_isForbidden_of_mem
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime data Lambda F) {edge : Edge}
    (hedge : edge ∈ F) :
    ¬ data.IsForbidden regime edge := by
  cases regime with
  | case1 _ =>
      rintro (hclause1 | hclause2 | hclause3 | hclause4)
      · exact data.not_forbiddenClause1Within_of_mem hedge hclause1
      · exact data.not_forbiddenClause2Within_of_mem hedge hclause2
      · exact data.not_forbiddenClause3Within_of_mem hedge hclause3
      · exact data.not_forbiddenClause4_of_mem hedge hclause4
  | case2 boundary =>
      rintro (hclause5 | hclause6)
      · exact data.not_forbiddenClause5_of_mem boundary hedge hclause5
      · exact data.not_forbiddenClause6_of_mem boundary hedge hclause6

omit [DecidableEq Edge] in
/-- The selected forest and its exact finite forbidden set are disjoint. -/
theorem disjoint_forbiddenSet
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (E : Finset Edge) {Lambda : ℕ} {F : Finset Edge}
    (regime : ForbiddenRegime data Lambda F) :
    Disjoint F (data.forbiddenSet E regime) := by
  rw [Finset.disjoint_left]
  intro edge hedgeF hedgeForbidden
  exact data.not_isForbidden_of_mem regime hedgeF
    ((data.mem_forbiddenSet_iff E regime edge).mp hedgeForbidden).2

end

end RootedTruncatedPenroseData

end Boltzmann.Combinatorics
