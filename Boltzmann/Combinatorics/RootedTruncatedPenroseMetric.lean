module

public import Boltzmann.Combinatorics.RootedTruncatedPenroseRegime

/-!
# Metric preservation of the rooted Penrose forest

The selected parent edges form a breadth-first forest.  For every cluster
actually reached by an active root, its distance from that root in the
selected graph is exactly its distance in the original graph `Cl_G`.  This is
the metric invariant used by forbidden clauses (2), (3), and (6).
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
/-- Adding literal edge identities only adds adjacency to the auxiliary simple
graph. -/
theorem graphAt_simpleGraph_mono
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {F G : Finset Edge} (hFG : F ⊆ G) :
    (data.graphAt F).simpleGraph ≤ (data.graphAt G).simpleGraph := by
  intro first second hadjacent
  have hadjacentData :=
    ((data.graphAt F).simpleGraph_adj first second).mp hadjacent
  rcases hadjacentData.2 with ⟨edge, hconnects⟩
  exact ((data.graphAt G).simpleGraph_adj first second).mpr
    ⟨hadjacentData.1, ⟨⟨edge.1, hFG edge.2⟩, hconnects⟩⟩

omit [DecidableEq Cluster] [DecidableEq Edge]
    [LinearOrder Edge] [LinearOrder Root] in
/-- On vertices connected in the smaller graph, adding edges can only shorten
root distance. -/
theorem rootDistance_anti_of_subset
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    {F G : Finset Edge} (hFG : F ⊆ G)
    (root : Root) (cluster : Cluster)
    (hsameF : data.SameComponentAt F
      (data.rootCluster root) cluster) :
    data.rootDistance G root cluster ≤
      data.rootDistance F root cluster := by
  have hreachableF : (data.graphAt F).simpleGraph.Reachable
      (data.rootCluster root) cluster :=
    ((data.graphAt F).simpleGraph_reachable_iff
      (data.rootCluster root) cluster).mpr hsameF
  exact hreachableF.dist_anti (data.graphAt_simpleGraph_mono hFG)

omit [DecidableEq Edge] in
/-- Breadth-first parent selection preserves the root distance of every
reached cluster exactly. -/
theorem rootDistance_selection_eq
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (G : Finset Edge) (root : Root) (cluster : Cluster)
    (hselected : data.SelectedByRoot Lambda G root cluster) :
    data.rootDistance (data.selection Lambda G) root cluster =
      data.rootDistance G root cluster := by
  generalize hn : data.rootDistance G root cluster = n
  induction n using Nat.strong_induction_on generalizing cluster with
  | h n ih =>
      have hsameSelection :=
        data.selectedByRoot_sameComponent_selection Lambda G root cluster
          hselected
      have hlower : data.rootDistance G root cluster ≤
          data.rootDistance (data.selection Lambda G) root cluster :=
        data.rootDistance_anti_of_subset
          (data.selection_subset Lambda G) root cluster hsameSelection
      by_cases hroot : cluster = data.rootCluster root
      · subst cluster
        simpa [rootDistance] using hn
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
        have hparentEq :
            data.rootDistance (data.selection Lambda G) root parent =
              data.rootDistance G root parent :=
          ih (data.rootDistance G root parent) hparentDistance parent
            hparentSelected rfl
        have hedgeSelection : edge ∈ data.selection Lambda G :=
          (data.mem_selection_iff Lambda G edge).mpr
            ⟨hchosen.1.1, root, cluster, hroot, hselected, hchosen⟩
        have hparentNe : parent ≠ cluster := by
          intro heq
          subst parent
          omega
        have hadjacent :
            (data.graphAt (data.selection Lambda G)).simpleGraph.Adj
              parent cluster :=
          ((data.graphAt (data.selection Lambda G)).simpleGraph_adj
            parent cluster).mpr
              ⟨hparentNe, ⟨⟨edge, hedgeSelection⟩, hconnects⟩⟩
        have htriangle := hadjacent.reachable.dist_triangle_right
          (data.rootCluster root)
        have hedgeDistance :
            (data.graphAt (data.selection Lambda G)).simpleGraph.dist
              parent cluster = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr hadjacent
        have hupper :
            data.rootDistance (data.selection Lambda G) root cluster ≤
              data.rootDistance G root cluster := by
          change
            (data.graphAt (data.selection Lambda G)).simpleGraph.dist
                (data.rootCluster root) cluster ≤
              (data.graphAt G).simpleGraph.dist
                (data.rootCluster root) cluster
          change
            (data.graphAt (data.selection Lambda G)).simpleGraph.dist
                (data.rootCluster root) cluster ≤
              (data.graphAt (data.selection Lambda G)).simpleGraph.dist
                  (data.rootCluster root) parent +
                (data.graphAt (data.selection Lambda G)).simpleGraph.dist
                  parent cluster at htriangle
          rw [hedgeDistance] at htriangle
          change
            data.rootDistance (data.selection Lambda G) root cluster ≤
              data.rootDistance (data.selection Lambda G) root parent + 1
              at htriangle
          rw [hparentEq, hdistance] at htriangle
          exact htriangle
        rw [← hn]
        exact Nat.le_antisymm hupper hlower

end

end RootedTruncatedPenroseData

end Boltzmann.Combinatorics
