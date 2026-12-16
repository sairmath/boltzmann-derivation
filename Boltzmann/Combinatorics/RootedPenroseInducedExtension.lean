module

public import Boltzmann.Combinatorics.RootedPenroseInducedSelection

/-!
# Extend a regular selected forest by isolated rootless clusters

For the complement sum in (5.30), adding a C-molecule adds clusters but
no selected O-edges or roots. The existing restriction theorem can be
reversed: a regular local selection fixed point is a global fixed point.
This uses the original selection algorithm and its literal edge identities.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.RootedTruncatedPenroseData

universe u v w
variable {Cluster : Type u} {Edge : Type v} {Root : Type w}
  [Fintype Cluster] [Fintype Edge] [Fintype Root]
  [DecidableEq Cluster] [DecidableEq Edge]
noncomputable section

omit [DecidableEq Cluster] [DecidableEq Edge] in
/-- If every selected edge is internal, connectivity cannot leave the region. -/
theorem closed_of_edges_internal
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (F : Finset Edge)
    (internal : ∀ edge ∈ F, ∀ cluster ∈ data.clusterGraph.endpoints edge, cluster ∈ kept)
    {first second : Cluster} (member : first ∈ kept)
    (same : data.SameComponentAt F first second) : second ∈ kept := by
  have invariant : first ∈ kept ↔ second ∈ kept := by
    clear member
    induction same with
    | rel first second adjacent =>
        obtain ⟨edge, connects⟩ := adjacent
        change data.clusterGraph.endpoints edge.1 = Sym2.mk first second at connects
        exact iff_of_true
          (internal edge.1 edge.2 first (connects ▸ Sym2.mem_mk_left first second))
          (internal edge.1 edge.2 second (connects ▸ Sym2.mem_mk_right first second))
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ihFirst ihSecond => exact ihFirst.trans ihSecond
  exact invariant.mp member

/-- When all roots are retained, the local and global regularity tests agree. -/
theorem allRootComponentsSmall_inducedOn_iff_of_allRoots
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (F : Finset Edge)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F first second → second ∈ kept)
    (roots : ∀ root : Root, data.rootCluster root ∈ kept) {Lambda : ℕ} :
    (data.inducedOn kept).AllRootComponentsSmall Lambda (data.inducedEdges kept F) ↔
      data.AllRootComponentsSmall Lambda F := by
  constructor
  · intro small root
    have bound := small ⟨root, roots root⟩
    rwa [data.card_rootComponentVertices_inducedOn kept F closed] at bound
  · exact data.allRootComponentsSmall_inducedOn kept F closed

variable [LinearOrder Edge] [LinearOrder Root]

/-- A regular fixed point extends across isolated rootless clusters.
No global range witness is assumed. -/
theorem selection_eq_of_induced_fixed
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (F : Finset Edge) {Lambda : ℕ}
    (internal : ∀ edge ∈ F, ∀ cluster ∈ data.clusterGraph.endpoints edge, cluster ∈ kept)
    (roots : ∀ root : Root, data.rootCluster root ∈ kept)
    (small : (data.inducedOn kept).AllRootComponentsSmall Lambda (data.inducedEdges kept F))
    (fixed : (data.inducedOn kept).selection Lambda (data.inducedEdges kept F) =
      data.inducedEdges kept F) :
    data.selection Lambda F = F := by
  have closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F first second → second ∈ kept :=
    fun member same => data.closed_of_edges_internal kept F internal member same
  have globalSmall := (data.allRootComponentsSmall_inducedOn_iff_of_allRoots
    kept F closed roots).mp small
  have restriction := data.selection_inducedOn_eq_of_allRootComponentsSmall kept F closed globalSmall
  rw [fixed] at restriction
  apply Finset.Subset.antisymm (data.selection_subset Lambda F)
  intro edge member
  let localEdge : {edge : Edge // ∀ cluster ∈ data.clusterGraph.endpoints edge, cluster ∈ kept} :=
    ⟨edge, internal edge member⟩
  have localMember : localEdge ∈ data.inducedEdges kept F :=
    (data.mem_inducedEdges_iff kept F localEdge).mpr member
  rw [restriction] at localMember
  exact (data.mem_inducedEdges_iff kept (data.selection Lambda F) localEdge).mp localMember

/-- Construct the actual global selection-range inhabitant from its local
range certificate; the input witness is the very same extended forest. -/
def extendInducedSelectionForest
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (Lambda : ℕ) (E F : Finset Edge)
    (two : 2 ≤ Lambda) (subset : F ⊆ E)
    (internal : ∀ edge ∈ F, ∀ cluster ∈ data.clusterGraph.endpoints edge, cluster ∈ kept)
    (roots : ∀ root : Root, data.rootCluster root ∈ kept)
    (small : (data.inducedOn kept).AllRootComponentsSmall Lambda (data.inducedEdges kept F))
    (selected : data.inducedEdges kept F ∈
      (data.inducedOn kept).selectionRange Lambda (data.inducedEdges kept E)) :
    data.SelectionForest Lambda E := by
  let localForest : (data.inducedOn kept).SelectionForest Lambda (data.inducedEdges kept E) :=
    ⟨data.inducedEdges kept F, selected⟩
  refine ⟨F, Finset.mem_image.mpr ⟨F, Finset.mem_powerset.mpr subset, ?_⟩⟩
  exact data.selection_eq_of_induced_fixed kept F internal roots small
    ((data.inducedOn kept).selection_selectionForest_eq Lambda (data.inducedEdges kept E) two localForest)

end
end Boltzmann.Combinatorics.RootedTruncatedPenroseData
