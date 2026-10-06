module

public import Boltzmann.Combinatorics.RootedPenroseInducedCarrier
public import Boltzmann.Combinatorics.ClosedInducedDistance

/-!
# Exact component metrics and roots under literal Penrose restriction

Locked source: COMPLETE Definition 5.7 and Proposition 5.10, printed
pages 41--47, especially the component decomposition (5.14), (5.22)
and the distance, leader and parent choices on pages 46--47.

The retained region is closed for the graph of the ORIGINAL edge set F,
not for the ambient possible-edge graph. Such regions are constructed
from arbitrary unions of complete Cl_F components, including the empty
union. Genuine induced carriers retain every internal possible edge and
every original root. Connectivity, complete walk distances, root-component
sizes and the original least root are derived unchanged. No component is
assumed connected when the chosen region is a disconnected union.

No local selection-range witness, forbidden-set identity, physical
root relabeling or complete Penrose operator factorization is claimed.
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

/-- The literal vertex region of a chosen union of complete Cl_F components. -/
def componentRegion (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (components : Finset (data.graphAt F).Component) : Finset Cluster := by
  classical
  exact Finset.univ.filter fun cluster => (data.graphAt F).componentOf cluster ∈ components

omit [DecidableEq Cluster] [DecidableEq Edge] in
@[simp] theorem mem_componentRegion_iff
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (components : Finset (data.graphAt F).Component) (cluster : Cluster) :
    cluster ∈ data.componentRegion F components ↔
      (data.graphAt F).componentOf cluster ∈ components := by
  classical
  simp only [componentRegion, Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq Cluster] [DecidableEq Edge] in
/-- Complete component unions are closed under the actual F-connectivity. -/
theorem componentRegion_closed
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (F : Finset Edge) (components : Finset (data.graphAt F).Component)
    {first second : Cluster} (member : first ∈ data.componentRegion F components)
    (connected : data.SameComponentAt F first second) :
    second ∈ data.componentRegion F components := by
  rw [data.mem_componentRegion_iff] at member ⊢
  have equal := ((data.graphAt F).componentOf_eq_iff first second).mpr connected
  rwa [← equal]

variable (data : RootedTruncatedPenroseData Cluster Edge Root)
    (kept : Finset Cluster) (F : Finset Edge)
    (closed : ∀ {first second : Cluster}, first ∈ kept →
      data.SameComponentAt F first second → second ∈ kept)

include closed

/-- The actual local and original connectivity predicates coincide. -/
theorem sameComponentAt_inducedOn_iff
    (first second : {cluster : Cluster // cluster ∈ kept}) :
    (data.inducedOn kept).SameComponentAt (data.inducedEdges kept F) first second ↔
      data.SameComponentAt F first.1 second.1 := by
  rw [SameComponentAt, SameComponentAt,
    ← FiniteUndirectedMultigraph.simpleGraph_reachable_iff,
    ← FiniteUndirectedMultigraph.simpleGraph_reachable_iff,
    data.inducedOn_graphAt_simpleGraph]
  exact reachable_induce_iff_of_closed (data.graphAt F).simpleGraph
    (kept : Set Cluster)
    (fun _ _ member adjacent => closed member
      ((data.graphAt F).simpleGraph_reachable_iff _ _ |>.mp adjacent.reachable)) first second

/-- The root distance is exactly preserved, including unreachable pairs. -/
theorem rootDistance_inducedOn_eq
    (root : {root : Root // data.rootCluster root ∈ kept})
    (cluster : {cluster : Cluster // cluster ∈ kept}) :
    (data.inducedOn kept).rootDistance (data.inducedEdges kept F) root cluster =
      data.rootDistance F root.1 cluster.1 := by
  unfold rootDistance
  rw [data.inducedOn_graphAt_simpleGraph]
  exact dist_induce_eq_of_closed (data.graphAt F).simpleGraph (kept : Set Cluster)
    (fun _ _ member adjacent => closed member
      ((data.graphAt F).simpleGraph_reachable_iff _ _ |>.mp adjacent.reachable)) _ _

/-- Exact root-component carrier recovery under the original vertex inclusion. -/
theorem rootComponentVertices_inducedOn_map
    (root : {root : Root // data.rootCluster root ∈ kept}) :
    ((data.inducedOn kept).rootComponentVertices (data.inducedEdges kept F) root).map
        (Function.Embedding.subtype fun cluster => cluster ∈ kept) =
      data.rootComponentVertices F root.1 := by
  ext cluster
  constructor
  · intro member
    obtain ⟨localCluster, localMember, rfl⟩ := Finset.mem_map.mp member
    exact (data.mem_rootComponentVertices_iff F root.1 localCluster.1).mpr
      ((data.sameComponentAt_inducedOn_iff kept F closed _ _).mp
        (((data.inducedOn kept).mem_rootComponentVertices_iff _ root localCluster).mp localMember))
  · intro member
    have connected := (data.mem_rootComponentVertices_iff F root.1 cluster).mp member
    have clusterKept := closed root.2 connected
    refine Finset.mem_map.mpr ⟨⟨cluster, clusterKept⟩, ?_, rfl⟩
    exact ((data.inducedOn kept).mem_rootComponentVertices_iff _ root _).mpr
      ((data.sameComponentAt_inducedOn_iff kept F closed _ _).mpr connected)

/-- Restriction preserves the number of CLUSTERS in every retained rooted component. -/
theorem card_rootComponentVertices_inducedOn
    (root : {root : Root // data.rootCluster root ∈ kept}) :
    ((data.inducedOn kept).rootComponentVertices (data.inducedEdges kept F) root).card =
      (data.rootComponentVertices F root.1).card := by
  simpa only [Finset.card_map] using
    congrArg Finset.card (data.rootComponentVertices_inducedOn_map kept F closed root)

/-- The SAME regular capacity remains valid, without replacing cluster counts by roots. -/
theorem allRootComponentsSmall_inducedOn {Lambda : ℕ}
    (small : data.AllRootComponentsSmall Lambda F) :
    (data.inducedOn kept).AllRootComponentsSmall Lambda (data.inducedEdges kept F) := by
  intro root
  rw [data.card_rootComponentVertices_inducedOn kept F closed root]
  exact small root.1

variable [LinearOrder Root]

/-- The original least root of each retained component remains its leader.
Deleted earlier roots cannot belong to a retained component. -/
theorem isComponentLeader_inducedOn_iff
    (root : {root : Root // data.rootCluster root ∈ kept}) :
    (data.inducedOn kept).IsComponentLeader (data.inducedEdges kept F) root ↔
      data.IsComponentLeader F root.1 := by
  constructor
  · intro leader earlier earlierLt connected
    have earlierKept := closed root.2 connected.symm
    exact leader ⟨earlier, earlierKept⟩ earlierLt
      ((data.sameComponentAt_inducedOn_iff kept F closed _ _).mpr connected)
  · intro leader earlier earlierLt connected
    exact leader earlier.1 earlierLt
      ((data.sameComponentAt_inducedOn_iff kept F closed _ _).mp connected)

end

end Boltzmann.Combinatorics.RootedTruncatedPenroseData
