module

public import Boltzmann.Combinatorics.RootedPenroseCarrierIso

/-!
# Actual graph distances under ordered rooted-carrier renaming

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially the graph distance used in proof part 4 on page 46.
The multigraph retains literal parallel edge identities. Its auxiliary
simple graph is used only for the already defined distance. Exact equality
of walk-length ranges proves distance transport, including disconnected
vertices under the existing natural-distance convention.

The root-distance consumer compares the existing independently defined
rooted data and graphAt constructions through the same primitive CarrierIso.
No distance, reachability, parent-choice or algorithm conclusion is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics

universe u v u' v'

namespace FiniteUndirectedMultigraphIso

variable {Vertex : Type u} {Edge : Type v}
    {Vertex' : Type u'} {Edge' : Type v'}
    [Fintype Vertex] [Fintype Edge] [Fintype Vertex'] [Fintype Edge']
    {source : FiniteUndirectedMultigraph Vertex Edge}
    {target : FiniteUndirectedMultigraph Vertex' Edge'}

/-- Only the auxiliary simple graph forgets parallel identities; the map
is induced by the actual multigraph vertex and edge equivalences. -/
def simpleGraphIso (iso : FiniteUndirectedMultigraphIso source target) :
    source.simpleGraph ≃g target.simpleGraph where
  toEquiv := iso.vertexEquiv
  map_rel_iff' := by
    intro first second
    rw [target.simpleGraph_adj, source.simpleGraph_adj]
    constructor
    · rintro ⟨hne, hadj⟩
      exact ⟨fun heq => hne (congrArg iso.vertexEquiv heq),
        (iso.adjacent_iff first second).mp hadj⟩
    · rintro ⟨hne, hadj⟩
      exact ⟨fun heq => hne (iso.vertexEquiv.injective heq),
        (iso.adjacent_iff first second).mpr hadj⟩

/-- Mapping and inversely mapping actual walks preserves their lengths,
so the existing natural distance agrees even for disconnected vertices. -/
theorem simpleGraph_dist_eq (iso : FiniteUndirectedMultigraphIso source target)
    (first second : Vertex) :
    target.simpleGraph.dist (iso.vertexEquiv first) (iso.vertexEquiv second) =
      source.simpleGraph.dist first second := by
  let graphIso := iso.simpleGraphIso
  have ranges :
      Set.range (SimpleGraph.Walk.length : source.simpleGraph.Walk first second → ℕ) =
        Set.range (SimpleGraph.Walk.length :
          target.simpleGraph.Walk (iso.vertexEquiv first) (iso.vertexEquiv second) → ℕ) := by
    ext length
    constructor
    · rintro ⟨walk, rfl⟩
      exact ⟨walk.map graphIso.toHom, SimpleGraph.Walk.length_map _ _⟩
    · rintro ⟨walk, rfl⟩
      let back := (walk.map graphIso.symm.toHom).copy
        (iso.vertexEquiv.symm_apply_apply first) (iso.vertexEquiv.symm_apply_apply second)
      refine ⟨back, ?_⟩
      exact (SimpleGraph.Walk.length_copy _ _ _).trans (SimpleGraph.Walk.length_map _ _)
  rw [SimpleGraph.dist_eq_sInf, SimpleGraph.dist_eq_sInf]
  exact congrArg sInf ranges.symm

end FiniteUndirectedMultigraphIso

namespace RootedTruncatedPenroseData.CarrierIso

universe uRoot vRoot

variable {Cluster : Type u} {Edge : Type v} {Root : Type uRoot}
    {Cluster' : Type u'} {Edge' : Type v'} {Root' : Type vRoot}
    [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [Fintype Cluster'] [Fintype Edge'] [Fintype Root']
    [LinearOrder Edge] [LinearOrder Root]
    [LinearOrder Edge'] [LinearOrder Root']
    {source : RootedTruncatedPenroseData Cluster Edge Root}
    {target : RootedTruncatedPenroseData Cluster' Edge' Root'}

/-- The actual rooted graph distance commutes with the primitive maps and
the literal image of the finite edge set, with no connectivity premise. -/
theorem rootDistance_eq (iso : CarrierIso source target)
    (G : Finset Edge) (root : Root) (cluster : Cluster) :
    target.rootDistance (iso.mapEdges G) (iso.rootOrderIso root)
        (iso.vertexEquiv cluster) =
      source.rootDistance G root cluster := by
  unfold RootedTruncatedPenroseData.rootDistance
  rw [iso.rootCluster_map]
  exact (iso.graphAtIso G).simpleGraph_dist_eq (source.rootCluster root) cluster

end RootedTruncatedPenroseData.CarrierIso

end Boltzmann.Combinatorics
