module

public import Boltzmann.Combinatorics.RootedTruncatedPenrose
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# Literal ordered-carrier renaming for rooted Penrose data

Locked source: COMPLETE Definition 5.7 / Proposition 5.10, printed pages
41--47, especially the graph `Cl_G`, its actual root-component vertex sets,
and the two fixed orders in proof part 4 on page 46.

The source and target below are independently supplied rooted multigraph
data. The only primitive transport data are a vertex equivalence, ordered
edge and root equivalences, and the endpoint and root-owner commuting
squares. No algorithm, selected-set, discovery, capacity, or allowed-set
transport conclusion is assumed. Root ownership may be noninjective.

For every literal finite edge set, we construct an isomorphism between the
existing source graphAt and the existing target graphAt of the mapped set.
Loops and parallel edge identities are retained. Connectivity and the
literal rooted vertex fiber are transported by the SAME vertex map; equal
component cardinalities are derived from an explicit fiber equivalence.

This is only the early generic renaming spine. It does not prove distance,
parent-choice, selection, forbidden/AL-prime, or physical multiplier/operator
naturality, and it does not define a physical algorithm by pullback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics

universe uCluster uEdge uRoot vCluster vEdge vRoot

namespace RootedTruncatedPenroseData

/-- Carrier-exact ordered renaming, with only primitive graph and root
compatibility fields. The two rooted data values already exist separately. -/
structure CarrierIso
    {Cluster : Type uCluster} {Edge : Type uEdge} {Root : Type uRoot}
    {Cluster' : Type vCluster} {Edge' : Type vEdge} {Root' : Type vRoot}
    [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [Fintype Cluster'] [Fintype Edge'] [Fintype Root']
    [LinearOrder Edge] [LinearOrder Root]
    [LinearOrder Edge'] [LinearOrder Root']
    (source : RootedTruncatedPenroseData Cluster Edge Root)
    (target : RootedTruncatedPenroseData Cluster' Edge' Root') where
  vertexEquiv : Cluster ≃ Cluster'
  edgeOrderIso : Edge ≃o Edge'
  rootOrderIso : Root ≃o Root'
  endpoints_map : ∀ edge,
    target.clusterGraph.endpoints (edgeOrderIso edge) =
      Sym2.map vertexEquiv (source.clusterGraph.endpoints edge)
  rootCluster_map : ∀ root,
    target.rootCluster (rootOrderIso root) = vertexEquiv (source.rootCluster root)

namespace CarrierIso

variable {Cluster : Type uCluster} {Edge : Type uEdge} {Root : Type uRoot}
    {Cluster' : Type vCluster} {Edge' : Type vEdge} {Root' : Type vRoot}
    [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [Fintype Cluster'] [Fintype Edge'] [Fintype Root']
    [LinearOrder Edge] [LinearOrder Root]
    [LinearOrder Edge'] [LinearOrder Root']
    {source : RootedTruncatedPenroseData Cluster Edge Root}
    {target : RootedTruncatedPenroseData Cluster' Edge' Root'}

noncomputable section

/-- Forgetting the two orders gives the actual static multigraph
isomorphism, with no changes to either endpoint map. -/
def clusterGraphIso (iso : CarrierIso source target) :
    FiniteUndirectedMultigraphIso source.clusterGraph target.clusterGraph where
  vertexEquiv := iso.vertexEquiv
  edgeEquiv := iso.edgeOrderIso.toEquiv
  endpoints_map := iso.endpoints_map

/-- Rename a finite set of literal edge identities using the supplied
edge order isomorphism. This is not the output of a selection algorithm. -/
def mapEdges (iso : CarrierIso source target) (G : Finset Edge) : Finset Edge' :=
  G.map iso.edgeOrderIso.toEquiv.toEmbedding

/-- Mapped-set membership is exact at every original edge identity. -/
@[simp]
theorem mem_mapEdges_iff (iso : CarrierIso source target)
    (G : Finset Edge) (edge : Edge) :
    iso.edgeOrderIso edge ∈ iso.mapEdges G ↔ edge ∈ G := by
  exact Finset.mem_map' iso.edgeOrderIso.toEquiv.toEmbedding

/-- Decoder form of mapped-set membership for an arbitrary target edge. -/
@[simp]
theorem mem_mapEdges_iff_source (iso : CarrierIso source target)
    (G : Finset Edge) (edge : Edge') :
    edge ∈ iso.mapEdges G ↔ iso.edgeOrderIso.symm edge ∈ G := by
  exact Finset.mem_map_equiv

/-- The actual edge fiber over a finite set is renamed bijectively. -/
def edgeSetEquiv (iso : CarrierIso source target) (G : Finset Edge) :
    {edge : Edge // edge ∈ G} ≃
      {edge : Edge' // edge ∈ iso.mapEdges G} :=
  iso.edgeOrderIso.toEquiv.subtypeEquiv fun edge =>
    (iso.mem_mapEdges_iff G edge).symm

/-- The finite-fiber equivalence uses the literal supplied edge map. -/
@[simp]
theorem edgeSetEquiv_val (iso : CarrierIso source target) (G : Finset Edge)
    (edge : {edge : Edge // edge ∈ G}) :
    (iso.edgeSetEquiv G edge).1 = iso.edgeOrderIso edge.1 := rfl

/-- The existing graphAt constructions are isomorphic after mapping the
chosen finite edge set. Parallel identities and loops are not collapsed. -/
def graphAtIso (iso : CarrierIso source target) (G : Finset Edge) :
    FiniteUndirectedMultigraphIso (source.graphAt G)
      (target.graphAt (iso.mapEdges G)) where
  vertexEquiv := iso.vertexEquiv
  edgeEquiv := iso.edgeSetEquiv G
  endpoints_map := by
    intro edge
    exact iso.endpoints_map edge.1

/-- Connectivity in the actual finite-edge graph is preserved and
reflected, rather than supplied as a premise. -/
theorem sameComponentAt_iff (iso : CarrierIso source target)
    (G : Finset Edge) (first second : Cluster) :
    target.SameComponentAt (iso.mapEdges G)
        (iso.vertexEquiv first) (iso.vertexEquiv second) ↔
      source.SameComponentAt G first second :=
  (iso.graphAtIso G).sameComponent_iff first second

/-- Decoder form of connectivity transport for arbitrary target vertices. -/
theorem sameComponentAt_iff_source (iso : CarrierIso source target)
    (G : Finset Edge) (first second : Cluster') :
    target.SameComponentAt (iso.mapEdges G) first second ↔
      source.SameComponentAt G
        (iso.vertexEquiv.symm first) (iso.vertexEquiv.symm second) := by
  simpa only [Equiv.apply_symm_apply] using
    iso.sameComponentAt_iff G
      (iso.vertexEquiv.symm first) (iso.vertexEquiv.symm second)

/-- The exact rooted component-membership predicate commutes with the
given root and vertex maps, even when distinct roots share one cluster. -/
theorem mem_rootComponentVertices_iff (iso : CarrierIso source target)
    (G : Finset Edge) (root : Root) (vertex : Cluster) :
    iso.vertexEquiv vertex ∈
        target.rootComponentVertices (iso.mapEdges G) (iso.rootOrderIso root) ↔
      vertex ∈ source.rootComponentVertices G root := by
  rw [target.mem_rootComponentVertices_iff,
    source.mem_rootComponentVertices_iff, iso.rootCluster_map]
  exact iso.sameComponentAt_iff G (source.rootCluster root) vertex

/-- A literal vertex-fiber equivalence, not only an equality of component
cardinalities. The vertex map is precisely the primitive vertex equivalence. -/
def rootComponentVertexEquiv (iso : CarrierIso source target)
    (G : Finset Edge) (root : Root) :
    {vertex : Cluster // vertex ∈ source.rootComponentVertices G root} ≃
      {vertex : Cluster' // vertex ∈
        target.rootComponentVertices (iso.mapEdges G) (iso.rootOrderIso root)} :=
  iso.vertexEquiv.subtypeEquiv fun vertex =>
    (iso.mem_rootComponentVertices_iff G root vertex).symm

/-- The rooted-fiber equivalence preserves the actual vertex identity map. -/
@[simp]
theorem rootComponentVertexEquiv_val (iso : CarrierIso source target)
    (G : Finset Edge) (root : Root)
    (vertex : {vertex : Cluster // vertex ∈ source.rootComponentVertices G root}) :
    (iso.rootComponentVertexEquiv G root vertex).1 = iso.vertexEquiv vertex.1 := rfl

/-- The whole target root component is exactly the mapped original vertex
finset, with neither a range-defined substitute nor a coverage premise. -/
theorem rootComponentVertices_eq_map (iso : CarrierIso source target)
    (G : Finset Edge) (root : Root) :
    target.rootComponentVertices (iso.mapEdges G) (iso.rootOrderIso root) =
      (source.rootComponentVertices G root).map iso.vertexEquiv.toEmbedding := by
  classical
  ext vertex
  rw [Finset.mem_map_equiv]
  simpa only [Equiv.apply_symm_apply] using
    iso.mem_rootComponentVertices_iff G root (iso.vertexEquiv.symm vertex)

/-- Root-component sizes agree because their exact vertex fibers are
equivalent. No capacity or algorithm condition is needed. -/
theorem rootComponentVertices_card_eq (iso : CarrierIso source target)
    (G : Finset Edge) (root : Root) :
    (target.rootComponentVertices (iso.mapEdges G) (iso.rootOrderIso root)).card =
      (source.rootComponentVertices G root).card := by
  classical
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (iso.rootComponentVertexEquiv G root)).symm

end

end CarrierIso

end RootedTruncatedPenroseData

end Boltzmann.Combinatorics
