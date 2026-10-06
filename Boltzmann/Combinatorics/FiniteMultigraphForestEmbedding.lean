module

public import Boltzmann.Combinatorics.FiniteMultigraph

/-!
# Forest preservation under vertex extension and exact edge transport

A literal finite multigraph forest gives a ranked edge orientation through
the inverse of its canonical rooted-forest bijection. Injecting its vertices
and bijectively transporting all edge identities preserves that certificate
when the unordered endpoint pairs commute. The rank is zero off the image;
those additional vertices have no incident transported edge.

This is the isolated-vertex extension used to compare the forest on H0 in
equation (5.71), printed page 54, with the complete bottom-line graph in the
equation-(5.88) construction, printed pages 57--58, of the locked v3 paper.
Loops, parallel edge identities, and every source edge are retained. No
simplicity or target-forest assumption is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

noncomputable section

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

private def forestEdgeChild
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) (edge : Edge) : Vertex :=
  Classical.choose (hforest.2 (Sum.inl edge))

private theorem rootedForestMap_forestEdgeChild
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) (edge : Edge) :
    graph.rootedForestMap (forestEdgeChild graph hforest edge) =
      Sum.inl edge :=
  Classical.choose_spec (hforest.2 (Sum.inl edge))

private theorem forestEdgeChild_ne_representative
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) (edge : Edge) :
    forestEdgeChild graph hforest edge ≠
      graph.vertexComponentRepresentative
        (forestEdgeChild graph hforest edge) := by
  intro hroot
  have hmap := rootedForestMap_forestEdgeChild graph hforest edge
  rw [graph.rootedForestMap_of_representative _ hroot] at hmap
  cases hmap

private def forestEdgeParent
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) (edge : Edge) : Vertex :=
  (graph.edgeDescent (forestEdgeChild graph hforest edge)
    (forestEdgeChild_ne_representative graph hforest edge)).neighbor

private theorem forestEdgeDescent_edge_eq
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) (edge : Edge) :
    (graph.edgeDescent (forestEdgeChild graph hforest edge)
      (forestEdgeChild_ne_representative graph hforest edge)).edge = edge := by
  have hdescent := graph.rootedForestMap_of_nonrepresentative
    (forestEdgeChild graph hforest edge)
      (forestEdgeChild_ne_representative graph hforest edge)
  have hchosen := rootedForestMap_forestEdgeChild graph hforest edge
  exact Sum.inl.inj (hdescent.symm.trans hchosen)

/-- The actual edge-identity forest predicate yields a ranked orientation
of every edge.  This uses the inverse of its canonical rooted-forest map. -/
def rankedForestCertificateOfForest
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (hforest : graph.IsForest) : graph.RankedForestCertificate where
  rank vertex := graph.simpleGraph.dist vertex
    (graph.vertexComponentRepresentative vertex)
  edgeParent := forestEdgeParent graph hforest
  edgeChild := forestEdgeChild graph hforest
  connects edge := by
    have hconnects := graph.connects_symm
      (graph.edgeDescent (forestEdgeChild graph hforest edge)
        (forestEdgeChild_ne_representative graph hforest edge)).connects
    simpa [forestEdgeParent,
      forestEdgeDescent_edge_eq graph hforest edge] using hconnects
  rank_decreases edge := by
    let child := forestEdgeChild graph hforest edge
    let descent := graph.edgeDescent child
      (forestEdgeChild_ne_representative graph hforest edge)
    have hsame : graph.SameComponent child descent.neighbor :=
      (graph.simpleGraph_reachable_iff child descent.neighbor).mp
        descent.adjacent.reachable
    have hrepresentative :
        graph.vertexComponentRepresentative child =
          graph.vertexComponentRepresentative descent.neighbor :=
      graph.vertexComponentRepresentative_eq_of_same hsame
    simpa [forestEdgeParent, child, descent, hrepresentative] using
      descent.closer
  edgeChild_injective := by
    intro first second heq
    have hmap := congrArg graph.rootedForestMap heq
    rw [rootedForestMap_forestEdgeChild graph hforest first,
      rootedForestMap_forestEdgeChild graph hforest second] at hmap
    exact Sum.inl.inj hmap

private def extendRankAlongEmbedding
    {Source Target : Type*} (embedding : Source ↪ Target)
    (rank : Source → ℕ) (target : Target) : ℕ := by
  classical
  exact if htarget : ∃ source, embedding source = target then
      rank (Classical.choose htarget)
    else 0

private theorem extendRankAlongEmbedding_apply
    {Source Target : Type*} (embedding : Source ↪ Target)
    (rank : Source → ℕ) (source : Source) :
    extendRankAlongEmbedding embedding rank (embedding source) = rank source := by
  let hexists : ∃ source', embedding source' = embedding source :=
    ⟨source, rfl⟩
  rw [extendRankAlongEmbedding, dif_pos hexists]
  apply congrArg rank
  exact embedding.injective (Classical.choose_spec hexists)

/-- Injecting the vertices and bijectively transporting every literal edge
preserves the forest predicate when unordered endpoint pairs commute.
Vertices outside the image are isolated; no simplicity or endpoint
distinctness hypothesis is supplied. -/
theorem isForest_of_vertexEmbedding_edgeEquiv
    {TargetVertex TargetEdge : Type*}
    [Fintype TargetVertex] [Fintype TargetEdge]
    (source : FiniteUndirectedMultigraph Vertex Edge)
    (target : FiniteUndirectedMultigraph TargetVertex TargetEdge)
    (vertexEmbedding : Vertex ↪ TargetVertex)
    (edgeEquiv : Edge ≃ TargetEdge)
    (endpoints_map : ∀ edge : Edge,
      target.endpoints (edgeEquiv edge) =
        Sym2.map vertexEmbedding (source.endpoints edge))
    (hforest : source.IsForest) : target.IsForest := by
  let sourceCertificate := rankedForestCertificateOfForest source hforest
  apply target.isForest_of_rankedCertificate
  exact {
    rank := extendRankAlongEmbedding vertexEmbedding sourceCertificate.rank
    edgeParent := fun edge ↦
      vertexEmbedding (sourceCertificate.edgeParent (edgeEquiv.symm edge))
    edgeChild := fun edge ↦
      vertexEmbedding (sourceCertificate.edgeChild (edgeEquiv.symm edge))
    connects := by
      intro edge
      change target.endpoints edge = _
      rw [← edgeEquiv.apply_symm_apply edge, endpoints_map]
      have hconnects := sourceCertificate.connects (edgeEquiv.symm edge)
      unfold Connects at hconnects
      rw [hconnects]
      simp only [Equiv.symm_apply_apply]
      rfl
    rank_decreases := by
      intro edge
      rw [extendRankAlongEmbedding_apply, extendRankAlongEmbedding_apply]
      exact sourceCertificate.rank_decreases (edgeEquiv.symm edge)
    edgeChild_injective := by
      intro first second heq
      exact edgeEquiv.symm.injective
        (sourceCertificate.edgeChild_injective (vertexEmbedding.injective heq)) }

end

end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
