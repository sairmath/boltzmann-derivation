module

public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding

/-!
# Forest reflection under a complete embedded graph correspondence

The literal finite multigraph forest predicate is invariant under an
injective vertex map and a complete edge equivalence whose unordered
endpoint pairs commute. Extra target vertices are retained as isolated
vertices. Reflection recovers actual source endpoint witnesses from the
target ranked certificate; no source forest or certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

noncomputable section

variable {Vertex Edge TargetVertex TargetEdge : Type*}
variable [Fintype Vertex] [Fintype Edge] [Fintype TargetVertex] [Fintype TargetEdge]

/-- Reflect the literal forest predicate through an injective vertex map
and a complete edge equivalence.  Target ranked endpoints have actual
source preimages because the complete unordered endpoint pairs commute. -/
theorem isForest_of_vertexEmbedding_edgeEquiv_reverse
    (source : FiniteUndirectedMultigraph Vertex Edge)
    (target : FiniteUndirectedMultigraph TargetVertex TargetEdge)
    (vertexEmbedding : Vertex ↪ TargetVertex)
    (edgeEquiv : Edge ≃ TargetEdge)
    (endpoints_map : ∀ edge : Edge,
      target.endpoints (edgeEquiv edge) =
        Sym2.map vertexEmbedding (source.endpoints edge))
    (hforest : target.IsForest) : source.IsForest := by
  classical
  let targetCertificate := rankedForestCertificateOfForest target hforest
  have parentExists (edge : Edge) : ∃ vertex : Vertex,
      vertexEmbedding vertex = targetCertificate.edgeParent (edgeEquiv edge) := by
    have parentMember : targetCertificate.edgeParent (edgeEquiv edge) ∈
        Sym2.map vertexEmbedding (source.endpoints edge) := by
      rw [← endpoints_map edge, targetCertificate.connects (edgeEquiv edge)]
      exact Sym2.mem_mk_left _ _
    obtain ⟨vertex, _member, naming⟩ := Sym2.mem_map.mp parentMember
    exact ⟨vertex, naming⟩
  have childExists (edge : Edge) : ∃ vertex : Vertex,
      vertexEmbedding vertex = targetCertificate.edgeChild (edgeEquiv edge) := by
    have childMember : targetCertificate.edgeChild (edgeEquiv edge) ∈
        Sym2.map vertexEmbedding (source.endpoints edge) := by
      rw [← endpoints_map edge, targetCertificate.connects (edgeEquiv edge)]
      exact Sym2.mem_mk_right _ _
    obtain ⟨vertex, _member, naming⟩ := Sym2.mem_map.mp childMember
    exact ⟨vertex, naming⟩
  let parent : Edge → Vertex := fun edge => Classical.choose (parentExists edge)
  let child : Edge → Vertex := fun edge => Classical.choose (childExists edge)
  have parentName (edge : Edge) :
      vertexEmbedding (parent edge) = targetCertificate.edgeParent (edgeEquiv edge) :=
    Classical.choose_spec (parentExists edge)
  have childName (edge : Edge) :
      vertexEmbedding (child edge) = targetCertificate.edgeChild (edgeEquiv edge) :=
    Classical.choose_spec (childExists edge)
  apply source.isForest_of_rankedCertificate
  exact {
    rank := fun vertex => targetCertificate.rank (vertexEmbedding vertex)
    edgeParent := parent
    edgeChild := child
    connects := by
      intro edge
      apply Sym2.map.injective vertexEmbedding.injective
      change Sym2.map vertexEmbedding (source.endpoints edge) =
        Sym2.map vertexEmbedding (Sym2.mk (parent edge) (child edge))
      rw [← endpoints_map edge, Sym2.map_mk, parentName, childName]
      exact targetCertificate.connects (edgeEquiv edge)
    rank_decreases := by
      intro edge
      rw [parentName, childName]
      exact targetCertificate.rank_decreases (edgeEquiv edge)
    edgeChild_injective := by
      intro first second equal
      have targetChildEqual := congrArg vertexEmbedding equal
      rw [childName, childName] at targetChildEqual
      exact edgeEquiv.injective
        (targetCertificate.edgeChild_injective targetChildEqual) }

/-- Exact forest equivalence when all edge identities and endpoint pairs
are transported, allowing extra isolated vertices in the target. -/
theorem isForest_iff_of_vertexEmbedding_edgeEquiv
    (source : FiniteUndirectedMultigraph Vertex Edge)
    (target : FiniteUndirectedMultigraph TargetVertex TargetEdge)
    (vertexEmbedding : Vertex ↪ TargetVertex)
    (edgeEquiv : Edge ≃ TargetEdge)
    (endpoints_map : ∀ edge : Edge,
      target.endpoints (edgeEquiv edge) =
        Sym2.map vertexEmbedding (source.endpoints edge)) :
    source.IsForest ↔ target.IsForest :=
  ⟨isForest_of_vertexEmbedding_edgeEquiv
      source target vertexEmbedding edgeEquiv endpoints_map,
    isForest_of_vertexEmbedding_edgeEquiv_reverse
      source target vertexEmbedding edgeEquiv endpoints_map⟩

end

end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
