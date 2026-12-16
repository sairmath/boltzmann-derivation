module

public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Exact distances in an adjacency-closed induced graph

Locked source: arXiv:2408.07818v3, Definition 5.7(2b) and the proof of
Proposition 5.10, printed pages 45--47. Restricting rooted Penrose data to
complete components must preserve the actual selected-graph distances,
not merely connectedness or component cardinalities. This generic lemma
provides that prerequisite; it does not identify local AL-prime carriers
or prove a Penrose operator factorization.

An adjacency-closed vertex set contains every vertex of a walk starting
in it. Mapping and inducing actual walks therefore preserves the entire
set of possible lengths between the same two vertices. Equality of its
infima gives the existing natural-valued graph distance, including its
zero value for disconnected vertices. No finiteness, connectedness,
forest, nonempty-set, root, or capacity hypothesis is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics

universe u

private theorem walk_support_mem_of_adj_closed
    {Vertex : Type u} (G : SimpleGraph Vertex) (S : Set Vertex)
    (closed : ∀ ⦃first second : Vertex⦄,
      first ∈ S → G.Adj first second → second ∈ S)
    {first last : Vertex} (walk : G.Walk first last) :
    first ∈ S → ∀ vertex ∈ walk.support, vertex ∈ S := by
  induction walk with
  | nil =>
      intro firstIn vertex vertexIn
      cases List.mem_singleton.mp vertexIn
      exact firstIn
  | cons adjacent tail ih =>
      intro firstIn vertex vertexIn
      rcases List.mem_cons.mp vertexIn with same | inTail
      · cases same
        exact firstIn
      · exact ih (closed firstIn adjacent) vertex inTail

/-- The induced graph has exactly the same actual walk lengths between
its displayed vertices as the original graph. In particular, an empty
walk carrier on either side is not replaced by a chosen path. -/
theorem walkLength_range_induce_eq_of_closed
    {Vertex : Type u} (G : SimpleGraph Vertex) (S : Set Vertex)
    (closed : ∀ ⦃first second : Vertex⦄,
      first ∈ S → G.Adj first second → second ∈ S)
    (first last : S) :
    Set.range (fun walk : (G.induce S).Walk first last => walk.length) =
      Set.range (fun walk : G.Walk first.1 last.1 => walk.length) := by
  ext length
  constructor
  · rintro ⟨walk, rfl⟩
    exact ⟨walk.map (SimpleGraph.Embedding.induce S).toHom,
      SimpleGraph.Walk.length_map _ _⟩
  · rintro ⟨walk, rfl⟩
    have supportIn := walk_support_mem_of_adj_closed G S closed walk first.2
    refine ⟨walk.induce S supportIn, ?_⟩
    have mapped := congrArg SimpleGraph.Walk.length
      (SimpleGraph.Walk.map_induce walk supportIn)
    rw [SimpleGraph.Walk.length_map] at mapped
    exact mapped

/-- Reachability is preserved and reflected on an adjacency-closed
induced carrier, with the original endpoints retained by subtype value. -/
theorem reachable_induce_iff_of_closed
    {Vertex : Type u} (G : SimpleGraph Vertex) (S : Set Vertex)
    (closed : ∀ ⦃first second : Vertex⦄,
      first ∈ S → G.Adj first second → second ∈ S)
    (first last : S) :
    (G.induce S).Reachable first last ↔ G.Reachable first.1 last.1 := by
  constructor
  · rintro ⟨walk⟩
    exact ⟨walk.map (SimpleGraph.Embedding.induce S).toHom⟩
  · rintro ⟨walk⟩
    exact ⟨walk.induce S
      (walk_support_mem_of_adj_closed G S closed walk first.2)⟩

/-- Equality of the literal walk-length ranges preserves the existing
natural-valued distance, including its disconnected-pair value zero. -/
theorem dist_induce_eq_of_closed
    {Vertex : Type u} (G : SimpleGraph Vertex) (S : Set Vertex)
    (closed : ∀ ⦃first second : Vertex⦄,
      first ∈ S → G.Adj first second → second ∈ S)
    (first last : S) :
    (G.induce S).dist first last = G.dist first.1 last.1 := by
  rw [SimpleGraph.dist_eq_sInf, SimpleGraph.dist_eq_sInf,
    walkLength_range_induce_eq_of_closed G S closed first last]

end Boltzmann.Combinatorics
