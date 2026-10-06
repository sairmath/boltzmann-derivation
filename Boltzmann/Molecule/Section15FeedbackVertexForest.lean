module

public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# Section 15: a literal spanning forest and its omitted bonds

Locked source: arXiv:2408.07818v3, Definition 15.9, page 184. This is the
finite multigraph construction underlying the choice of `Y₀`: retain the
descent edge of each non-root vertex, and count the omitted edge identities.
The retained graph is proved to be a forest, and the number of omitted
edges is exactly circuit rank. Parallel bonds and loops are not identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

noncomputable section
attribute [local instance] Classical.propDecidable

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- The actual edge identities selected by the canonical rooted descent. -/
def section15SpanningForestEdges
    (G : FiniteUndirectedMultigraph Vertex Edge) : Finset Edge :=
  Finset.univ.filter (fun e => ∃ v, G.rootedForestMap v = Sum.inl e)

@[simp] theorem mem_section15SpanningForestEdges
    (G : FiniteUndirectedMultigraph Vertex Edge) (e : Edge) :
    e ∈ G.section15SpanningForestEdges ↔
      ∃ v, G.rootedForestMap v = Sum.inl e := by
  simp [section15SpanningForestEdges]

private def section15ForestChild
    (G : FiniteUndirectedMultigraph Vertex Edge)
    (e : ↥G.section15SpanningForestEdges) : Vertex :=
  Classical.choose ((G.mem_section15SpanningForestEdges e).mp e.property)

private theorem section15ForestChild_map
    (G : FiniteUndirectedMultigraph Vertex Edge)
    (e : ↥G.section15SpanningForestEdges) :
    G.rootedForestMap (section15ForestChild G e) = Sum.inl e.val :=
  Classical.choose_spec ((G.mem_section15SpanningForestEdges e).mp e.property)

private theorem section15ForestChild_ne_root
    (G : FiniteUndirectedMultigraph Vertex Edge)
    (e : ↥G.section15SpanningForestEdges) :
    section15ForestChild G e ≠
      G.vertexComponentRepresentative (section15ForestChild G e) := by
  intro root
  have chosen := section15ForestChild_map G e
  rw [G.rootedForestMap_of_representative _ root] at chosen
  cases chosen

private def section15ForestParent
    (G : FiniteUndirectedMultigraph Vertex Edge)
    (e : ↥G.section15SpanningForestEdges) : Vertex :=
  (G.edgeDescent (section15ForestChild G e)
    (section15ForestChild_ne_root G e)).neighbor

private theorem section15ForestDescent_edge
    (G : FiniteUndirectedMultigraph Vertex Edge)
    (e : ↥G.section15SpanningForestEdges) :
    (G.edgeDescent (section15ForestChild G e)
      (section15ForestChild_ne_root G e)).edge = e.val := by
  have descent := G.rootedForestMap_of_nonrepresentative
    (section15ForestChild G e) (section15ForestChild_ne_root G e)
  exact Sum.inl.inj (descent.symm.trans (section15ForestChild_map G e))

/-- The retained literal edges have a strict ranked orientation and distinct
children. This constructs a forest, without an ambient forest assumption. -/
theorem section15SpanningForestEdges_isForest
    (G : FiniteUndirectedMultigraph Vertex Edge) :
    (G.edgeSubgraph G.section15SpanningForestEdges).IsForest := by
  apply isForest_of_rankedCertificate
  exact {
    rank := fun v => G.simpleGraph.dist v (G.vertexComponentRepresentative v)
    edgeParent := section15ForestParent G
    edgeChild := section15ForestChild G
    connects := by
      intro e
      have connects := G.connects_symm
        (G.edgeDescent (section15ForestChild G e)
          (section15ForestChild_ne_root G e)).connects
      change G.endpoints e.val = _
      simpa [Connects, section15ForestParent,
        section15ForestDescent_edge G e] using connects
    rank_decreases := by
      intro e
      let child := section15ForestChild G e
      let descent := G.edgeDescent child (section15ForestChild_ne_root G e)
      have same : G.SameComponent child descent.neighbor :=
        (G.simpleGraph_reachable_iff child descent.neighbor).mp
          descent.adjacent.reachable
      have representative := G.vertexComponentRepresentative_eq_of_same same
      simpa [section15ForestParent, child, descent, representative] using
        descent.closer
    edgeChild_injective := by
      intro e f same
      have mapped := congrArg G.rootedForestMap same
      rw [section15ForestChild_map G e, section15ForestChild_map G f] at mapped
      exact Subtype.ext (Sum.inl.inj mapped) }

private theorem section15RootedForestMap_image
    (G : FiniteUndirectedMultigraph Vertex Edge) :
    Finset.univ.image G.rootedForestMap =
      G.section15SpanningForestEdges.disjSum Finset.univ := by
  ext tag
  cases tag with
  | inl e => simp [section15SpanningForestEdges]
  | inr c =>
      simp only [Finset.mem_image, Finset.mem_univ, true_and,
        Finset.inr_mem_disjSum]
      constructor
      · intro _; trivial
      · intro _
        refine ⟨Quotient.out c, ?_⟩
        have component : G.componentOf (Quotient.out c) = c := Quotient.out_eq c
        have root : Quotient.out c =
            G.vertexComponentRepresentative (Quotient.out c) := by
          simp only [vertexComponentRepresentative, component,
            componentRepresentative]
        rw [G.rootedForestMap_of_representative _ root, component]

/-- The rooted forest has exactly one selected edge per non-root vertex. -/
theorem section15SpanningForestEdges_card_add_components
    (G : FiniteUndirectedMultigraph Vertex Edge) :
    G.section15SpanningForestEdges.card + Fintype.card G.Component =
      Fintype.card Vertex := by
  have count := congrArg Finset.card (section15RootedForestMap_image G)
  simpa only [Finset.card_image_of_injective _ G.rootedForestMap_injective,
    Finset.card_univ, Finset.card_disjSum] using count.symm

/-- Omitted actual edge identities, not endpoint pairs. -/
def section15FeedbackEdges (G : FiniteUndirectedMultigraph Vertex Edge) :
    Finset Edge :=
  Finset.univ \ G.section15SpanningForestEdges

/-- The number of edges omitted from the chosen forest is exactly the
original circuit rank, including loops and parallel-edge excess. -/
theorem section15FeedbackEdges_card
    (G : FiniteUndirectedMultigraph Vertex Edge) :
    (G.section15FeedbackEdges.card : ℤ) = G.circuitRank := by
  have partition := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ G.section15SpanningForestEdges)
  have roots := G.section15SpanningForestEdges_card_add_components
  have partitionZ : (G.section15FeedbackEdges.card : ℤ) +
      G.section15SpanningForestEdges.card = Fintype.card Edge := by
    exact_mod_cast partition
  have rootsZ : (G.section15SpanningForestEdges.card : ℤ) +
      Fintype.card G.Component = Fintype.card Vertex := by
    exact_mod_cast roots
  unfold circuitRank
  omega

end

end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
