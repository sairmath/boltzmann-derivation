module

public import Boltzmann.Molecule.Cutting.ToyLayerBottomCycleGraph

/-!
# A literal separating edge between two distinct vertices of a forest

This is the finite-multigraph graph ingredient for an actual Definition 12.8
refinement site. Connectivity supplies a vertex-simple path internally; no
path or separating-edge certificate is a caller input. Only one literal edge
identity is erased. Actual O-deletion and fixed-layer transport are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge] [DecidableEq Edge]

private theorem c2602_sameComponent_erase_of_walk_avoids
    (G : FiniteUndirectedMultigraph Vertex Edge) (edge : Edge)
    (first second : Vertex) (connects : G.Connects edge first second)
    {a b : Vertex} (walk : G.simpleGraph.Walk a b)
    (avoids : first ∉ walk.support) :
    (G.edgeSubgraph (Finset.univ.erase edge)).SameComponent a b := by
  classical
  revert avoids
  induction walk with
  | nil =>
      intro _
      exact Relation.EqvGen.refl _
  | @cons a next b adjacent tail ih =>
      intro avoids
      have avoidsTail : first ∉ tail.support :=
        fun member => avoids (List.mem_cons_of_mem _ member)
      obtain ⟨other, otherConnects⟩ := ((G.simpleGraph_adj a next).mp adjacent).2
      have different : other ≠ edge := by
        intro equal
        subst other
        rcases otherConnects.order_eq_or_swap connects with pairs | pairs
        · apply avoids
          change first ∈ a :: tail.support
          exact List.mem_cons.mpr (Or.inl pairs.1.symm)
        · exact avoidsTail (pairs.2 ▸ tail.start_mem_support)
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ ⟨⟨other, by simp [different]⟩, otherConnects⟩)
        (ih avoidsTail)

/-- Distinct connected vertices in a finite multigraph forest are separated
by erasing one actual edge identity. Loops and parallel identities are not
collapsed in the erased graph or in the forest contradiction. -/
theorem exists_edge_erase_not_sameComponent_of_isForest
    (G : FiniteUndirectedMultigraph Vertex Edge) (forest : G.IsForest)
    {p q : Vertex} (distinct : p ≠ q) (connected : G.SameComponent p q) :
    ∃ edge : Edge,
      ¬ (G.edgeSubgraph (Finset.univ.erase edge)).SameComponent p q := by
  classical
  obtain ⟨walk, path⟩ := ((G.simpleGraph_reachable_iff p q).mpr connected).exists_isPath
  cases walk with
  | nil => exact False.elim (distinct rfl)
  | @cons _ next _ adjacent tail =>
      obtain ⟨edge, connects⟩ := ((G.simpleGraph_adj p next).mp adjacent).2
      have avoids : p ∉ tail.support :=
        ((SimpleGraph.Walk.cons_isPath_iff adjacent tail).mp path).2
      have tailInErase :
          (G.edgeSubgraph (Finset.univ.erase edge)).SameComponent next q :=
        c2602_sameComponent_erase_of_walk_avoids G edge p next connects tail avoids
      refine ⟨edge, ?_⟩
      intro erased
      have positive := G.toy_circuitRank_pos_of_erase_connected edge p next connects
        (Relation.EqvGen.trans _ _ _ erased (Relation.EqvGen.symm _ _ tailInErase))
      have zero := G.circuitRank_eq_zero_iff_isForest.mpr forest
      omega

end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
