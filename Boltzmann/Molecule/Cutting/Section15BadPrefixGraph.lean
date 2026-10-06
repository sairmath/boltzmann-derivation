module

public import Boltzmann.Combinatorics.MultigraphSameComponentInsertion
public import Boltzmann.Combinatorics.MultigraphDistinctComponentInsertion
public import Boltzmann.Combinatorics.MultigraphUnaffectedComponentInsertion
public import Boltzmann.Combinatorics.EmptyMultigraphComponents

/-!
# First-bad-prefix component bounds: the exact one-event graph step

Source: Definitions 3.13 and 4.6 and the rank-window selection used in
Section 15 of arXiv:2408.07818v3. Before the first bad collision prefix,
every actual component satisfies the particle and recollision caps.
Inserting its next actual pair changes only the component containing that
pair. Its actual vertex cardinality is at most twice the particle cap;
its integer circuit rank is at most twice the recollision cap.

These are proved graph facts, not assumed dynamics invariants or a new
reading of the truncated gate. Isolated original vertices are retained.
The particle bound here is the component bound, not the later source
bound including root spectators. The original-history prefix selection
and its reduction to a molecule are separate tasks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph
noncomputable section
open Classical

variable {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- The two original caps on every actual vertex component. -/
def Section15ComponentCaps (graph : FiniteUndirectedMultigraph Vertex Edge)
    (Lambda Gamma : ℕ) : Prop :=
  ∀ vertex, Fintype.card (graph.ComponentVertex (graph.componentOf vertex)) ≤ Lambda ∧
    (graph.componentSubgraph (graph.componentOf vertex)).circuitRank ≤ (Gamma : ℤ)

/-- The empty event prefix has singleton particle components and zero rank. -/
theorem section15ComponentCaps_empty (graph : FiniteUndirectedMultigraph Vertex Edge)
    [IsEmpty Edge] (Lambda Gamma : ℕ) (positive : 1 ≤ Lambda) :
    graph.Section15ComponentCaps Lambda Gamma := by
  intro vertex
  rw [graph.card_componentVertex_of_isEmpty_edge,
    graph.circuitRank_componentSubgraph_of_isEmpty_edge]
  exact ⟨positive, by omega⟩

/-- Exact insertion formulas prove both upper bounds for the affected
component; its number of particles is its actual vertex-subtype cardinality. -/
theorem section15_insertEdge_affected_bounds
    (graph : FiniteUndirectedMultigraph Vertex Edge) (Lambda Gamma : ℕ)
    (gammaPositive : 1 ≤ Gamma) (prior : graph.Section15ComponentCaps Lambda Gamma)
    (first second : Vertex) :
    Fintype.card ((graph.insertEdge first second).ComponentVertex
      ((graph.insertEdge first second).componentOf first)) ≤ 2 * Lambda ∧
    ((graph.insertEdge first second).componentSubgraph
      ((graph.insertEdge first second).componentOf first)).circuitRank ≤ 2 * (Gamma : ℤ) := by
  have firstBound := prior first
  have secondBound := prior second
  by_cases same : graph.SameComponent first second
  · rw [graph.card_componentVertex_insertEdge_of_sameComponent same,
      graph.circuitRank_componentSubgraph_insertEdge_of_sameComponent same]
    constructor <;> omega
  · rw [graph.card_componentVertex_insertEdge_of_not_sameComponent same,
      graph.circuitRank_componentSubgraph_insertEdge_of_not_sameComponent same]
    constructor <;> omega

/-- If this single insertion first violates the caps, it is the actual
inserted-pair component that violates one, with both doubled upper bounds.
No already-selected bad component or rank window is an input. -/
theorem section15_insertEdge_bad_component
    (graph : FiniteUndirectedMultigraph Vertex Edge) (Lambda Gamma : ℕ)
    (gammaPositive : 1 ≤ Gamma) (prior : graph.Section15ComponentCaps Lambda Gamma)
    (first second : Vertex)
    (bad : ¬ (graph.insertEdge first second).Section15ComponentCaps Lambda Gamma) :
    Fintype.card ((graph.insertEdge first second).ComponentVertex
      ((graph.insertEdge first second).componentOf first)) ≤ 2 * Lambda ∧
    ((graph.insertEdge first second).componentSubgraph
      ((graph.insertEdge first second).componentOf first)).circuitRank ≤ 2 * (Gamma : ℤ) ∧
    (Lambda < Fintype.card ((graph.insertEdge first second).ComponentVertex
        ((graph.insertEdge first second).componentOf first)) ∨
      (Gamma : ℤ) < ((graph.insertEdge first second).componentSubgraph
        ((graph.insertEdge first second).componentOf first)).circuitRank) := by
  obtain ⟨sizeBound, rankBound⟩ :=
    graph.section15_insertEdge_affected_bounds Lambda Gamma gammaPositive prior first second
  refine ⟨sizeBound, rankBound, ?_⟩
  by_contra noViolation
  push Not at noViolation
  apply bad
  intro vertex
  by_cases affected : (graph.insertEdge first second).componentOf vertex =
      (graph.insertEdge first second).componentOf first
  · rw [affected]
    exact noViolation
  · have awayFirst : graph.componentOf vertex ≠ graph.componentOf first := by
      intro equal
      exact affected ((graph.componentOf_insertEdge_eq_first_iff first second vertex).mpr
        (Or.inl equal))
    have awaySecond : graph.componentOf vertex ≠ graph.componentOf second := by
      intro equal
      exact affected ((graph.componentOf_insertEdge_eq_first_iff first second vertex).mpr
        (Or.inr equal))
    rw [graph.card_componentVertex_insertEdge_of_unaffected awayFirst awaySecond,
      graph.circuitRank_componentSubgraph_insertEdge_of_unaffected awayFirst awaySecond]
    exact prior vertex

end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph
