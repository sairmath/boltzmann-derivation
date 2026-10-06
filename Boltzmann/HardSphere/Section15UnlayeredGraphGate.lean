module

public import Boltzmann.HardSphere.Definition43GraphIsoGate
public import Boltzmann.Molecule.Cutting.Section15BadPrefixGraph

/-!
# The exact Definition-4.3 cap rule on a finite unlayered collision graph

Source: arXiv:2408.07818v3, Definitions 3.6, 3.13 and 4.3, Remark 4.4,
and Appendix A, printed pages 27, 29, 35 and 187. The decision in (4.2)
uses only the physical component, its size, and its integer circuit rank.
Layer annotations do not occur in it. Separate event identities retain
parallel collisions. The source's two size readings remain explicit:
printed |M| counts edges, while Proposition 4.5(5) counts particle vertices.
Neither reading is silently identified with the other.

This is a finite graph rule and its exact representation/insertion laws,
not a constructed all-time dynamics, a semantic layered oracle, or a new
physical error. At an actual collision it must be applied to the graph
before that event; a closed graph with a terminal edge is not that graph.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Combinatorics
noncomputable section

/-- Both literal branches of (4.2), with no layer or history oracle. -/
def Section15UnlayeredGraphGate {Vertex Edge : Type*}
    [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Vertex) : Prop :=
  let size : graph.Component → ℕ := fun component =>
    match reading with
    | .printedAtomCount => Fintype.card (graph.ComponentEdge component)
    | .particleLineCount => Fintype.card (graph.ComponentVertex component)
  (graph.componentOf first = graph.componentOf second ∧
      (graph.componentSubgraph (graph.componentOf first)).circuitRank ≤ (Gamma : ℤ) - 1) ∨
    (graph.componentOf first ≠ graph.componentOf second ∧
      size (graph.componentOf first) + size (graph.componentOf second) ≤ Lambda ∧
      (graph.componentSubgraph (graph.componentOf first)).circuitRank +
        (graph.componentSubgraph (graph.componentOf second)).circuitRank ≤ (Gamma : ℤ))

theorem section15UnlayeredGraphGate_comm {Vertex Edge : Type*}
    [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Vertex) :
    Section15UnlayeredGraphGate graph reading Lambda Gamma first second ↔
      Section15UnlayeredGraphGate graph reading Lambda Gamma second first := by
  unfold Section15UnlayeredGraphGate
  constructor
  · rintro (⟨same, rank⟩ | ⟨different, size, rank⟩)
    · exact Or.inl ⟨same.symm, same ▸ rank⟩
    · exact Or.inr ⟨different.symm, by simpa only [add_comm] using size,
        by simpa only [add_comm] using rank⟩
  · rintro (⟨same, rank⟩ | ⟨different, size, rank⟩)
    · exact Or.inl ⟨same.symm, same ▸ rank⟩
    · exact Or.inr ⟨different.symm, by simpa only [add_comm] using size,
        by simpa only [add_comm] using rank⟩

/-- A real graph isomorphism transports each COMPONENT quantity; aggregate
rank or edge-count equality alone is not used to transfer a local gate. -/
theorem section15UnlayeredGraphGate_iso_iff
    {Vertex Edge Vertex' Edge' : Type*}
    [Fintype Vertex] [Fintype Edge] [Fintype Vertex'] [Fintype Edge']
    {source : FiniteUndirectedMultigraph Vertex Edge}
    {target : FiniteUndirectedMultigraph Vertex' Edge'}
    (iso : FiniteUndirectedMultigraphIso source target)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Vertex) :
    Section15UnlayeredGraphGate source reading Lambda Gamma first second ↔
      Section15UnlayeredGraphGate target reading Lambda Gamma
        (iso.vertexEquiv first) (iso.vertexEquiv second) := by
  have owners : source.componentOf first = source.componentOf second ↔
      target.componentOf (iso.vertexEquiv first) = target.componentOf (iso.vertexEquiv second) := by
    rw [← iso.componentEquiv_componentOf, ← iso.componentEquiv_componentOf]
    exact iso.componentEquiv.injective.eq_iff.symm
  have edges (vertex : Vertex) :
      Fintype.card (source.ComponentEdge (source.componentOf vertex)) =
        Fintype.card (target.ComponentEdge (target.componentOf (iso.vertexEquiv vertex))) := by
    have transported := iso.componentEdge_card_eq (source.componentOf vertex)
    rw [iso.componentEquiv_componentOf] at transported
    exact transported
  have vertices (vertex : Vertex) :
      Fintype.card (source.ComponentVertex (source.componentOf vertex)) =
        Fintype.card (target.ComponentVertex (target.componentOf (iso.vertexEquiv vertex))) := by
    have transported := Fintype.card_congr (iso.componentSubgraphVertexEquiv (source.componentOf vertex))
    rw [iso.componentEquiv_componentOf] at transported
    exact transported
  have ranks (vertex : Vertex) :
      (source.componentSubgraph (source.componentOf vertex)).circuitRank =
        (target.componentSubgraph (target.componentOf (iso.vertexEquiv vertex))).circuitRank := by
    have transported := iso.componentSubgraph_circuitRank_eq (source.componentOf vertex)
    rw [iso.componentEquiv_componentOf] at transported
    exact transported
  cases reading <;>
    simp only [Section15UnlayeredGraphGate, ne_eq, owners, edges first, edges second,
      vertices first, vertices second, ranks first, ranks second]

/-- The original integer Gamma-1 test bounds the rank after this one
actual inserted edge, under either source size reading. -/
theorem section15UnlayeredGraphGate_insert_rank_le {Vertex Edge : Type*}
    [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Vertex)
    (gate : Section15UnlayeredGraphGate graph reading Lambda Gamma first second) :
    ((graph.insertEdge first second).componentSubgraph
      ((graph.insertEdge first second).componentOf first)).circuitRank ≤ (Gamma : ℤ) := by
  rcases gate with ⟨same, rank⟩ | ⟨different, _size, rank⟩
  · rw [graph.circuitRank_componentSubgraph_insertEdge_of_sameComponent
      ((graph.componentOf_eq_iff first second).mp same)]
    omega
  · rw [graph.circuitRank_componentSubgraph_insertEdge_of_not_sameComponent
      (fun same => different ((graph.componentOf_eq_iff first second).mpr same))]
    exact rank

/-- The particle-line reading controls the inserted component size.
The same-component branch needs its genuine previous size invariant. -/
theorem section15UnlayeredGraphGate_insert_particleCard_le {Vertex Edge : Type*}
    [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (Lambda Gamma : ℕ)
    (first second : Vertex)
    (prior : Fintype.card (graph.ComponentVertex (graph.componentOf first)) ≤ Lambda)
    (gate : Section15UnlayeredGraphGate graph .particleLineCount Lambda Gamma first second) :
    Fintype.card ((graph.insertEdge first second).ComponentVertex
      ((graph.insertEdge first second).componentOf first)) ≤ Lambda := by
  rcases gate with ⟨same, _rank⟩ | ⟨different, size, _rank⟩
  · rw [graph.card_componentVertex_insertEdge_of_sameComponent
      ((graph.componentOf_eq_iff first second).mp same)]
    exact prior
  · rw [graph.card_componentVertex_insertEdge_of_not_sameComponent
      (fun same => different ((graph.componentOf_eq_iff first second).mpr same))]
    exact size

/-- The initial finite graph has the expected genuinely decidable rule:
distinct isolated particles cost two particle lines, but zero old atoms.
This preserves rather than conceals the source notation discrepancy. -/
theorem section15UnlayeredGraphGate_empty_iff {Vertex Edge : Type*}
    [Fintype Vertex] [Fintype Edge] [IsEmpty Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Vertex) (different : first ≠ second) :
    Section15UnlayeredGraphGate graph reading Lambda Gamma first second ↔
      match reading with
      | .printedAtomCount => True
      | .particleLineCount => 2 ≤ Lambda := by
  cases reading <;>
    simp [Section15UnlayeredGraphGate, graph.componentOf_eq_iff_eq_of_isEmpty_edge,
      different, graph.card_componentVertex_of_isEmpty_edge,
      graph.circuitRank_componentSubgraph_of_isEmpty_edge]

end
end Boltzmann.HardSphere
