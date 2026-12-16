module

public import Boltzmann.HardSphere.Section15CausalCollisionCaps

/-!
# Exact converse of the particle-line insertion rule

Source: arXiv:2408.07818v3, Definition 4.3, Proposition 4.5(5),
Definition 4.6 and the first-bad-prefix selection in Section 15. This
proof keeps the actual finite multigraph and each original word
position. Post-insertion component caps imply both the preceding caps and
the literal pre-event decision, with its integer Gamma - 1. The particle
reading is explicit; no lower bound on either natural cap is added.

Final-word caps consequently imply every literal prefix cap and every
listed event gate. These graph statements assert neither a word's physical
admission nor an E/T equality, measurable error domain, global realization
or equation (3.20).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Combinatorics
noncomputable section

/-- Post-event caps alone imply the original decision before this event. -/
theorem section15ComponentCaps_gate_of_insert
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (Lambda Gamma : ℕ)
    (first second : Vertex)
    (after : (graph.insertEdge first second).Section15ComponentCaps Lambda Gamma) :
    Section15UnlayeredGraphGate graph .particleLineCount Lambda Gamma first second := by
  classical
  obtain ⟨size, rank⟩ := after first
  by_cases same : graph.SameComponent first second
  · apply Or.inl
    refine ⟨(graph.componentOf_eq_iff first second).mpr same, ?_⟩
    rw [graph.circuitRank_componentSubgraph_insertEdge_of_sameComponent same] at rank
    omega
  · apply Or.inr
    refine ⟨fun equal => same ((graph.componentOf_eq_iff first second).mp equal), ?_, ?_⟩
    · rw [graph.card_componentVertex_insertEdge_of_not_sameComponent same] at size
      exact size
    · rw [graph.circuitRank_componentSubgraph_insertEdge_of_not_sameComponent same] at rank
      exact rank

/-- Every old component has no larger particle count or rank than its
post-event component. Unaffected components are compared literally. -/
theorem section15ComponentCaps_of_insert
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (Lambda Gamma : ℕ)
    (first second : Vertex)
    (after : (graph.insertEdge first second).Section15ComponentCaps Lambda Gamma) :
    graph.Section15ComponentCaps Lambda Gamma := by
  classical
  have endpointBounds :
      (Fintype.card (graph.ComponentVertex (graph.componentOf first)) ≤ Lambda ∧
        (graph.componentSubgraph (graph.componentOf first)).circuitRank ≤ (Gamma : ℤ)) ∧
      (Fintype.card (graph.ComponentVertex (graph.componentOf second)) ≤ Lambda ∧
        (graph.componentSubgraph (graph.componentOf second)).circuitRank ≤ (Gamma : ℤ)) := by
    obtain ⟨size, rank⟩ := after first
    by_cases same : graph.SameComponent first second
    · have equal := (graph.componentOf_eq_iff first second).mpr same
      rw [graph.card_componentVertex_insertEdge_of_sameComponent same] at size
      rw [graph.circuitRank_componentSubgraph_insertEdge_of_sameComponent same] at rank
      have oldRank : (graph.componentSubgraph (graph.componentOf first)).circuitRank ≤
          (Gamma : ℤ) := by omega
      refine ⟨⟨size, oldRank⟩, ?_⟩
      rw [← equal]
      exact ⟨size, oldRank⟩
    · rw [graph.card_componentVertex_insertEdge_of_not_sameComponent same] at size
      rw [graph.circuitRank_componentSubgraph_insertEdge_of_not_sameComponent same] at rank
      have firstNonnegative := (graph.componentSubgraph (graph.componentOf first)).circuitRank_nonneg
      have secondNonnegative := (graph.componentSubgraph (graph.componentOf second)).circuitRank_nonneg
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  intro vertex
  by_cases atFirst : graph.componentOf vertex = graph.componentOf first
  · rw [atFirst]
    exact endpointBounds.1
  · by_cases atSecond : graph.componentOf vertex = graph.componentOf second
    · rw [atSecond]
      exact endpointBounds.2
    · have unchanged := after vertex
      rw [graph.card_componentVertex_insertEdge_of_unaffected atFirst atSecond,
        graph.circuitRank_componentSubgraph_insertEdge_of_unaffected atFirst atSecond] at unchanged
      exact unchanged

/-- Exact local equivalence, with neither positive-cap nor no-parallel-edge
hypotheses. All vertices and original edge identities are retained. -/
theorem section15ComponentCaps_insert_iff
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (Lambda Gamma : ℕ)
    (first second : Vertex) :
    (graph.insertEdge first second).Section15ComponentCaps Lambda Gamma ↔
      graph.Section15ComponentCaps Lambda Gamma ∧
        Section15UnlayeredGraphGate graph .particleLineCount Lambda Gamma first second := by
  constructor
  · intro after
    exact ⟨section15ComponentCaps_of_insert graph Lambda Gamma first second after,
      section15ComponentCaps_gate_of_insert graph Lambda Gamma first second after⟩
  · rintro ⟨before, enabled⟩
    exact section15ComponentCaps_insert_of_gate graph Lambda Gamma first second before enabled

end
end Boltzmann.HardSphere

namespace Boltzmann.Molecule
open Boltzmann.Combinatorics Boltzmann.HardSphere
noncomputable section

/-- The exact insertion equivalence on a literal original-word append. -/
theorem section15Word_caps_append_iff {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (pair : {pair : Fin N × Fin N // pair.1 ≠ pair.2}) (Lambda Gamma : ℕ) :
    (orderedPhysicalCollisionWordGraph (word ++ [pair])).Section15ComponentCaps Lambda Gamma ↔
      (orderedPhysicalCollisionWordGraph word).Section15ComponentCaps Lambda Gamma ∧
        Section15UnlayeredGraphGate (orderedPhysicalCollisionWordGraph word)
          .particleLineCount Lambda Gamma pair.1.1 pair.1.2 := by
  have comparison :
      (orderedPhysicalCollisionWordGraph (word ++ [pair])).Section15ComponentCaps Lambda Gamma ↔
        ((orderedPhysicalCollisionWordGraph word).insertEdge pair.1.1 pair.1.2).Section15ComponentCaps
          Lambda Gamma := by
    constructor <;> intro bounded vertex
    · have bound := bounded vertex
      rw [section15WordAppendGraph_size, section15WordAppendGraph_rank] at bound
      exact bound
    · rw [section15WordAppendGraph_size, section15WordAppendGraph_rank]
      exact bounded vertex
  exact comparison.trans
    (section15ComponentCaps_insert_iff (orderedPhysicalCollisionWordGraph word)
      Lambda Gamma pair.1.1 pair.1.2)

/-- Removing any literal terminal suffix cannot violate either cap. -/
theorem section15Word_caps_of_append {N : ℕ}
    (word suffix : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (Lambda Gamma : ℕ)
    (bounded : (orderedPhysicalCollisionWordGraph (word ++ suffix)).Section15ComponentCaps
      Lambda Gamma) :
    (orderedPhysicalCollisionWordGraph word).Section15ComponentCaps Lambda Gamma := by
  revert bounded
  induction suffix using List.reverseRecOn with
  | nil =>
    intro bounded
    rw [List.append_nil] at bounded
    exact bounded
  | append_singleton suffix pair induction =>
    intro bounded
    have last : (orderedPhysicalCollisionWordGraph ((word ++ suffix) ++ [pair])).Section15ComponentCaps
        Lambda Gamma := by
      rw [List.append_assoc]
      exact bounded
    exact induction ((section15Word_caps_append_iff (word ++ suffix) pair Lambda Gamma).mp last).1

/-- Every actual prefix inherits the final word's component caps. The
length may exceed the word length, in which case take is the same word. -/
theorem section15Word_caps_take_of_caps {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (Lambda Gamma : ℕ)
    (bounded : (orderedPhysicalCollisionWordGraph word).Section15ComponentCaps Lambda Gamma)
    (length : ℕ) :
    (orderedPhysicalCollisionWordGraph (word.take length)).Section15ComponentCaps Lambda Gamma := by
  apply section15Word_caps_of_append (word.take length) (word.drop length) Lambda Gamma
  rw [List.take_append_drop]
  exact bounded

/-- For the next ORIGINAL event, only its including-event prefix cap is
needed to derive the gate on the excluding-event prefix. -/
theorem section15Word_event_enabled_of_postcaps {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (Lambda Gamma : ℕ) (index : Fin word.length)
    (bounded : (orderedPhysicalCollisionWordGraph (word.take (index.val + 1))).Section15ComponentCaps
      Lambda Gamma) :
    Section15UnlayeredGraphGate (orderedPhysicalCollisionWordGraph (word.take index.val))
      .particleLineCount Lambda Gamma (word.get index).1.1 (word.get index).1.2 := by
  have prefixEq : word.take (index.val + 1) = word.take index.val ++ [word.get index] :=
    List.take_succ_eq_append_getElem index.isLt
  rw [prefixEq] at bounded
  exact ((section15Word_caps_append_iff (word.take index.val) (word.get index)
    Lambda Gamma).mp bounded).2

/-- Final caps enable every listed event on its same original preceding
word. This does not assert physical admission for an arbitrary word. -/
theorem section15Word_events_enabled_of_caps {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (Lambda Gamma : ℕ)
    (bounded : (orderedPhysicalCollisionWordGraph word).Section15ComponentCaps Lambda Gamma)
    (index : Fin word.length) :
    Section15UnlayeredGraphGate (orderedPhysicalCollisionWordGraph (word.take index.val))
      .particleLineCount Lambda Gamma (word.get index).1.1 (word.get index).1.2 :=
  section15Word_event_enabled_of_postcaps word Lambda Gamma index
    (section15Word_caps_take_of_caps word Lambda Gamma bounded (index.val + 1))

end
end Boltzmann.Molecule
