module

public import Boltzmann.HardSphere.Section15CausalHistoryGoverning
public import Boltzmann.HardSphere.CanonicalCollisionWordHorizonPrefix
public import Boltzmann.Molecule.Cutting.Section15BadPrefixWord

/-!
# Actual finite collisions obey the causal guard and preserve both caps

Source: arXiv:2408.07818v3, Definitions 3.13, 3.15 and 4.3,
Proposition 4.5(5), printed pages 29 and 35--36. The particle-line reading
is explicit. Each event of a supplied finite regular certified history
satisfies the guard on its EXACT chronological prefix. This comes from
the certificate's collision iff, not from an assumed graph invariant.
The event-time prefix identity and literal append/insertion comparison
retain original particles, repeated pair occurrences and zero-time events.

Induction starts with the actual empty word and proves every prefix's
component particle cardinality is at most Lambda and its integer circuit
rank is at most Gamma. Only 1 <= Lambda is required; Gamma is natural.
The last strict-history graph excludes a possible terminal event, while
that event's own pre-event gate is still covered by the local theorem.

This is a pointwise theorem for a SUPPLIED certificate and finite regular
horizon. It does not construct a global realization, specialize an AE law
to arbitrary initial data, use the old layered oracle, or identify the
original Definition-4.8 error or equation (3.20).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal
noncomputable section

/-- The graph immediately before original event `index` has exactly the
preceding original list positions, not merely an equal number of edges. -/
theorem RegularTrajectoryOn.section15_strictHistory_at_event_eq_take
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (index : Fin regular.strictPastCollisionCount) :
    (regular.mono (regular.strictPastCollisionTime_spec index).2.le).strictPastCollisionOrderedPairs =
      regular.strictPastCollisionOrderedPairs.take index.val := by
  let earlier := regular.mono (regular.strictPastCollisionTime_spec index).2.le
  have count : earlier.strictPastCollisionCount = index.val := by
    change earlier.strictPastCollisionTimeFinset.card = index.val
    rw [earlier.strictPastCollisionTimeFinset_eq_filter_of_le regular
      (regular.strictPastCollisionTime_spec index).2.le]
    exact finiteTouchRank_orderEmbOfFin regular.strictPastCollisionTimeFinset index
  rw [earlier.strictPastCollisionOrderedPairs_eq_take_of_le regular
    (regular.strictPastCollisionTime_spec index).2.le, count]

/-- Every ACTUAL collision of the supplied regular certificate obeys its
strictly-past finite gate, including a collision at the query itself. -/
theorem ModifiedDynamicsCertificate.section15_causal_collision_gate
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma) initial)
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (first second : Fin N) (different : first ≠ second)
    (collision : ∃ normal : Velocity d,
      CollisionAtPair epsilon certificate.trajectory query first second normal) :
    regular.section15FiniteHistoryGate reading Lambda Gamma first second := by
  have enabled := (certificate.exists_collisionAtPair_iff query different).mp collision
  have finiteGate := (section15CausalHistoryGoverning_actual_iff regular
    reading Lambda Gamma (distinctParticlePair first second different)).mp enabled.2
  exact (regular.section15FiniteHistoryPairGate_mk reading Lambda Gamma
    first second different).mp finiteGate

/-- The next literal actual word entry is enabled on precisely `take i`.
The ordered representative is the canonical actual event's original pair. -/
theorem ModifiedDynamicsCertificate.section15_causal_word_prefix_gate
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma) initial)
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (index : Fin regular.strictPastCollisionOrderedPairs.length) :
    Section15UnlayeredGraphGate
      (orderedPhysicalCollisionWordGraph (regular.strictPastCollisionOrderedPairs.take index.val))
      reading Lambda Gamma
      (regular.strictPastCollisionOrderedPairs.get index).1.1
      (regular.strictPastCollisionOrderedPairs.get index).1.2 := by
  let original := Fin.cast regular.strictPastCollisionOrderedPairs_length index
  let earlier := regular.mono (regular.strictPastCollisionTime_spec original).2.le
  have gate := certificate.section15_causal_collision_gate reading Lambda Gamma earlier
    (regular.strictPastCollisionOrderedPair original).1.1
    (regular.strictPastCollisionOrderedPair original).1.2
    (regular.strictPastCollisionOrderedPair original).2
    (regular.strictPastCollisionOrderedPair_collision original)
  change Section15UnlayeredGraphGate
    (orderedPhysicalCollisionWordGraph earlier.strictPastCollisionOrderedPairs)
    reading Lambda Gamma _ _ at gate
  rw [regular.section15_strictHistory_at_event_eq_take original] at gate
  rw [regular.strictPastCollisionOrderedPairs_get]
  exact gate

/-- The genuine particle-line gate preserves BOTH caps for every
component, including components unaffected by this actual insertion. -/
theorem section15ComponentCaps_insert_of_gate
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (Lambda Gamma : ℕ)
    (first second : Vertex) (prior : graph.Section15ComponentCaps Lambda Gamma)
    (gate : Section15UnlayeredGraphGate graph .particleLineCount Lambda Gamma first second) :
    (graph.insertEdge first second).Section15ComponentCaps Lambda Gamma := by
  intro vertex
  by_cases affected : (graph.insertEdge first second).componentOf vertex =
      (graph.insertEdge first second).componentOf first
  · rw [affected]
    exact ⟨section15UnlayeredGraphGate_insert_particleCard_le graph Lambda Gamma
      first second (prior first).1 gate,
      section15UnlayeredGraphGate_insert_rank_le graph .particleLineCount Lambda Gamma
        first second gate⟩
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

/-- Literal finite-word induction, using a gate for each next original
pair. This helper makes no physical claim for an arbitrary word. -/
theorem section15Word_prefix_caps_of_gates {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (Lambda Gamma : ℕ) (lambdaPositive : 1 ≤ Lambda)
    (gates : ∀ index : Fin word.length,
      Section15UnlayeredGraphGate (orderedPhysicalCollisionWordGraph (word.take index.val))
        .particleLineCount Lambda Gamma (word.get index).1.1 (word.get index).1.2)
    (length : ℕ) (within : length ≤ word.length) :
    (orderedPhysicalCollisionWordGraph (word.take length)).Section15ComponentCaps Lambda Gamma := by
  induction length with
  | zero =>
    rw [List.take_zero]
    letI : IsEmpty (Fin ([] : List {pair : Fin N × Fin N // pair.1 ≠ pair.2}).length) :=
      inferInstanceAs (IsEmpty (Fin 0))
    exact (orderedPhysicalCollisionWordGraph
      ([] : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})).section15ComponentCaps_empty
        Lambda Gamma lambdaPositive
  | succ length induction =>
    let index : Fin word.length := ⟨length, by omega⟩
    have previous := induction (by omega)
    have inserted := section15ComponentCaps_insert_of_gate
      (orderedPhysicalCollisionWordGraph (word.take length)) Lambda Gamma
      (word.get index).1.1 (word.get index).1.2 previous (gates index)
    have prefixEq : word.take (length + 1) = word.take length ++ [word.get index] :=
      List.take_succ_eq_append_getElem index.isLt
    rw [prefixEq]
    intro vertex
    rw [section15WordAppendGraph_size, section15WordAppendGraph_rank]
    exact inserted vertex

/-- All prefixes of this SAME actual certified finite collision history
obey the original particle and recollision caps; no invariant is supplied. -/
theorem ModifiedDynamicsCertificate.section15_causal_prefix_caps
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (Lambda Gamma : ℕ) (lambdaPositive : 1 ≤ Lambda)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (length : ℕ) (within : length ≤ regular.strictPastCollisionOrderedPairs.length) :
    (orderedPhysicalCollisionWordGraph (regular.strictPastCollisionOrderedPairs.take length)).Section15ComponentCaps
      Lambda Gamma :=
  section15Word_prefix_caps_of_gates regular.strictPastCollisionOrderedPairs Lambda Gamma
    lambdaPositive (certificate.section15_causal_word_prefix_gate .particleLineCount
      Lambda Gamma regular) length within

/-- The final strict-history graph itself has the proved component caps.
The conclusion is on actual original particles and actual event edges. -/
theorem ModifiedDynamicsCertificate.section15_causal_history_caps
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (Lambda Gamma : ℕ) (lambdaPositive : 1 ≤ Lambda)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      Lambda Gamma := by
  have caps := certificate.section15_causal_prefix_caps
    Lambda Gamma lambdaPositive regular regular.strictPastCollisionOrderedPairs.length le_rfl
  rw [List.take_length] at caps
  exact caps

end
end Boltzmann.HardSphere
