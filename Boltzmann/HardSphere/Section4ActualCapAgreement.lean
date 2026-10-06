module

public import Boltzmann.HardSphere.Section4ActualHistoryGate
public import Boltzmann.HardSphere.Section4PrecollisionalRuleTransport
public import Boltzmann.Combinatorics.MultigraphSameComponentInsertion
public import Boltzmann.Combinatorics.MultigraphDistinctComponentInsertion
public import Boltzmann.Combinatorics.MultigraphUnaffectedComponentInsertion
public import Boltzmann.HardSphere.CanonicalCollisionWordHorizonPrefix
public import Boltzmann.HardSphere.ExtendedDynamics

/-!
# Exact final collision-word caps enable the actual source events

Source: arXiv:2408.07818v3, Definitions 4.3 and 4.6, Proposition 4.7.
This is a minimal port of the exact graph insertion/word-prefix arguments
from the prior Section15 component-cap development. It has no cutting, collision
word admission, measurable selection or AE-rigidity dependency.
The final physical comparison below is new and uses finite-history
certificate uniqueness on the actual pre-collisional source histories.
The original legacy Definition46Context is not inhabited or identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph
noncomputable section
/-- The original particle and integer recollision caps at each physical vertex. -/
def Section4ComponentCaps {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (Lambda Gamma : ℕ) : Prop :=
  ∀ vertex, Fintype.card (graph.ComponentVertex (graph.componentOf vertex)) ≤ Lambda ∧
    (graph.componentSubgraph (graph.componentOf vertex)).circuitRank ≤ (Gamma : ℤ)
end
end Boltzmann.Combinatorics.FiniteUndirectedMultigraph

namespace Boltzmann.HardSphere
open Boltzmann.Combinatorics
noncomputable section

/-- Post-event caps alone imply the original decision before this event. -/
theorem section4ComponentCaps_gate_of_insert
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (Lambda Gamma : ℕ)
    (first second : Vertex)
    (after : (graph.insertEdge first second).Section4ComponentCaps Lambda Gamma) :
    Section4UnlayeredGraphGate graph .particleLineCount Lambda Gamma first second := by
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
theorem section4ComponentCaps_of_insert
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (Lambda Gamma : ℕ)
    (first second : Vertex)
    (after : (graph.insertEdge first second).Section4ComponentCaps Lambda Gamma) :
    graph.Section4ComponentCaps Lambda Gamma := by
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

end
end Boltzmann.HardSphere

namespace Boltzmann.Molecule
noncomputable section
open Classical Boltzmann.Combinatorics

/-- Appending a collision preserves all old edge positions and assigns
the new pair the unique last position; every particle vertex is fixed. -/
def section4WordAppendGraphIso {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (pair : {pair : Fin N × Fin N // pair.1 ≠ pair.2}) :
    FiniteUndirectedMultigraphIso
      ((orderedPhysicalCollisionWordGraph word).insertEdge pair.1.1 pair.1.2)
      (orderedPhysicalCollisionWordGraph (word ++ [pair])) where
  vertexEquiv := Equiv.refl (Fin N)
  edgeEquiv := (finSuccEquiv' (Fin.last word.length)).symm.trans
    (finCongr (by simp))
  endpoints_map edge := by
    cases edge with
    | none => simp [orderedPhysicalCollisionWordGraph, List.get_eq_getElem]
    | some index =>
      simp [orderedPhysicalCollisionWordGraph, List.get_eq_getElem, Fin.succAbove_last]

/-- The append graph isomorphism fixes the original physical labels. -/
theorem section4WordAppendGraphIso_vertexEquiv {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (pair : {pair : Fin N × Fin N // pair.1 ≠ pair.2}) :
    (section4WordAppendGraphIso word pair).vertexEquiv = Equiv.refl (Fin N) := rfl

/-- The exact component rank at each unchanged physical particle agrees. -/
theorem section4WordAppendGraph_rank {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (pair : {pair : Fin N × Fin N // pair.1 ≠ pair.2}) (particle : Fin N) :
    let appended := orderedPhysicalCollisionWordGraph (word ++ [pair])
    let inserted := (orderedPhysicalCollisionWordGraph word).insertEdge pair.1.1 pair.1.2
    (appended.componentSubgraph (appended.componentOf particle)).circuitRank =
      (inserted.componentSubgraph (inserted.componentOf particle)).circuitRank := by
  have compared := (section4WordAppendGraphIso word pair).componentSubgraph_circuitRank_eq
    (((orderedPhysicalCollisionWordGraph word).insertEdge pair.1.1 pair.1.2).componentOf particle)
  rw [(section4WordAppendGraphIso word pair).componentEquiv_componentOf] at compared
  exact compared.symm

/-- The exact component particle count at each unchanged label agrees. -/
theorem section4WordAppendGraph_size {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (pair : {pair : Fin N × Fin N // pair.1 ≠ pair.2}) (particle : Fin N) :
    let appended := orderedPhysicalCollisionWordGraph (word ++ [pair])
    let inserted := (orderedPhysicalCollisionWordGraph word).insertEdge pair.1.1 pair.1.2
    Fintype.card (appended.ComponentVertex (appended.componentOf particle)) =
      Fintype.card (inserted.ComponentVertex (inserted.componentOf particle)) := by
  have compared := Fintype.card_congr
    ((section4WordAppendGraphIso word pair).componentSubgraphVertexEquiv
      (((orderedPhysicalCollisionWordGraph word).insertEdge pair.1.1 pair.1.2).componentOf particle))
  rw [(section4WordAppendGraphIso word pair).componentEquiv_componentOf] at compared
  exact compared.symm

end
end Boltzmann.Molecule

namespace Boltzmann.Molecule
open Boltzmann.Combinatorics Boltzmann.HardSphere
noncomputable section

/-- The final appended event's actual post-caps imply both old caps and
the original preceding gate, on exactly the same physical labels. -/
theorem section4Word_caps_before_and_gate {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (pair : {pair : Fin N × Fin N // pair.1 ≠ pair.2}) (Lambda Gamma : ℕ)
    (after : (orderedPhysicalCollisionWordGraph (word ++ [pair])).Section4ComponentCaps
      Lambda Gamma) :
    (orderedPhysicalCollisionWordGraph word).Section4ComponentCaps Lambda Gamma ∧
      Section4UnlayeredGraphGate (orderedPhysicalCollisionWordGraph word)
        .particleLineCount Lambda Gamma pair.1.1 pair.1.2 := by
  have inserted :
      ((orderedPhysicalCollisionWordGraph word).insertEdge pair.1.1 pair.1.2).Section4ComponentCaps
        Lambda Gamma := by
    intro vertex
    have bound := after vertex
    rw [section4WordAppendGraph_size, section4WordAppendGraph_rank] at bound
    exact bound
  exact ⟨section4ComponentCaps_of_insert _ Lambda Gamma _ _ inserted,
    section4ComponentCaps_gate_of_insert _ Lambda Gamma _ _ inserted⟩

/-- Removing any literal terminal suffix cannot violate either cap. -/
theorem section4Word_caps_of_append {N : ℕ}
    (word suffix : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (Lambda Gamma : ℕ)
    (bounded : (orderedPhysicalCollisionWordGraph (word ++ suffix)).Section4ComponentCaps
      Lambda Gamma) :
    (orderedPhysicalCollisionWordGraph word).Section4ComponentCaps Lambda Gamma := by
  revert bounded
  induction suffix using List.reverseRecOn with
  | nil =>
    intro bounded
    rw [List.append_nil] at bounded
    exact bounded
  | append_singleton suffix pair induction =>
    intro bounded
    have last : (orderedPhysicalCollisionWordGraph ((word ++ suffix) ++ [pair])).Section4ComponentCaps
        Lambda Gamma := by
      rw [List.append_assoc]
      exact bounded
    exact induction (section4Word_caps_before_and_gate (word ++ suffix) pair Lambda Gamma last).1

/-- Every actual prefix inherits the final word's component caps. The
length may exceed the word length, in which case take is the same word. -/
theorem section4Word_caps_take_of_caps {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (Lambda Gamma : ℕ)
    (bounded : (orderedPhysicalCollisionWordGraph word).Section4ComponentCaps Lambda Gamma)
    (length : ℕ) :
    (orderedPhysicalCollisionWordGraph (word.take length)).Section4ComponentCaps Lambda Gamma := by
  apply section4Word_caps_of_append (word.take length) (word.drop length) Lambda Gamma
  rw [List.take_append_drop]
  exact bounded

/-- For the next ORIGINAL event, only its including-event prefix cap is
needed to derive the gate on the excluding-event prefix. -/
theorem section4Word_event_enabled_of_postcaps {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (Lambda Gamma : ℕ) (index : Fin word.length)
    (bounded : (orderedPhysicalCollisionWordGraph (word.take (index.val + 1))).Section4ComponentCaps
      Lambda Gamma) :
    Section4UnlayeredGraphGate (orderedPhysicalCollisionWordGraph (word.take index.val))
      .particleLineCount Lambda Gamma (word.get index).1.1 (word.get index).1.2 := by
  have prefixEq : word.take (index.val + 1) = word.take index.val ++ [word.get index] :=
    List.take_succ_eq_append_getElem index.isLt
  rw [prefixEq] at bounded
  exact (section4Word_caps_before_and_gate (word.take index.val) (word.get index)
    Lambda Gamma bounded).2

/-- Final caps enable every listed event on its same original preceding
word. This does not assert physical admission for an arbitrary word. -/
theorem section4Word_events_enabled_of_caps {N : ℕ}
    (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    (Lambda Gamma : ℕ)
    (bounded : (orderedPhysicalCollisionWordGraph word).Section4ComponentCaps Lambda Gamma)
    (index : Fin word.length) :
    Section4UnlayeredGraphGate (orderedPhysicalCollisionWordGraph (word.take index.val))
      .particleLineCount Lambda Gamma (word.get index).1.1 (word.get index).1.2 :=
  section4Word_event_enabled_of_postcaps word Lambda Gamma index
    (section4Word_caps_take_of_caps word Lambda Gamma bounded (index.val + 1))

end
end Boltzmann.Molecule

namespace Boltzmann.HardSphere
open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal
noncomputable section

/-- The actual incoming graph at an event consists of precisely its earlier
original list positions; no event-index alignment is supplied. -/
theorem RegularTrajectoryOn.section4_strictHistory_at_event_eq_take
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

/-- Every actual pre-collision of the original E certificate before this
horizon passes the concrete causal T rule if its final actual word satisfies
the ORIGINAL particle and integer-rank caps. No AE claim is used. -/
theorem ExtendedDynamicsCertificate.section4_causal_enabled_of_final_caps
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (extended : ExtendedDynamicsCertificate epsilon initial)
    {horizon : ℝ≥0} (regular : RegularTrajectoryOn epsilon extended.trajectory horizon)
    (Lambda Gamma : ℕ)
    (bounded : (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section4ComponentCaps
      Lambda Gamma)
    (time : ℝ≥0) (before : time < horizon) (pair : DistinctParticlePair N)
    (pre : ParticlePairPrecollisionalAt epsilon extended.trajectory time pair) :
    section4CausalHistoryGoverning .particleLineCount Lambda Gamma time
      (extended.history time) pair = true := by
  have actual : ParticlePairCollisionAt epsilon extended.trajectory time pair :=
    (extended.pairCollision_iff time pair).mpr ⟨pre, rfl⟩
  rcases actual with ⟨first, second, normal, pairEq, collision⟩
  obtain ⟨index, timeEq⟩ := regular.exists_strictPastCollisionTime_iff.mpr
    ⟨⟨first, second, normal, collision⟩, before⟩
  subst time
  let earlier := regular.mono (regular.strictPastCollisionTime_spec index).2.le
  have canonicalPair : pair = distinctParticlePair
      (regular.strictPastCollisionOrderedPair index).1.1
      (regular.strictPastCollisionOrderedPair index).1.2
      (regular.strictPastCollisionOrderedPair index).2 := by
    apply Subtype.ext
    obtain ⟨canonicalNormal, canonicalCollision⟩ :=
      regular.strictPastCollisionOrderedPair_collision index
    exact pairEq.trans (Sym2.eq_iff.mpr (collision.eq_or_swap canonicalCollision))
  rw [canonicalPair]
  rw [section4CausalHistoryGoverning_eq_true_iff,
    section4CausalHistoryGate_iff_regular earlier .particleLineCount Lambda Gamma
      (extended.history (regular.strictPastCollisionTime index)) rfl,
    earlier.section4FiniteHistoryPairGate_mk]
  change Section4UnlayeredGraphGate
    (orderedPhysicalCollisionWordGraph earlier.strictPastCollisionOrderedPairs)
    .particleLineCount Lambda Gamma _ _
  rw [regular.section4_strictHistory_at_event_eq_take index]
  let wordIndex : Fin regular.strictPastCollisionOrderedPairs.length :=
    ⟨index.val, by rw [regular.strictPastCollisionOrderedPairs_length]; exact index.isLt⟩
  have gate := section4Word_events_enabled_of_caps regular.strictPastCollisionOrderedPairs
    Lambda Gamma bounded wordIndex
  have indexEq : Fin.cast regular.strictPastCollisionOrderedPairs_length wordIndex = index :=
    Fin.ext rfl
  rw [regular.strictPastCollisionOrderedPairs_get, indexEq] at gate
  exact gate

/-- Pointwise finite-history E/T equality THROUGH a cap-good original
horizon for the concrete causal rule. All actual intermediate trajectories
are determined; the final event's outgoing germ is deliberately not claimed.
This is the physical comparison needed by Proposition 4.7, not an inhabitant
of its legacy oracle-based source interface. -/
theorem ExtendedDynamicsCertificate.section4_prefixEquivalent_causal_of_final_caps
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (extended : ExtendedDynamicsCertificate epsilon initial)
    (Lambda Gamma : ℕ)
    (truncated : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
    (horizon : ℝ≥0)
    (regularE : RegularTrajectoryOn epsilon extended.trajectory horizon)
    (regularT : RegularTrajectoryOn epsilon truncated.trajectory horizon)
    (bounded : (orderedPhysicalCollisionWordGraph regularE.strictPastCollisionOrderedPairs).Section4ComponentCaps
      Lambda Gamma) :
    TrajectoryPrefixEquivalent horizon extended.trajectory truncated.trajectory := by
  apply extended.prefixEquivalent_of_finiteCollisions_of_sourcePrecollisionalAgreement
    truncated rfl horizon regularE.collisionTimesFinite regularT.collisionTimesFinite
  intro time before pair pre
  change true = section4CausalHistoryGoverning .particleLineCount Lambda Gamma
    time (extended.history time) pair
  exact (extended.section4_causal_enabled_of_final_caps
    regularE Lambda Gamma bounded time before pair pre).symm

/-- Every incoming query through the original cap-good horizon agrees
pointwise, with the same initial configuration and original physical labels. -/
theorem ExtendedDynamicsCertificate.section4_causal_eq_through_final_caps
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N}
    (extended : ExtendedDynamicsCertificate epsilon initial)
    (Lambda Gamma : ℕ)
    (truncated : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
    (horizon : ℝ≥0)
    (regularE : RegularTrajectoryOn epsilon extended.trajectory horizon)
    (regularT : RegularTrajectoryOn epsilon truncated.trajectory horizon)
    (bounded : (orderedPhysicalCollisionWordGraph regularE.strictPastCollisionOrderedPairs).Section4ComponentCaps
      Lambda Gamma)
    (query : ℝ≥0) (within : query ≤ horizon) :
    extended.trajectory query = truncated.trajectory query :=
  (trajectoryPrefixEquivalent_iff.mp
    (extended.section4_prefixEquivalent_causal_of_final_caps
      Lambda Gamma truncated horizon regularE regularT bounded)) query within

end
end Boltzmann.HardSphere
