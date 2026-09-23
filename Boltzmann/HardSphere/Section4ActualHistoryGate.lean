import Boltzmann.HardSphere.Definition43GraphIsoGate
import Boltzmann.HardSphere.RegularStrictCollisionEventEnumeration
import Boltzmann.HardSphere.ClosedStrictCollisionEventGraph
import Boltzmann.Combinatorics.EmptyMultigraphComponents
import Boltzmann.HardSphere.CanonicalCollisionWordGridHistoryWitness
import Boltzmann.HardSphere.CanonicalPositiveBandHistoryWitness

/-!
# A concrete causal Chapter 4 history gate and positive-query representation

Source: arXiv:2408.07818v3, Definitions 3.7--3.8, 3.15 and 4.3,
printed pages 27--30 and 35. The (4.2) decision only observes the actual
physical collision component, its two separately retained size readings,
and its integer circuit rank. Its incoming graph contains precisely the
strictly-past events, including repeated collisions as distinct edges.

The finite-graph/history construction is the minimal port of previously
audited Section15UnlayeredGraphGate / Section15FiniteHistoryGate /
Section15CausalHistoryGoverning. No Section4 cutting or error theorem is
imported. The final new positive-query construction gives an actual
one-layer reduction on the original closed history's incoming continuation
at every positive query, using query as an INTERNAL auxiliary width.
It compares its gate with the original-width positive-band construction.
This is NOT an identification of the one-layer carrier with Footnote 6's
original layer carrier, and does not inhabit the old all-time oracle.

Every use of finite history is explicit. The total guard returns false on
histories with no regular extension; neither that exceptional domain's
nullity nor all-time dynamical existence is inferred. No Proposition 4.7,
Definition 3.17 relative-submolecule, or equation (5.14) closure is claimed.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Combinatorics
noncomputable section

/-- Both literal branches of (4.2), with no layer or history oracle. -/
def Section4UnlayeredGraphGate {Vertex Edge : Type*}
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

theorem section4UnlayeredGraphGate_comm {Vertex Edge : Type*}
    [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Vertex) :
    Section4UnlayeredGraphGate graph reading Lambda Gamma first second ↔
      Section4UnlayeredGraphGate graph reading Lambda Gamma second first := by
  unfold Section4UnlayeredGraphGate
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
theorem section4UnlayeredGraphGate_iso_iff
    {Vertex Edge Vertex' Edge' : Type*}
    [Fintype Vertex] [Fintype Edge] [Fintype Vertex'] [Fintype Edge']
    {source : FiniteUndirectedMultigraph Vertex Edge}
    {target : FiniteUndirectedMultigraph Vertex' Edge'}
    (iso : FiniteUndirectedMultigraphIso source target)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Vertex) :
    Section4UnlayeredGraphGate source reading Lambda Gamma first second ↔
      Section4UnlayeredGraphGate target reading Lambda Gamma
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
    simp only [Section4UnlayeredGraphGate, ne_eq, owners, edges first, edges second,
      vertices first, vertices second, ranks first, ranks second]

/-- The initial finite graph has the expected genuinely decidable rule:
distinct isolated particles cost two particle lines, but zero old atoms.
This preserves rather than conceals the source notation discrepancy. -/
theorem section4UnlayeredGraphGate_empty_iff {Vertex Edge : Type*}
    [Fintype Vertex] [Fintype Edge] [IsEmpty Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Vertex) (different : first ≠ second) :
    Section4UnlayeredGraphGate graph reading Lambda Gamma first second ↔
      match reading with
      | .printedAtomCount => True
      | .particleLineCount => 2 ≤ Lambda := by
  cases reading <;>
    simp [Section4UnlayeredGraphGate, graph.componentOf_eq_iff_eq_of_isEmpty_edge,
      different, graph.card_componentVertex_of_isEmpty_edge,
      graph.circuitRank_componentSubgraph_of_isEmpty_edge]

end
end Boltzmann.HardSphere

namespace Boltzmann.HardSphere
open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal
noncomputable section

/-- The literal finite cap/rank decision on the original chronological
strict-past collision word. No reduction, layer count, or oracle is input. -/
def RegularTrajectoryOn.section4FiniteHistoryGate
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) : Prop :=
  Section4UnlayeredGraphGate
    (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs)
    reading Lambda Gamma first second

/-- The SAME incoming closed history fixes this gate. A terminal event
can differ between extensions and is not silently added to the pre-event graph. -/
theorem section4FiniteHistoryGate_history_iff
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N} {query : ℝ≥0}
    (firstRegular : RegularTrajectoryOn epsilon gamma query)
    (secondRegular : RegularTrajectoryOn epsilon delta query)
    (history : TrajectoryPrefixEquivalent query gamma delta)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    firstRegular.section4FiniteHistoryGate reading Lambda Gamma first second ↔
      secondRegular.section4FiniteHistoryGate reading Lambda Gamma first second := by
  letI := firstRegular.strictPastCollisionOccurrenceFintype
  letI := secondRegular.strictPastCollisionOccurrenceFintype
  let comparison := firstRegular.strictPastCollisionEventGraphIso.symm.trans
    ((history.strictCollisionEventGraphIso epsilon
      firstRegular.strictPastCollisionOccurrenceFintype
      secondRegular.strictPastCollisionOccurrenceFintype).trans
      secondRegular.strictPastCollisionEventGraphIso)
  exact section4UnlayeredGraphGate_iso_iff comparison reading Lambda Gamma first second

/-- At a genuine local positive reduction with no terminal collision,
the constructed unlayered history gate is EXACTLY the existing source rule. -/
theorem section4FiniteHistoryGate_iff_positive
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (noTerminal : ¬ CollisionAt epsilon gamma query)
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau query)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    regular.section4FiniteHistoryGate reading Lambda Gamma first second ↔
      Definition43OrderedClusterGate reading Lambda Gamma (.positiveLayers view) first second := by
  letI := reduction.collisionEventFintype
  letI := regular.strictPastCollisionOccurrenceFintype
  let comparison := (closedCollisionEventGraphIsoStrict_of_not_terminalCollision
    noTerminal reduction.collisionEventFintype regular.strictPastCollisionOccurrenceFintype).trans
    regular.strictPastCollisionEventGraphIso
  exact (definition43OrderedClusterGate_positive_iff_graph_of_eventGraphIso
    view reduction labels (inferInstance)
    (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs)
    comparison rfl reading Lambda Gamma first second).symm

/-- Correct layer annotations are irrelevant to the cap/rank gate on the
same physical history. Both actual local witnesses and their labels remain explicit. -/
theorem section4PositiveGate_independent_of_layers
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau₁ tau₂ query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (noTerminal : ¬ CollisionAt epsilon gamma query)
    (firstView secondView : Definition43PositiveCMoleculePrefixView N)
    (firstReduction : PrescribedTopologicalReduction firstView.data epsilon gamma tau₁ query)
    (secondReduction : PrescribedTopologicalReduction secondView.data epsilon gamma tau₂ query)
    (firstLabels : Definition43PositiveParticleLabelAgreement firstView firstReduction)
    (secondLabels : Definition43PositiveParticleLabelAgreement secondView secondReduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    Definition43OrderedClusterGate reading Lambda Gamma (.positiveLayers firstView) first second ↔
      Definition43OrderedClusterGate reading Lambda Gamma (.positiveLayers secondView) first second :=
  (section4FiniteHistoryGate_iff_positive regular noTerminal firstView firstReduction firstLabels
    reading Lambda Gamma first second).symm.trans
    (section4FiniteHistoryGate_iff_positive regular noTerminal secondView secondReduction secondLabels
      reading Lambda Gamma first second)

end
end Boltzmann.HardSphere

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The concrete finite-history decision on the ORIGINAL unordered pair. -/
def RegularTrajectoryOn.section4FiniteHistoryPairGate
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) : Prop :=
  Sym2.lift
    ⟨fun first second => regular.section4FiniteHistoryGate reading Lambda Gamma first second,
      fun first second => propext (section4UnlayeredGraphGate_comm _
        reading Lambda Gamma first second)⟩ pair.1

@[simp]
theorem RegularTrajectoryOn.section4FiniteHistoryPairGate_mk
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) (different : first ≠ second) :
    regular.section4FiniteHistoryPairGate reading Lambda Gamma
        (distinctParticlePair first second different) ↔
      regular.section4FiniteHistoryGate reading Lambda Gamma first second :=
  Iff.rfl

/-- Different future extensions of the same CLOSED history give the same
unordered decision, even when their terminal outgoing germs differ. -/
theorem section4FiniteHistoryPairGate_history_iff
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N} {query : ℝ≥0}
    (firstRegular : RegularTrajectoryOn epsilon gamma query)
    (secondRegular : RegularTrajectoryOn epsilon delta query)
    (history : TrajectoryPrefixEquivalent query gamma delta)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    firstRegular.section4FiniteHistoryPairGate reading Lambda Gamma pair ↔
      secondRegular.section4FiniteHistoryPairGate reading Lambda Gamma pair := by
  unfold RegularTrajectoryOn.section4FiniteHistoryPairGate
  rcases pair with ⟨pair, _different⟩
  dsimp only
  refine Sym2.inductionOn pair ?_
  intro first second
  exact section4FiniteHistoryGate_history_iff firstRegular secondRegular history
    reading Lambda Gamma first second

/-- Existence is over extensions of precisely the supplied history, not
over unrelated trajectories or arbitrary graph presentations. -/
def Section4CausalHistoryGate {d N : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (history : AdmissibleHistory d N epsilon query)
    (pair : DistinctParticlePair N) : Prop :=
  ∃ gamma : RawTrajectory d N, ∃ regular : RegularTrajectoryOn epsilon gamma query,
    restrictTrajectory gamma query = history.1 ∧
      regular.section4FiniteHistoryPairGate reading Lambda Gamma pair

/-- Every genuine regular extension computes the same guard, without
assuming a canonical extension or a global trajectory realization. -/
theorem section4CausalHistoryGate_iff_regular
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (history : AdmissibleHistory d N epsilon query)
    (same : restrictTrajectory gamma query = history.1)
    (pair : DistinctParticlePair N) :
    Section4CausalHistoryGate reading Lambda Gamma history pair ↔
      regular.section4FiniteHistoryPairGate reading Lambda Gamma pair := by
  constructor
  · rintro ⟨delta, otherRegular, otherSame, gate⟩
    exact (section4FiniteHistoryPairGate_history_iff otherRegular regular
      (otherSame.trans same.symm) reading Lambda Gamma pair).mp gate
  · exact fun gate => ⟨gamma, regular, same, gate⟩

/-- A total causal Boolean property on the existing Definition-3.15
carrier. The nonregular-extension fallback is `false`, not an axiom. -/
def section4CausalHistoryGoverning {d N : ℕ} {epsilon : ℝ}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ) :
    ModifiedGoverningProperty d N epsilon :=
  fun _query history pair => by
    classical
    exact decide (Section4CausalHistoryGate reading Lambda Gamma history pair)

@[simp]
theorem section4CausalHistoryGoverning_eq_true_iff
    {d N : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (history : AdmissibleHistory d N epsilon query) (pair : DistinctParticlePair N) :
    section4CausalHistoryGoverning reading Lambda Gamma query history pair = true ↔
      Section4CausalHistoryGate reading Lambda Gamma history pair := by
  classical
  simp [section4CausalHistoryGoverning]

/-- Exact agreement for EVERY actual regular history, not merely AE and
not just for the extension selected inside the existential definition. -/
theorem section4CausalHistoryGoverning_actual_iff
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    section4CausalHistoryGoverning reading Lambda Gamma query
        (admissibleHistoryOfTrajectory gamma regular.admissible query) pair = true ↔
      regular.section4FiniteHistoryPairGate reading Lambda Gamma pair := by
  rw [section4CausalHistoryGoverning_eq_true_iff]
  exact section4CausalHistoryGate_iff_regular regular reading Lambda Gamma _ rfl pair

/-- The fallback domain is explicit. No assertion of its emptiness or
nullness is made, and bare admissibility is not upgraded to regularity. -/
theorem section4CausalHistoryGoverning_false_of_no_regular_extension
    {d N : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (history : AdmissibleHistory d N epsilon query) (pair : DistinctParticlePair N)
    (noExtension : ¬ ∃ gamma : RawTrajectory d N,
      RegularTrajectoryOn epsilon gamma query ∧ restrictTrajectory gamma query = history.1) :
    section4CausalHistoryGoverning reading Lambda Gamma query history pair = false := by
  classical
  have noGate : ¬ Section4CausalHistoryGate reading Lambda Gamma history pair := by
    rintro ⟨gamma, regular, same, _gate⟩
    exact noExtension ⟨gamma, regular, same⟩
  simp [section4CausalHistoryGoverning, noGate]

/-- A true positive local witness computes the original unordered (4.2)
decision. Terminal collisions remain explicitly excluded in this bridge. -/
theorem section4FiniteHistoryPairGate_iff_positive
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (noTerminal : ¬ CollisionAt epsilon gamma query)
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau query)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    regular.section4FiniteHistoryPairGate reading Lambda Gamma pair ↔
      Definition43ClusterGate reading Lambda Gamma (.positiveLayers view) pair := by
  unfold RegularTrajectoryOn.section4FiniteHistoryPairGate Definition43ClusterGate
  rcases pair with ⟨pair, _different⟩
  dsimp only
  refine Sym2.inductionOn pair ?_
  intro first second
  exact section4FiniteHistoryGate_iff_positive regular noTerminal view reduction labels
    reading Lambda Gamma first second

/-- The constructed TOTAL guard agrees with the original positive local
source gate whenever the genuine reduction and no-terminal condition hold. -/
theorem section4CausalHistoryGoverning_positive_iff
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (noTerminal : ¬ CollisionAt epsilon gamma query)
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau query)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    section4CausalHistoryGoverning reading Lambda Gamma query
        (admissibleHistoryOfTrajectory gamma regular.admissible query) pair = true ↔
      Definition43ClusterGate reading Lambda Gamma (.positiveLayers view) pair :=
  (section4CausalHistoryGoverning_actual_iff regular reading Lambda Gamma pair).trans
    (section4FiniteHistoryPairGate_iff_positive regular noTerminal view reduction labels
      reading Lambda Gamma pair)

/-- At time zero there are no strictly-past events, even if a chosen
extension has an outgoing collision germ at zero. -/
theorem section4FiniteHistoryGate_zero_iff
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (regular : RegularTrajectoryOn epsilon gamma 0)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) (different : first ≠ second) :
    regular.section4FiniteHistoryGate reading Lambda Gamma first second ↔
      match reading with
      | .printedAtomCount => True
      | .particleLineCount => 2 ≤ Lambda := by
  have lengthZero : regular.strictPastCollisionOrderedPairs.length = 0 := by
    rw [regular.strictPastCollisionOrderedPairs_length]
    simp [RegularTrajectoryOn.strictPastCollisionCount,
      RegularTrajectoryOn.strictPastCollisionTimeFinset]
  letI : IsEmpty (Fin regular.strictPastCollisionOrderedPairs.length) :=
    ⟨fun index => by have bound := index.isLt; omega⟩
  exact section4UnlayeredGraphGate_empty_iff
    (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs)
    reading Lambda Gamma first second different

/-- EVERY admissible time-zero history has the exact empty-past rule.
Only this zero horizon is made regular from bare admissibility: its closed
collision set is contained in the singleton `{0}`. -/
theorem section4CausalHistoryGoverning_zero_iff
    {d N : ℕ} {epsilon : ℝ}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (history : AdmissibleHistory d N epsilon 0)
    (first second : Fin N) (different : first ≠ second) :
    section4CausalHistoryGoverning reading Lambda Gamma 0 history
        (distinctParticlePair first second different) = true ↔
      match reading with
      | .printedAtomCount => True
      | .particleLineCount => 2 ≤ Lambda := by
  rcases history.2 with ⟨gamma, admissible, same⟩
  have regular : RegularTrajectoryOn epsilon gamma 0 := by
    refine ⟨admissible, (Set.finite_singleton (0 : ℝ≥0)).subset ?_⟩
    intro time member
    exact Set.mem_singleton_iff.mpr (le_antisymm member.2 zero_le)
  rw [section4CausalHistoryGoverning_eq_true_iff,
    section4CausalHistoryGate_iff_regular regular reading Lambda Gamma history same,
    regular.section4FiniteHistoryPairGate_mk]
  exact section4FiniteHistoryGate_zero_iff regular reading Lambda Gamma first second different

end
end Boltzmann.HardSphere

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (queryPositive : 0 < query)

/-- An actual one-layer C-molecule of this incoming history, at EVERY
positive query. Its auxiliary width is query, not the paper's fixed tau. -/
def section4OneLayerIncomingView : Definition43PositiveCMoleculePrefixView N :=
  certificate.strictPastCollisionWordGridView regular 1 (by omega)
    ⟨query, queryPositive⟩ (by simp)

/-- The full genuine prescribed reduction retains the same physical
particles, events and incoming continuation. No selected oracle is used. -/
def section4OneLayerIncomingReduction :
    PrescribedTopologicalReduction
      (certificate.section4OneLayerIncomingView regular queryPositive).data epsilon
      (historyFreeContinuation (restrictTrajectory certificate.trajectory query))
      query query :=
  certificate.strictPastCollisionWordGridReduction regular 1 (by omega)
    ⟨query, queryPositive⟩ (by simp)

/-- This original semantic witness uses the internally chosen width query.
It is not a Footnote-6 witness at a different, externally fixed tau. -/
def section4OneLayerIncomingHistoryWitness :
    Definition43HistoryReductionWitness (tau := query) (certificate.history query)
      (.positiveLayers (certificate.section4OneLayerIncomingView regular queryPositive)) :=
  certificate.strictPastCollisionWordGridHistoryWitness regular 1 (by omega)
    ⟨query, queryPositive⟩ (by simp)

/-- The (4.2) gate of the constructed one-layer witness is the exact
strict-past physical collision graph decision, even at a terminal collision. -/
theorem section4OneLayerIncomingGate_iff
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    Definition43OrderedClusterGate reading Lambda Gamma
        (.positiveLayers (certificate.section4OneLayerIncomingView regular queryPositive))
        first second ↔
      regular.section4FiniteHistoryGate reading Lambda Gamma first second :=
  certificate.definition43OrderedClusterGate_strictPastCollisionWordGridView_iff
    regular 1 (by omega) ⟨query, queryPositive⟩ (by simp)
    reading Lambda Gamma first second

/-- Wherever the ORIGINAL fixed width has a positive printed band, the
auxiliary one-layer carrier gives precisely the same (4.2) decision.
No equality of the differently layered molecule data is asserted. -/
theorem section4OneLayerIncomingGate_iff_positiveBand
    (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
    (band : InPrescribedLayerBand ell tau.1 query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    Definition43OrderedClusterGate reading Lambda Gamma
        (.positiveLayers (certificate.section4OneLayerIncomingView regular queryPositive))
        first second ↔
      Definition43OrderedClusterGate reading Lambda Gamma
        (.positiveLayers (certificate.strictPastCollisionWordPositiveBandView
          regular ell ellPositive tau band)) first second :=
  (certificate.section4OneLayerIncomingGate_iff regular queryPositive
    reading Lambda Gamma first second).trans
      (certificate.definition43OrderedClusterGate_strictPastCollisionWordPositiveBandView_iff
        regular ell ellPositive tau band reading Lambda Gamma first second).symm

/-- The concrete total causal guard reads the genuinely constructed
one-layer reduction at every positive query; no reduction-existence premise
or terminal noncollision assumption remains. -/
theorem section4CausalHistoryGoverning_iff_oneLayerIncomingGate
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    section4CausalHistoryGoverning reading Lambda Gamma query
        (certificate.history query) pair = true ↔
      Definition43ClusterGate reading Lambda Gamma
        (.positiveLayers (certificate.section4OneLayerIncomingView regular queryPositive)) pair := by
  rw [section4CausalHistoryGoverning_eq_true_iff,
    section4CausalHistoryGate_iff_regular regular reading Lambda Gamma
      (certificate.history query) rfl]
  unfold RegularTrajectoryOn.section4FiniteHistoryPairGate Definition43ClusterGate
  rcases pair with ⟨pair, _different⟩
  dsimp only
  refine Sym2.inductionOn pair ?_
  intro first second
  exact (certificate.section4OneLayerIncomingGate_iff regular queryPositive
    reading Lambda Gamma first second).symm

/-- A direct bridge from the SAME concrete causal rule to the original
fixed-width positive-band witness. Both actual terminal germs are allowed. -/
theorem section4CausalHistoryGoverning_iff_positiveBandGate
    (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
    (band : InPrescribedLayerBand ell tau.1 query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    section4CausalHistoryGoverning reading Lambda Gamma query
        (certificate.history query) pair = true ↔
      Definition43ClusterGate reading Lambda Gamma
        (.positiveLayers (certificate.strictPastCollisionWordPositiveBandView
          regular ell ellPositive tau band)) pair := by
  have oneLe : (1 : ℝ≥0) ≤ (ell : ℝ≥0) := by exact_mod_cast ellPositive
  have widthLe : tau.1 ≤ (ell : ℝ≥0) * tau.1 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right oneLe (show 0 ≤ tau.1 from zero_le)
  have queryPositive : 0 < query := tau.2.trans_le (widthLe.trans band.1)
  rw [certificate.section4CausalHistoryGoverning_iff_oneLayerIncomingGate
    regular queryPositive reading Lambda Gamma pair]
  unfold Definition43ClusterGate
  rcases pair with ⟨pair, _different⟩
  dsimp only
  refine Sym2.inductionOn pair ?_
  intro first second
  exact certificate.section4OneLayerIncomingGate_iff_positiveBand
    regular queryPositive ell ellPositive tau band reading Lambda Gamma first second

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
