module

public import Boltzmann.HardSphere.Definition43PositiveCollisionGraphGate
public import Boltzmann.Combinatorics.EmptyMultigraphComponents
public import Boltzmann.HardSphere.ClosedHistoryCollisionEventGraph

/-!
# The original Definition 4.3 gate when the actual event carrier is empty

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Definition 3.17
with Footnote 6 and Definition 4.3, printed pages 27--30 and 35.

An actual positive reduction with NO closed-window collision occurrences
has the same existing gate as the zero-layer view. This follows from the
actual physical event graph: components are individual particles, each
has zero event edges, one physical vertex and integer rank zero. Both
source-supported size readings are kept distinct.

A zero-layer reduction of another extension of the SAME closed history
transfers its empty event carrier only after the positive extension's
terminal collision is explicitly excluded. The zero extension's own
terminal exclusion is derived from its actual empty event certificate.
This does not identify molecule data, layer indices or constructors,
construct any reduction, or assert all-times/AE-measurability facts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

/-- No actual closed collision events makes a positive candidate's
original ordered gate agree with the original zero-layer gate.
No additional nonempty-particle or positivity premise is introduced. -/
theorem definition43OrderedClusterGate_positive_iff_zeroLayer_of_noCollisionOccurrence
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (emptyEvents : IsEmpty (CollisionOccurrenceOn epsilon gamma terminal))
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    Definition43OrderedClusterGate reading Lambda Gamma (.positiveLayers view) first second ↔
      Definition43OrderedClusterGate reading Lambda Gamma .zeroLayer first second := by
  letI := reduction.collisionEventFintype
  letI := emptyEvents
  have graphGate := definition43OrderedClusterGate_positive_iff_eventGraph
    view reduction labels reading Lambda Gamma first second
  dsimp only at graphGate
  rw [graphGate]
  cases reading <;>
    simp only [FiniteUndirectedMultigraph.componentOf_eq_iff_eq_of_isEmpty_edge,
      FiniteUndirectedMultigraph.card_componentEdge_of_isEmpty_edge,
      FiniteUndirectedMultigraph.card_componentVertex_of_isEmpty_edge,
      FiniteUndirectedMultigraph.circuitRank_componentSubgraph_of_isEmpty_edge,
      Definition43OrderedClusterGate, definition43ClusterSize, ne_eq,
      Definition43CMoleculePrefixView.componentOfParticle,
      Definition43CMoleculePrefixView.componentAtomNumber,
      Definition43CMoleculePrefixView.componentParticleLineNumber,
      Definition43CMoleculePrefixView.componentRecollisionNumber,
      Definition43SameComponentRecollisionThreshold,
      Definition43DistinctComponentRecollisionThreshold] <;> rfl

/-- Mixed zero/positive history comparison uses genuine event emptiness.
The positive trajectory's terminal exclusion is retained explicitly; the
zero trajectory's exclusion follows from its stored closed-event certificate. -/
theorem definition43OrderedClusterGate_positive_iff_zeroLayer_of_zeroHistory
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N}
    {tau terminal : ℝ≥0}
    (zeroReduction : ZeroLayerPrescribedTopologicalReduction epsilon gamma tau terminal)
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon delta tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (noPositiveTerminal : ¬ CollisionAt epsilon delta terminal)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    Definition43OrderedClusterGate reading Lambda Gamma (.positiveLayers view) first second ↔
      Definition43OrderedClusterGate reading Lambda Gamma .zeroLayer first second := by
  have noZeroTerminal : ¬ CollisionAt epsilon gamma terminal := by
    intro collision
    exact zeroReduction.not_collisionOccurrence
      ⟨terminal, ⟨zero_le, le_rfl⟩, collision⟩
  let comparison := history.closedCollisionOccurrenceEquiv_of_not_terminalCollision
    epsilon noZeroTerminal noPositiveTerminal
  have emptyEvents : IsEmpty (CollisionOccurrenceOn epsilon delta terminal) :=
    ⟨fun event => zeroReduction.not_collisionOccurrence (comparison.symm event)⟩
  exact definition43OrderedClusterGate_positive_iff_zeroLayer_of_noCollisionOccurrence
    view reduction labels emptyEvents reading Lambda Gamma first second

end

end Boltzmann.HardSphere
