module

public import Boltzmann.HardSphere.Definition43PreEventGraphGateBounds
public import Boltzmann.Combinatorics.MultigraphUnaffectedComponentInsertion

/-!
# All-component bounds after one gated insertion on a specified pre-event graph

Locked source: arXiv:2408.07818v3, Definitions 3.13 and 4.3,
Remark 4.4, Proposition 4.5(5), and Appendix A's proof item (4),
printed pages 25--29, 35 and 187. The graph is the actual CLOSED event
graph of the supplied positive view and its prescribed reduction,
used here as the specified graph BEFORE one additional edge insertion.

The original gate bounds the affected component. Every other component
is identified with its original component by the proved literal-carrier
isomorphism and inherits its EXPLICIT original bound. Rank works for both
size readings. Vertex count uses only the particle-line reading, and its
same-component branch retains the indispensable prior size bound.

The conclusions quantify over every original physical vertex, with no
new particle alignment. They are one-step graph bounds, not an asserted
trajectory invariant or an identification of an arbitrary oracle's
closed terminal graph with this pre-insertion graph. No new gate is defined.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
  {tau terminal : ℝ≥0}
  (view : Definition43PositiveCMoleculePrefixView N)
  (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
  (labels : Definition43PositiveParticleLabelAgreement view reduction)

include labels

/-- Under either original size reading, a gate plus the explicit rank
bound on every original component yields that bound on every inserted component. -/
theorem definition43OrderedClusterGate_positive_preEvent_insertEdge_allRanks_le
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N)
    (prior : ∀ particle : Fin N,
      (Definition43CMoleculePrefixView.positiveLayers view).componentRecollisionNumber
        ((Definition43CMoleculePrefixView.positiveLayers view).componentOfParticle particle) ≤
          (Gamma : ℤ))
    (gate : Definition43OrderedClusterGate reading Lambda Gamma
      (.positiveLayers view) first second) :
    letI := reduction.collisionEventFintype
    let graph := @closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype
    ∀ vertex : Fin N,
      ((graph.insertEdge first second).componentSubgraph
        ((graph.insertEdge first second).componentOf vertex)).circuitRank ≤ (Gamma : ℤ) := by
  classical
  letI := reduction.collisionEventFintype
  let graph := @closedCollisionEventGraph d N epsilon gamma terminal
    reduction.collisionEventFintype
  change ∀ vertex : Fin N, ((graph.insertEdge first second).componentSubgraph
    ((graph.insertEdge first second).componentOf vertex)).circuitRank ≤ (Gamma : ℤ)
  intro vertex
  by_cases affected : (graph.insertEdge first second).componentOf vertex =
      (graph.insertEdge first second).componentOf first
  · rw [affected]
    exact definition43OrderedClusterGate_positive_preEvent_insertEdge_rank_le
      view reduction labels reading Lambda Gamma first second gate
  · have awayFirst : graph.componentOf vertex ≠ graph.componentOf first := by
      intro equal
      exact affected ((graph.componentOf_insertEdge_eq_first_iff first second vertex).mpr
        (Or.inl equal))
    have awaySecond : graph.componentOf vertex ≠ graph.componentOf second := by
      intro equal
      exact affected ((graph.componentOf_insertEdge_eq_first_iff first second vertex).mpr
        (Or.inr equal))
    rw [graph.circuitRank_componentSubgraph_insertEdge_of_unaffected awayFirst awaySecond]
    have reader := definition43Positive_componentRecollisionNumber_eq_eventGraphRank
      view reduction labels vertex
    change (Definition43CMoleculePrefixView.positiveLayers view).componentRecollisionNumber
      ((Definition43CMoleculePrefixView.positiveLayers view).componentOfParticle vertex) =
        (graph.componentSubgraph (graph.componentOf vertex)).circuitRank at reader
    rw [← reader]
    exact prior vertex

/-- For the particle-line reading, the original all-component size bound
and the original gate control every component after insertion. The gate's
same-component branch is not silently treated as a size test. -/
theorem definition43OrderedClusterGate_positive_preEvent_insertEdge_allVertexCards_le
    (Lambda Gamma : ℕ) (first second : Fin N)
    (prior : ∀ particle : Fin N,
      (Definition43CMoleculePrefixView.positiveLayers view).componentParticleLineNumber
        ((Definition43CMoleculePrefixView.positiveLayers view).componentOfParticle particle) ≤ Lambda)
    (gate : Definition43OrderedClusterGate .particleLineCount Lambda Gamma
      (.positiveLayers view) first second) :
    letI := reduction.collisionEventFintype
    let graph := @closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype
    ∀ vertex : Fin N,
      Fintype.card ((graph.insertEdge first second).ComponentVertex
        ((graph.insertEdge first second).componentOf vertex)) ≤ Lambda := by
  classical
  letI := reduction.collisionEventFintype
  let graph := @closedCollisionEventGraph d N epsilon gamma terminal
    reduction.collisionEventFintype
  change ∀ vertex : Fin N, Fintype.card ((graph.insertEdge first second).ComponentVertex
    ((graph.insertEdge first second).componentOf vertex)) ≤ Lambda
  intro vertex
  by_cases affected : (graph.insertEdge first second).componentOf vertex =
      (graph.insertEdge first second).componentOf first
  · rw [affected]
    exact definition43OrderedClusterGate_positive_preEvent_insertEdge_vertexCard_le
      view reduction labels Lambda Gamma first second (prior first) gate
  · have awayFirst : graph.componentOf vertex ≠ graph.componentOf first := by
      intro equal
      exact affected ((graph.componentOf_insertEdge_eq_first_iff first second vertex).mpr
        (Or.inl equal))
    have awaySecond : graph.componentOf vertex ≠ graph.componentOf second := by
      intro equal
      exact affected ((graph.componentOf_insertEdge_eq_first_iff first second vertex).mpr
        (Or.inr equal))
    rw [graph.card_componentVertex_insertEdge_of_unaffected awayFirst awaySecond]
    have reader := definition43Positive_componentParticleLineNumber_eq_eventGraphVertexCard
      view reduction labels vertex
    change (Definition43CMoleculePrefixView.positiveLayers view).componentParticleLineNumber
      ((Definition43CMoleculePrefixView.positiveLayers view).componentOfParticle vertex) =
        Fintype.card (graph.ComponentVertex (graph.componentOf vertex)) at reader
    rw [← reader]
    exact prior vertex

end

end Boltzmann.HardSphere
