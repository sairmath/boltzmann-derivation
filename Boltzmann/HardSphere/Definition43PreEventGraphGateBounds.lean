module

public import Boltzmann.HardSphere.Definition43PositiveCollisionGraphGate
public import Boltzmann.Combinatorics.MultigraphSameComponentInsertion
public import Boltzmann.Combinatorics.MultigraphDistinctComponentInsertion

/-!
# Insertion bounds from the existing gate on a specified pre-event graph

Locked source: arXiv:2408.07818v3, Definition 4.3, Remark 4.4,
Proposition 4.5(5) and Appendix A's proof item (4), printed pages 35
and 187. A supplied positive view, its ACTUAL prescribed reduction and
physical-label agreement give the original closed event graph G. Here G
is the graph BEFORE one additional insertion at the tested physical pair.

The existing gate on that view implies that the affected component of
G.insertEdge has rank at most Gamma. Both count readings are retained,
including the SAME-component INTEGER threshold Gamma - 1. For the
particle-line reading, the vertex bound also follows when the original
first component has the explicit prior size bound. The same-component
gate itself supplies no size test; the distinct branch supplies the sum.

No assertion identifies this specified pre-insertion graph with an
oracle-selected view at an actual collision. A semantic closed-history
witness might already include a terminal edge. No such edge is removed
here, and no reduction, oracle soundness, trajectory invariant or selected
flow is constructed. For the printed atom-count reading, the distinct
branch controls the OLD edge sum, while insertion adds one: no particle
bound or post-edge bound Lambda is claimed in that reading.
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

/-- A genuine original gate on the specified PRE-insertion event graph
controls the affected local rank after insertion, under either size reading. -/
theorem definition43OrderedClusterGate_positive_preEvent_insertEdge_rank_le
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N)
    (gate : Definition43OrderedClusterGate reading Lambda Gamma
      (.positiveLayers view) first second) :
    letI := reduction.collisionEventFintype
    let graph := @closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype
    ((graph.insertEdge first second).componentSubgraph
      ((graph.insertEdge first second).componentOf first)).circuitRank ≤ (Gamma : ℤ) := by
  letI := reduction.collisionEventFintype
  let graph := @closedCollisionEventGraph d N epsilon gamma terminal
    reduction.collisionEventFintype
  change ((graph.insertEdge first second).componentSubgraph
    ((graph.insertEdge first second).componentOf first)).circuitRank ≤ (Gamma : ℤ)
  have represented := (definition43OrderedClusterGate_positive_iff_eventGraph
    view reduction labels reading Lambda Gamma first second).mp gate
  rcases represented with ⟨same, rankBound⟩ | ⟨different, _sizeBound, rankBound⟩
  · have connected : graph.SameComponent first second :=
      (graph.componentOf_eq_iff first second).mp same
    have originalBound : (graph.componentSubgraph (graph.componentOf first)).circuitRank ≤
        (Gamma : ℤ) - 1 := rankBound
    rw [graph.circuitRank_componentSubgraph_insertEdge_of_sameComponent connected]
    omega
  · have separated : ¬ graph.SameComponent first second := by
      intro connected
      exact different ((graph.componentOf_eq_iff first second).mpr connected)
    rw [graph.circuitRank_componentSubgraph_insertEdge_of_not_sameComponent separated]
    exact rankBound

/-- Under the particle-line reading, the SAME branch inherits the
explicit old first-component size bound; the DISTINCT branch uses the
actual gate's sum bound. No hidden prior bound is inferred from rank. -/
theorem definition43OrderedClusterGate_positive_preEvent_insertEdge_vertexCard_le
    (Lambda Gamma : ℕ) (first second : Fin N)
    (prior : (Definition43CMoleculePrefixView.positiveLayers view).componentParticleLineNumber
      ((Definition43CMoleculePrefixView.positiveLayers view).componentOfParticle first) ≤ Lambda)
    (gate : Definition43OrderedClusterGate .particleLineCount Lambda Gamma
      (.positiveLayers view) first second) :
    letI := reduction.collisionEventFintype
    let graph := @closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype
    Fintype.card ((graph.insertEdge first second).ComponentVertex
      ((graph.insertEdge first second).componentOf first)) ≤ Lambda := by
  letI := reduction.collisionEventFintype
  let graph := @closedCollisionEventGraph d N epsilon gamma terminal
    reduction.collisionEventFintype
  change Fintype.card ((graph.insertEdge first second).ComponentVertex
    ((graph.insertEdge first second).componentOf first)) ≤ Lambda
  have represented := (definition43OrderedClusterGate_positive_iff_eventGraph
    view reduction labels .particleLineCount Lambda Gamma first second).mp gate
  rcases represented with ⟨same, _rankBound⟩ | ⟨different, sizeBound, _rankBound⟩
  · have connected : graph.SameComponent first second :=
      (graph.componentOf_eq_iff first second).mp same
    rw [graph.card_componentVertex_insertEdge_of_sameComponent connected]
    have firstReader := definition43Positive_componentParticleLineNumber_eq_eventGraphVertexCard
      view reduction labels first
    change (Definition43CMoleculePrefixView.positiveLayers view).componentParticleLineNumber
      ((Definition43CMoleculePrefixView.positiveLayers view).componentOfParticle first) =
        Fintype.card (graph.ComponentVertex (graph.componentOf first)) at firstReader
    rw [← firstReader]
    exact prior
  · have separated : ¬ graph.SameComponent first second := by
      intro connected
      exact different ((graph.componentOf_eq_iff first second).mpr connected)
    rw [graph.card_componentVertex_insertEdge_of_not_sameComponent separated]
    exact sizeBound

end

end Boltzmann.HardSphere
