module

public import Boltzmann.HardSphere.Definition43PreEventGraphGateBounds
public import Boltzmann.HardSphere.ClosedCollisionFreeContinuationGraph
public import Boltzmann.Combinatorics.MultigraphIsoComponentSubgraphs

/-!
# Actual terminal-component bounds from a supplied incoming-continuation gate

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
Definition 4.3, Proposition 4.5(5) and Appendix A's proof item (4), printed
pages 27--30, 35 and 187. The original trajectory is actually certified,
and the displayed pair actually collides at the terminal time.

Supply actual positive reductions, with their physical-label agreements,
of BOTH the original trajectory and its literal incoming free continuation.
The constructed event-graph isomorphism identifies the original CLOSED
graph with the continuation's CLOSED graph plus that actual terminal edge.
It fixes every physical particle. Local rank and vertex counts therefore
transport through genuine component carrier maps, not aggregate counts.

If the ORIGINAL gate of the supplied continuation view accepts the pair,
the original post-event component has rank at most Gamma under either size
reading. For the particle-line reading it has size at most Lambda when the
pre-view's first component satisfies the explicit prior size bound.

These are conditional bounds on actual supplied reductions. The selected
governing oracle is NOT identified with the continuation view. Neither
reduction is constructed; no source-converse, measurable selection or full
trajectory cluster invariant is asserted. The original terminal edge is
retained, and the post-event trajectory value itself remains incoming.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ}
  {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
  {preTau postTau terminal : ℝ≥0} {first second : Fin N} {normal : Velocity d}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (preView postView : Definition43PositiveCMoleculePrefixView N)
  (preReduction : PrescribedTopologicalReduction preView.data epsilon
    (historyFreeContinuation (restrictTrajectory certificate.trajectory terminal)) preTau terminal)
  (postReduction : PrescribedTopologicalReduction postView.data epsilon
    certificate.trajectory postTau terminal)
  (preLabels : Definition43PositiveParticleLabelAgreement preView preReduction)
  (postLabels : Definition43PositiveParticleLabelAgreement postView postReduction)
  (collision : CollisionAtPair epsilon certificate.trajectory terminal first second normal)

include certificate preReduction postReduction preLabels postLabels collision

/-- The actual post-event molecule component inherits the proved local
rank bound from the ORIGINAL supplied continuation-view gate. Both count
readings retain precisely the original integer thresholds. -/
theorem definition43Positive_actualTerminal_componentRecollisionNumber_le_of_freeContinuationGate
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (gate : Definition43OrderedClusterGate reading Lambda Gamma
      (.positiveLayers preView) first second) :
    (Definition43CMoleculePrefixView.positiveLayers postView).componentRecollisionNumber
      ((Definition43CMoleculePrefixView.positiveLayers postView).componentOfParticle first) ≤
        (Gamma : ℤ) := by
  letI := postReduction.collisionEventFintype
  letI := preReduction.collisionEventFintype
  let postGraph := @closedCollisionEventGraph d N epsilon certificate.trajectory terminal
    postReduction.collisionEventFintype
  let preGraph := @closedCollisionEventGraph d N epsilon
    (historyFreeContinuation (restrictTrajectory certificate.trajectory terminal)) terminal
    preReduction.collisionEventFintype
  let comparison := closedCollisionEventGraphIsoInsertFreeContinuation
    certificate.admissible collision postReduction.collisionEventFintype
    preReduction.collisionEventFintype
  have fixed : comparison.vertexEquiv = Equiv.refl (Fin N) :=
    closedCollisionEventGraphIsoInsertFreeContinuation_vertexEquiv
      certificate.admissible collision postReduction.collisionEventFintype
      preReduction.collisionEventFintype
  have owner : comparison.componentEquiv (postGraph.componentOf first) =
      (preGraph.insertEdge first second).componentOf first := by
    rw [comparison.componentEquiv_componentOf, fixed]
    rfl
  have ranks := comparison.componentSubgraph_circuitRank_eq (postGraph.componentOf first)
  rw [owner] at ranks
  have actualReader := definition43Positive_componentRecollisionNumber_eq_eventGraphRank
    postView postReduction postLabels first
  have insertedBound := definition43OrderedClusterGate_positive_preEvent_insertEdge_rank_le
    preView preReduction preLabels reading Lambda Gamma first second gate
  calc
    (Definition43CMoleculePrefixView.positiveLayers postView).componentRecollisionNumber
        ((Definition43CMoleculePrefixView.positiveLayers postView).componentOfParticle first) =
        (postGraph.componentSubgraph (postGraph.componentOf first)).circuitRank := actualReader
    _ = ((preGraph.insertEdge first second).componentSubgraph
        ((preGraph.insertEdge first second).componentOf first)).circuitRank := ranks
    _ ≤ (Gamma : ℤ) := insertedBound

/-- With the particle-line reading and an explicit prior first-component
bound, the actual post-event molecule component has at most Lambda lines.
No size bound is inferred from the same-component gate or from rank. -/
theorem definition43Positive_actualTerminal_componentParticleLineNumber_le_of_freeContinuationGate
    (Lambda Gamma : ℕ)
    (prior : (Definition43CMoleculePrefixView.positiveLayers preView).componentParticleLineNumber
      ((Definition43CMoleculePrefixView.positiveLayers preView).componentOfParticle first) ≤ Lambda)
    (gate : Definition43OrderedClusterGate .particleLineCount Lambda Gamma
      (.positiveLayers preView) first second) :
    (Definition43CMoleculePrefixView.positiveLayers postView).componentParticleLineNumber
      ((Definition43CMoleculePrefixView.positiveLayers postView).componentOfParticle first) ≤ Lambda := by
  letI := postReduction.collisionEventFintype
  letI := preReduction.collisionEventFintype
  let postGraph := @closedCollisionEventGraph d N epsilon certificate.trajectory terminal
    postReduction.collisionEventFintype
  let preGraph := @closedCollisionEventGraph d N epsilon
    (historyFreeContinuation (restrictTrajectory certificate.trajectory terminal)) terminal
    preReduction.collisionEventFintype
  let comparison := closedCollisionEventGraphIsoInsertFreeContinuation
    certificate.admissible collision postReduction.collisionEventFintype
    preReduction.collisionEventFintype
  have fixed : comparison.vertexEquiv = Equiv.refl (Fin N) :=
    closedCollisionEventGraphIsoInsertFreeContinuation_vertexEquiv
      certificate.admissible collision postReduction.collisionEventFintype
      preReduction.collisionEventFintype
  have owner : comparison.componentEquiv (postGraph.componentOf first) =
      (preGraph.insertEdge first second).componentOf first := by
    rw [comparison.componentEquiv_componentOf, fixed]
    rfl
  have cards := Fintype.card_congr
    (comparison.componentSubgraphVertexEquiv (postGraph.componentOf first))
  rw [owner] at cards
  have actualReader := definition43Positive_componentParticleLineNumber_eq_eventGraphVertexCard
    postView postReduction postLabels first
  have insertedBound := definition43OrderedClusterGate_positive_preEvent_insertEdge_vertexCard_le
    preView preReduction preLabels Lambda Gamma first second prior gate
  calc
    (Definition43CMoleculePrefixView.positiveLayers postView).componentParticleLineNumber
        ((Definition43CMoleculePrefixView.positiveLayers postView).componentOfParticle first) =
        Fintype.card (postGraph.ComponentVertex (postGraph.componentOf first)) := actualReader
    _ = Fintype.card ((preGraph.insertEdge first second).ComponentVertex
        ((preGraph.insertEdge first second).componentOf first)) := cards
    _ ≤ Lambda := insertedBound

end

end Boltzmann.HardSphere
