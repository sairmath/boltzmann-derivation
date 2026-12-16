module

public import Boltzmann.HardSphere.Definition43GraphIsoGate
public import Boltzmann.Combinatorics.MultigraphIsoInsertEdge
public import Boltzmann.HardSphere.ClosedStrictCollisionEventGraph
public import Boltzmann.HardSphere.CanonicalPhysicalCollisionWord

/-!
# The original positive gate with its actual terminal edge retained

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, 3.15--3.17
including Footnote 6, Definition 4.3 and Appendix A, printed pages
27--30, 35 and 186--188.

For a genuine terminal collision of the SAME certified trajectory, the
actual CLOSED event graph is the graph of the SAME realized strictly-past
canonical word with exactly that terminal pair inserted as a new edge.
Every strict event retains its original index under some; none represents
the actual terminal occurrence. Every physical vertex stays fixed.

This is an exact representation of the EXISTING gate, with BOTH count
readings and original integer thresholds. The terminal event is retained,
not executed when reading the incoming query value and not deleted from
the closed graph. No equality with the pre-terminal gate is asserted.
There is no collision or AE substitution, oracle soundness, candidate
existence, governing-source converse or selected-map measurability claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    {initial : Configuration d M.lineCount} {tau query : ℝ≥0}
    {eventFirst eventSecond : Fin M.lineCount} {normal : Velocity d}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (labels : NormalizedLineLabeling M)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (view : Definition43PositiveCMoleculePrefixView M.lineCount)
    (reduction : PrescribedTopologicalReduction view.data epsilon
      certificate.trajectory tau query)
    (collision : CollisionAtPair epsilon certificate.trajectory query eventFirst eventSecond normal)

/-- Retain the genuine terminal event as a new edge next to THIS realized
canonical strict word. The source finite instance belongs to the SAME
actual prescribed reduction. No additional graph alignment is assumed. -/
def closedCollisionEventGraphIsoCanonicalWord_of_terminalCollision :
    @FiniteUndirectedMultigraphIso
      (Fin M.lineCount) (CollisionOccurrenceOn epsilon certificate.trajectory query)
      (Fin M.lineCount)
      (Option (Fin (regular.strictPastCanonicalCollisionPhysicalWord labels).length))
      (inferInstance) reduction.collisionEventFintype
      (inferInstance) (inferInstance)
      (@closedCollisionEventGraph d M.lineCount epsilon certificate.trajectory query
        reduction.collisionEventFintype)
      ((orderedPhysicalCollisionWordGraph
        (regular.strictPastCanonicalCollisionPhysicalWord labels)).insertEdge
          eventFirst eventSecond) := by
  letI := reduction.collisionEventFintype
  letI := regular.strictPastCollisionOccurrenceFintype
  exact (closedCollisionEventGraphIsoInsertStrict_of_terminalCollision
    collision reduction.collisionEventFintype regular.strictPastCollisionOccurrenceFintype).trans
      ((regular.strictPastCanonicalCollisionPhysicalWordGraphIso labels).insertEdge_fixedVertices
        (regular.strictPastCanonicalCollisionPhysicalWordGraphIso_vertexEquiv labels)
        eventFirst eventSecond)

/-- Both genuine graph comparisons fix the SAME physical particles,
including the dependent transport through literal canonical-word equality. -/
theorem closedCollisionEventGraphIsoCanonicalWord_of_terminalCollision_vertexEquiv :
    letI := reduction.collisionEventFintype
    (closedCollisionEventGraphIsoCanonicalWord_of_terminalCollision
      certificate labels regular view reduction collision).vertexEquiv =
      Equiv.refl (Fin M.lineCount) := by
  letI := reduction.collisionEventFintype
  letI := regular.strictPastCollisionOccurrenceFintype
  change (Equiv.refl (Fin M.lineCount)).trans
    (regular.strictPastCanonicalCollisionPhysicalWordGraphIso labels).vertexEquiv =
      Equiv.refl (Fin M.lineCount)
  rw [regular.strictPastCanonicalCollisionPhysicalWordGraphIso_vertexEquiv labels]
  rfl

include collision

/-- The EXISTING ordered gate is read on the SAME realized strict word
with the genuine terminal edge retained. This does not equate the result
to the unaugmented word gate or change Definition 4.3's thresholds. -/
theorem definition43OrderedClusterGate_positive_iff_canonicalWordGraph_of_terminalCollision
    (viewLabels : Definition43PositiveParticleLabelAgreement view reduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin M.lineCount) :
    let graph := (orderedPhysicalCollisionWordGraph
      (regular.strictPastCanonicalCollisionPhysicalWord labels)).insertEdge eventFirst eventSecond
    let size : graph.Component → ℕ := fun component =>
      match reading with
      | .printedAtomCount => Fintype.card (graph.ComponentEdge component)
      | .particleLineCount => Fintype.card (graph.ComponentVertex component)
    Definition43OrderedClusterGate reading Lambda Gamma
        (.positiveLayers view) first second ↔
      (graph.componentOf first = graph.componentOf second ∧
        (graph.componentSubgraph (graph.componentOf first)).circuitRank ≤ (Gamma : ℤ) - 1) ∨
      (graph.componentOf first ≠ graph.componentOf second ∧
        size (graph.componentOf first) + size (graph.componentOf second) ≤ Lambda ∧
        (graph.componentSubgraph (graph.componentOf first)).circuitRank +
          (graph.componentSubgraph (graph.componentOf second)).circuitRank ≤ (Gamma : ℤ)) := by
  exact definition43OrderedClusterGate_positive_iff_graph_of_eventGraphIso
    view reduction viewLabels (inferInstance)
    ((orderedPhysicalCollisionWordGraph
      (regular.strictPastCanonicalCollisionPhysicalWord labels)).insertEdge eventFirst eventSecond)
    (closedCollisionEventGraphIsoCanonicalWord_of_terminalCollision
      certificate labels regular view reduction collision)
    (closedCollisionEventGraphIsoCanonicalWord_of_terminalCollision_vertexEquiv
      certificate labels regular view reduction collision)
    reading Lambda Gamma first second

end

end Boltzmann.HardSphere
