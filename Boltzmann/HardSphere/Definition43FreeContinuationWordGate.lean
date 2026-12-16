module

public import Boltzmann.HardSphere.Definition43GraphIsoGate
public import Boltzmann.HardSphere.HistoryFreeContinuationCollisionGraph
public import Boltzmann.HardSphere.CanonicalPhysicalCollisionWord

/-!
# The auxiliary incoming continuation's gate on the same actual strict word

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17
with Footnote 6, Definition 4.3 and Appendix A, printed pages 27--30,
35 and 186--188.

Take an ACTUAL positive reduction of the literal incoming free continuation
of a certified history. Its original CLOSED event graph is isomorphic to
the original certified trajectory's STRICT event graph, then to the graph
of the SAME canonical physical word whose source and output were proved.

This requires no absence of a terminal event in the ORIGINAL trajectory.
That event is absent only from the DISTINCT auxiliary continuation. The
gate below belongs to the supplied reduction of that continuation, not
to an arbitrary reduction of the original closed trajectory or an arbitrary
selected oracle view. No gate equality between these distinct objects,
reduction existence, canonical oracle, governing compatibility, source
converse, measurable selection or flow law is inferred.

Both original size readings and both integer rank thresholds are unchanged.
Every comparison uses the constructed literal event/word carrier maps and
fixes each original physical particle; no graph alignment is assumed.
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
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (labels : NormalizedLineLabeling M)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (view : Definition43PositiveCMoleculePrefixView M.lineCount)
    (reduction : PrescribedTopologicalReduction view.data epsilon
      (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) tau query)

/-- The actual closed graph of this auxiliary continuation is the graph
of the SAME canonical strict word realized by the original certificate.
The reduction supplies the finite instance on its own original events. -/
def historyFreeContinuationCollisionEventGraphIsoCanonicalWord :
    @FiniteUndirectedMultigraphIso
      (Fin M.lineCount) (CollisionOccurrenceOn epsilon
        (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) query)
      (Fin M.lineCount)
      (Fin (regular.strictPastCanonicalCollisionPhysicalWord labels).length)
      (inferInstance) reduction.collisionEventFintype
      (inferInstance) (inferInstance)
      (@closedCollisionEventGraph d M.lineCount epsilon
        (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) query
        reduction.collisionEventFintype)
      (orderedPhysicalCollisionWordGraph
        (regular.strictPastCanonicalCollisionPhysicalWord labels)) := by
  letI := reduction.collisionEventFintype
  letI := regular.strictPastCollisionOccurrenceFintype
  exact (historyFreeContinuationCollisionEventGraphIso certificate.admissible query
    reduction.collisionEventFintype regular.strictPastCollisionOccurrenceFintype).trans
      (regular.strictPastCanonicalCollisionPhysicalWordGraphIso labels)

/-- The genuine event/word comparison fixes all original physical labels. -/
theorem historyFreeContinuationCollisionEventGraphIsoCanonicalWord_vertexEquiv :
    letI := reduction.collisionEventFintype
    (historyFreeContinuationCollisionEventGraphIsoCanonicalWord
      certificate labels regular view reduction).vertexEquiv =
        Equiv.refl (Fin M.lineCount) := by
  letI := reduction.collisionEventFintype
  letI := regular.strictPastCollisionOccurrenceFintype
  change (Equiv.refl (Fin M.lineCount)).trans
    (regular.strictPastCanonicalCollisionPhysicalWordGraphIso labels).vertexEquiv =
      Equiv.refl (Fin M.lineCount)
  rw [regular.strictPastCanonicalCollisionPhysicalWordGraphIso_vertexEquiv labels]
  rfl

/-- Read the ORIGINAL gate of the ACTUAL supplied continuation reduction
on the original trajectory's SAME strict word. This makes no claim about
another closed-history view or the selected governing oracle's gate. -/
theorem definition43OrderedClusterGate_positive_freeContinuation_iff_canonicalWordGraph
    (viewLabels : Definition43PositiveParticleLabelAgreement view reduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin M.lineCount) :
    let graph := orderedPhysicalCollisionWordGraph
      (regular.strictPastCanonicalCollisionPhysicalWord labels)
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
    (orderedPhysicalCollisionWordGraph (regular.strictPastCanonicalCollisionPhysicalWord labels))
    (historyFreeContinuationCollisionEventGraphIsoCanonicalWord
      certificate labels regular view reduction)
    (historyFreeContinuationCollisionEventGraphIsoCanonicalWord_vertexEquiv
      certificate labels regular view reduction)
    reading Lambda Gamma first second

end

end Boltzmann.HardSphere
