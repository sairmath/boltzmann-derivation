module

public import Boltzmann.HardSphere.Definition43GraphIsoGate
public import Boltzmann.HardSphere.ClosedStrictCollisionEventGraph
public import Boltzmann.HardSphere.CanonicalPhysicalCollisionWord

/-!
# The original positive gate on the same realized canonical collision word

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, 3.15--3.17
including Footnote 6, Definition 4.3 and Appendix A, printed pages
27--30, 35 and 186--188.

An actual positive reduction and a regular modified-dynamics certificate
describe the SAME trajectory. When that trajectory has no terminal
collision, its original CLOSED event graph is isomorphic to the graph
of the SAME canonical physical word whose genuine source, chronology and
full query output have already been proved. Both isomorphisms in this
composition are constructed; no graph-alignment premise remains.

The original gate is read on this actual word graph with both size
readings and its exact two threshold branches. The explicit no-terminal
condition is essential: a genuine terminal event requires the separate
inserted edge, and is not discarded here. No oracle soundness, candidate
existence, measurable selection, source converse or T-flow law is claimed.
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
      certificate.trajectory tau query)
    (noTerminal : ¬ CollisionAt epsilon certificate.trajectory query)

/-- The actual closed event graph is the graph of THIS realized canonical
word when no terminal event occurs. The finite source instance is the one
supplied by this SAME prescribed reduction. -/
def closedCollisionEventGraphIsoCanonicalWord_of_not_terminalCollision :
    @FiniteUndirectedMultigraphIso
      (Fin M.lineCount) (CollisionOccurrenceOn epsilon certificate.trajectory query)
      (Fin M.lineCount)
      (Fin (regular.strictPastCanonicalCollisionPhysicalWord labels).length)
      (inferInstance) reduction.collisionEventFintype
      (inferInstance) (inferInstance)
      (@closedCollisionEventGraph d M.lineCount epsilon certificate.trajectory query
        reduction.collisionEventFintype)
      (orderedPhysicalCollisionWordGraph
        (regular.strictPastCanonicalCollisionPhysicalWord labels)) := by
  letI := reduction.collisionEventFintype
  letI := regular.strictPastCollisionOccurrenceFintype
  exact (closedCollisionEventGraphIsoStrict_of_not_terminalCollision
    noTerminal reduction.collisionEventFintype regular.strictPastCollisionOccurrenceFintype).trans
      (regular.strictPastCanonicalCollisionPhysicalWordGraphIso labels)

/-- Both genuine graph comparisons fix the SAME physical particles,
including the dependent transport through literal canonical-word equality. -/
theorem closedCollisionEventGraphIsoCanonicalWord_of_not_terminalCollision_vertexEquiv :
    letI := reduction.collisionEventFintype
    (closedCollisionEventGraphIsoCanonicalWord_of_not_terminalCollision
      certificate labels regular view reduction noTerminal).vertexEquiv =
      Equiv.refl (Fin M.lineCount) := by
  letI := reduction.collisionEventFintype
  letI := regular.strictPastCollisionOccurrenceFintype
  change (Equiv.refl (Fin M.lineCount)).trans
    (regular.strictPastCanonicalCollisionPhysicalWordGraphIso labels).vertexEquiv =
      Equiv.refl (Fin M.lineCount)
  rw [regular.strictPastCanonicalCollisionPhysicalWordGraphIso_vertexEquiv labels]
  rfl

include noTerminal

/-- The EXISTING ordered gate equals the exact finite-graph expression for
the SAME canonical physical word that realizes this certificate's query.
Both original sizes and integer Gamma - 1 remain literal. -/
theorem definition43OrderedClusterGate_positive_iff_canonicalWordGraph_of_not_terminalCollision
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
    (closedCollisionEventGraphIsoCanonicalWord_of_not_terminalCollision
      certificate labels regular view reduction noTerminal)
    (closedCollisionEventGraphIsoCanonicalWord_of_not_terminalCollision_vertexEquiv
      certificate labels regular view reduction noTerminal)
    reading Lambda Gamma first second

end

end Boltzmann.HardSphere
