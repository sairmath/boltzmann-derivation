module

public import Boltzmann.HardSphere.Definition43PositiveCollisionGraphGate

/-!
# Definition 4.3's positive gate in a supplied exact graph representation

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.6--3.8, 3.12--3.13,
Definition 3.17 with Footnote 6, and Definition 4.3, printed pages 25--30
and 35. The original CLOSED collision-event graph retains any terminal
collision, as well as all separate repeated event identities.

The supplied graph isomorphism starts at that SAME actual closed event
graph, with its finite instance supplied by the actual prescribed reduction.
Its explicit physical-vertex identity is a representation hypothesis. This
module transports the existing gate through that genuine isomorphism; it
does not construct a representation, reduction, history candidate or oracle.

Both size readings remain literal component edge/vertex counts. Component
rank is transported through the actual component-subgraph isomorphism, not
inferred from an aggregate equality. The same-component branch has no size
test and keeps the integer threshold `(Gamma : Int) - 1`. No new gate
predicate, endpoint exclusion, AE claim or selected-flow claim is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

/-- Read the EXISTING positive ordered gate on any supplied carrier-exact
representation of its actual closed event graph that fixes every original
physical particle. The target edge finite instance is explicit. -/
theorem definition43OrderedClusterGate_positive_iff_graph_of_eventGraphIso
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    {tau terminal : ℝ≥0}
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau terminal)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    {Edge : Type*} (targetFintype : Fintype Edge)
    (graph : @FiniteUndirectedMultigraph (Fin N) Edge (inferInstance) targetFintype)
    (comparison : @FiniteUndirectedMultigraphIso
      (Fin N) (CollisionOccurrenceOn epsilon gamma terminal) (Fin N) Edge
      (inferInstance) reduction.collisionEventFintype (inferInstance) targetFintype
      (@closedCollisionEventGraph d N epsilon gamma terminal
        reduction.collisionEventFintype) graph)
    (fixed :
      letI := reduction.collisionEventFintype
      letI := targetFintype
      comparison.vertexEquiv = Equiv.refl (Fin N))
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    letI := targetFintype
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
  letI := reduction.collisionEventFintype
  letI := targetFintype
  let sourceGraph := @closedCollisionEventGraph d N epsilon gamma terminal
    reduction.collisionEventFintype
  have mapped (particle : Fin N) :
      comparison.componentEquiv (sourceGraph.componentOf particle) =
        graph.componentOf particle := by
    rw [comparison.componentEquiv_componentOf, fixed]
    rfl
  have owners :
      sourceGraph.componentOf first = sourceGraph.componentOf second ↔
        graph.componentOf first = graph.componentOf second := by
    constructor
    · intro same
      exact (mapped first).symm.trans
        ((congrArg comparison.componentEquiv same).trans (mapped second))
    · intro same
      apply comparison.componentEquiv.injective
      rw [mapped first, mapped second]
      exact same
  have edges (particle : Fin N) :
      Fintype.card (sourceGraph.ComponentEdge (sourceGraph.componentOf particle)) =
        Fintype.card (graph.ComponentEdge (graph.componentOf particle)) := by
    have transported := comparison.componentEdge_card_eq (sourceGraph.componentOf particle)
    rw [mapped particle] at transported
    exact transported
  have vertices (particle : Fin N) :
      Fintype.card (sourceGraph.ComponentVertex (sourceGraph.componentOf particle)) =
        Fintype.card (graph.ComponentVertex (graph.componentOf particle)) := by
    have transported := Fintype.card_congr
      (comparison.componentSubgraphVertexEquiv (sourceGraph.componentOf particle))
    rw [mapped particle] at transported
    exact transported
  have ranks (particle : Fin N) :
      (sourceGraph.componentSubgraph (sourceGraph.componentOf particle)).circuitRank =
        (graph.componentSubgraph (graph.componentOf particle)).circuitRank := by
    have transported := comparison.componentSubgraph_circuitRank_eq
      (sourceGraph.componentOf particle)
    rw [mapped particle] at transported
    exact transported
  dsimp only [sourceGraph] at owners edges vertices ranks
  have original := definition43OrderedClusterGate_positive_iff_eventGraph
    view reduction labels reading Lambda Gamma first second
  dsimp only at original
  rw [original]
  cases reading <;>
    simp only [ne_eq, owners, edges first, edges second,
      vertices first, vertices second, ranks first, ranks second]

end

end Boltzmann.HardSphere
