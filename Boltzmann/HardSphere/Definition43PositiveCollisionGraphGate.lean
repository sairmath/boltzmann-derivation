module

public import Boltzmann.Molecule.ComponentRecollisionLineGraphRank
public import Boltzmann.Molecule.CompleteComponentLineGraphCarriers
public import Boltzmann.HardSphere.PrescribedCollisionEventGraph

/-!
# Definition 4.3's positive-view gate on the actual physical event graph

Locked source: arXiv:2408.07818v3, Definitions 3.1, 3.6--3.8, 3.12--3.13,
Definition 3.17 with Footnote 6, and Definition 4.3, printed pages 25--30
and 35. The two size readings remain separate: original atom count is
the component EDGE count, while particle-line count is its VERTEX count.
The original integer recollision number is the component circuit rank.

Every comparison uses an actual positive C-prefix view, its actual
prescribed reduction and the EXISTING physical particle-label agreement.
The event carrier is the original CLOSED collision-occurrence carrier,
with finiteness supplied by that same reduction. Terminal events are not
discarded. No terminal exclusion is required for these single-view readers.

The final theorem rewrites the EXISTING ordered gate directly, without
introducing another gate predicate. Its same-component branch has no size
bound and retains `(Gamma : Int) - 1`. No zero-layer comparison, history
extension independence, oracle soundness, candidate existence, or T-flow
measurability is asserted here.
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

/-- The actual all-atom line graph of a C-prefix is the original physical
closed collision-event graph, through actual atom/event identities. -/
def definition43PositiveLineCollisionEventGraphIso :
    @FiniteUndirectedMultigraphIso
      view.data.incidence.Line view.data.incidence.Atom
      (Fin N) (CollisionOccurrenceOn epsilon gamma terminal)
      (inferInstance) (inferInstance) (inferInstance)
      reduction.collisionEventFintype
      (view.data.incidence.lineCollisionGraph view.wellFormed.atomsHaveTwoBottomPorts)
      (@closedCollisionEventGraph d N epsilon gamma terminal
        reduction.collisionEventFintype) := by
  letI := reduction.collisionEventFintype
  exact (view.isCMolecule.cCollisionLineGraphIsoLineCollisionGraph
    view.wellFormed.atomsHaveTwoBottomPorts).symm.trans
      (prescribedCollisionEventGraphIso view reduction labels)

/-- Every graph vertex maps to its SAME physical particle label. -/
theorem definition43PositiveLineCollisionEventGraphIso_vertex
    (line : view.data.incidence.Line) :
    letI := reduction.collisionEventFintype
    (definition43PositiveLineCollisionEventGraphIso view reduction labels).vertexEquiv line =
      view.particleLabelEquiv line := rfl

/-- Every atom maps through the SAME stored collision-event equivalence;
the C-tag is supplied by the view's existing C-only certificate. -/
theorem definition43PositiveLineCollisionEventGraphIso_edge
    (atom : view.data.incidence.Atom) :
    letI := reduction.collisionEventFintype
    (definition43PositiveLineCollisionEventGraphIso view reduction labels).edgeEquiv atom =
      reduction.events.collisionEquiv (view.isCMolecule.cAtomEquivAtom.symm atom) := rfl

/-- Equality of the two actual particle owners is exactly equality of the
components of those SAME physical vertices in the closed event graph. -/
theorem definition43Positive_componentOfParticle_eq_iff_eventGraph
    (first second : Fin N) :
    letI := reduction.collisionEventFintype
    let graph := @closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype
    (Definition43CMoleculePrefixView.positiveLayers view).componentOfParticle first =
        (Definition43CMoleculePrefixView.positiveLayers view).componentOfParticle second ↔
      graph.componentOf first = graph.componentOf second := by
  letI := reduction.collisionEventFintype
  let comparison := definition43PositiveLineCollisionEventGraphIso view reduction labels
  have fixed (particle : Fin N) :
      comparison.vertexEquiv (view.particleLabelEquiv.symm particle) = particle :=
    view.particleLabelEquiv.apply_symm_apply particle
  have transported := (comparison.sameComponent_iff
    (view.particleLabelEquiv.symm first) (view.particleLabelEquiv.symm second)).symm
  rw [fixed first, fixed second] at transported
  have owner := view.data.incidence.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
    view.wellFormed.linePathWellFormed view.wellFormed.atomsHaveTwoTopPorts
    view.wellFormed.atomsHaveTwoBottomPorts
    (view.particleLabelEquiv.symm first) (view.particleLabelEquiv.symm second)
  exact owner.symm.trans (transported.trans
    ((@closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype).componentOf_eq_iff first second).symm)

/-- The printed atom-size reading counts literal physical collision-event
edges in the component containing this particle, including parallel events. -/
theorem definition43Positive_componentAtomNumber_eq_eventGraphEdgeCard
    (particle : Fin N) :
    letI := reduction.collisionEventFintype
    let graph := @closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype
    (Definition43CMoleculePrefixView.positiveLayers view).componentAtomNumber
        ((Definition43CMoleculePrefixView.positiveLayers view).componentOfParticle particle) =
      Fintype.card (graph.ComponentEdge (graph.componentOf particle)) := by
  letI := reduction.collisionEventFintype
  let comparison := definition43PositiveLineCollisionEventGraphIso view reduction labels
  let line := view.particleLabelEquiv.symm particle
  let graph := view.data.incidence.lineCollisionGraph view.wellFormed.atomsHaveTwoBottomPorts
  let component := view.data.incidence.moleculeComponentOfLine
    view.wellFormed.lineEndWellFormed line
  have owner : graph.componentOf line =
      view.data.incidence.lineCollisionComponentOfMoleculeComponent
        view.wellFormed.atomsHaveTwoBottomPorts component :=
    (view.data.incidence.componentOf_eq_lineCollisionComponent_iff
      view.wellFormed.linePathWellFormed view.wellFormed.atomsHaveTwoTopPorts
      view.wellFormed.atomsHaveTwoBottomPorts component line).mpr rfl
  have original := view.wellFormed.moleculeComponentAtomNumber_eq_lineGraphComponentEdge_card
    component
  rw [← owner] at original
  have mapped := comparison.componentEdge_card_eq (graph.componentOf line)
  have physical : comparison.componentEquiv (graph.componentOf line) =
      (@closedCollisionEventGraph d N epsilon gamma terminal
        reduction.collisionEventFintype).componentOf particle := by
    change (@closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype).componentOf
        (view.particleLabelEquiv (view.particleLabelEquiv.symm particle)) = _
    rw [view.particleLabelEquiv.apply_symm_apply]
  rw [physical] at mapped
  exact original.trans mapped

/-- The particle-line reading counts literal physical vertices of the same
event component. An isolated no-event particle contributes one vertex. -/
theorem definition43Positive_componentParticleLineNumber_eq_eventGraphVertexCard
    (particle : Fin N) :
    letI := reduction.collisionEventFintype
    let graph := @closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype
    (Definition43CMoleculePrefixView.positiveLayers view).componentParticleLineNumber
        ((Definition43CMoleculePrefixView.positiveLayers view).componentOfParticle particle) =
      Fintype.card (graph.ComponentVertex (graph.componentOf particle)) := by
  letI := reduction.collisionEventFintype
  let comparison := definition43PositiveLineCollisionEventGraphIso view reduction labels
  let line := view.particleLabelEquiv.symm particle
  let graph := view.data.incidence.lineCollisionGraph view.wellFormed.atomsHaveTwoBottomPorts
  let component := view.data.incidence.moleculeComponentOfLine
    view.wellFormed.lineEndWellFormed line
  have owner : graph.componentOf line =
      view.data.incidence.lineCollisionComponentOfMoleculeComponent
        view.wellFormed.atomsHaveTwoBottomPorts component :=
    (view.data.incidence.componentOf_eq_lineCollisionComponent_iff
      view.wellFormed.linePathWellFormed view.wellFormed.atomsHaveTwoTopPorts
      view.wellFormed.atomsHaveTwoBottomPorts component line).mpr rfl
  have original :=
    view.wellFormed.moleculeComponentParticleLineNumber_eq_lineGraphComponentVertex_card component
  rw [← owner] at original
  have mapped := Fintype.card_congr
    (comparison.componentSubgraphVertexEquiv (graph.componentOf line))
  have physical : comparison.componentEquiv (graph.componentOf line) =
      (@closedCollisionEventGraph d N epsilon gamma terminal
        reduction.collisionEventFintype).componentOf particle := by
    change (@closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype).componentOf
        (view.particleLabelEquiv (view.particleLabelEquiv.symm particle)) = _
    rw [view.particleLabelEquiv.apply_symm_apply]
  rw [physical] at mapped
  exact original.trans mapped

/-- Definition 3.13's INTEGER recollision number is the rank of this
actual physical event component, by the proved local graph identifications. -/
theorem definition43Positive_componentRecollisionNumber_eq_eventGraphRank
    (particle : Fin N) :
    letI := reduction.collisionEventFintype
    let graph := @closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype
    (Definition43CMoleculePrefixView.positiveLayers view).componentRecollisionNumber
        ((Definition43CMoleculePrefixView.positiveLayers view).componentOfParticle particle) =
      (graph.componentSubgraph (graph.componentOf particle)).circuitRank := by
  letI := reduction.collisionEventFintype
  let comparison := definition43PositiveLineCollisionEventGraphIso view reduction labels
  let line := view.particleLabelEquiv.symm particle
  let graph := view.data.incidence.lineCollisionGraph view.wellFormed.atomsHaveTwoBottomPorts
  have original :=
    view.wellFormed.moleculeComponentRecollisionNumber_componentOfLine_eq_lineGraphRank line
  have mapped := comparison.componentSubgraph_circuitRank_eq (graph.componentOf line)
  have physical : comparison.componentEquiv (graph.componentOf line) =
      (@closedCollisionEventGraph d N epsilon gamma terminal
        reduction.collisionEventFintype).componentOf particle := by
    change (@closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype).componentOf
        (view.particleLabelEquiv (view.particleLabelEquiv.symm particle)) = _
    rw [view.particleLabelEquiv.apply_symm_apply]
  rw [physical] at mapped
  exact original.trans mapped

/-- Direct physical-graph reading of the EXISTING ordered Definition 4.3
gate. Both size readings, both component branches, and integer `Gamma - 1`
are retained literally. There is no size test in the same-component branch. -/
theorem definition43OrderedClusterGate_positive_iff_eventGraph
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    letI := reduction.collisionEventFintype
    let graph := @closedCollisionEventGraph d N epsilon gamma terminal
      reduction.collisionEventFintype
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
  have same := definition43Positive_componentOfParticle_eq_iff_eventGraph
    view reduction labels first second
  have firstAtoms := definition43Positive_componentAtomNumber_eq_eventGraphEdgeCard
    view reduction labels first
  have secondAtoms := definition43Positive_componentAtomNumber_eq_eventGraphEdgeCard
    view reduction labels second
  have firstLines := definition43Positive_componentParticleLineNumber_eq_eventGraphVertexCard
    view reduction labels first
  have secondLines := definition43Positive_componentParticleLineNumber_eq_eventGraphVertexCard
    view reduction labels second
  have firstRank := definition43Positive_componentRecollisionNumber_eq_eventGraphRank
    view reduction labels first
  have secondRank := definition43Positive_componentRecollisionNumber_eq_eventGraphRank
    view reduction labels second
  cases reading <;>
    simp only [Definition43OrderedClusterGate, definition43ClusterSize, ne_eq,
      Definition43SameComponentRecollisionThreshold,
      Definition43DistinctComponentRecollisionThreshold,
      same, firstAtoms, secondAtoms, firstLines, secondLines, firstRank, secondRank]

end

end Boltzmann.HardSphere
