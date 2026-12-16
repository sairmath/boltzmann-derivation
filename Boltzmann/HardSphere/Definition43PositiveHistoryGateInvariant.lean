module

public import Boltzmann.HardSphere.Definition43PositiveCollisionGraphGate
public import Boltzmann.HardSphere.ClosedHistoryCollisionEventGraph
public import Boltzmann.HardSphere.ModifiedAEFixedQueryContactExclusion

/-!
# Definition 4.3's gate is invariant among actual positive closed histories

Locked source: arXiv:2408.07818v3, Definitions 3.6--3.8, 3.13, 3.17
with Footnote 6, Definition 4.3 and Appendix A, printed pages 27--30,
35 and 186--188.

Two actual positive C-prefix reductions of the SAME closed physical history
give the SAME existing ordered gate, provided BOTH terminal collisions are
excluded. The proof compares genuine closed event graphs: their vertices
are the SAME physical particles, their edges are actual occurrences, and
their component subgraphs are actually isomorphic. The original atom size,
particle-line size, and integer recollision number are transported separately.
There is no inference from global rank equality to componentwise equality.

At a FIXED query, the existing finite-history backward-null theorem supplies
ONE initial AE set excluding terminal collision for ALL extensions of the
selected closed history. All positive candidates, actual reductions, label
agreements, readings, thresholds and particle pairs are quantified AFTER
that AE set. This does not construct candidates, compare zero-layer views,
assert an all-times null set, identify full molecule structures, assume an
oracle, or prove selected-map measurability or an integral law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics MeasureTheory
open scoped NNReal

noncomputable section

/-- The existing ordered gate is unchanged for two actual positive
reductions of the same closed history, with both endpoint exclusions
explicit. Both size readings and integer `Gamma - 1` remain literal. -/
theorem definition43OrderedClusterGate_positive_iff_of_sameHistory
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N}
    {tau terminal : ℝ≥0}
    (firstView secondView : Definition43PositiveCMoleculePrefixView N)
    (firstReduction : PrescribedTopologicalReduction firstView.data epsilon gamma tau terminal)
    (secondReduction : PrescribedTopologicalReduction secondView.data epsilon delta tau terminal)
    (firstLabels : Definition43PositiveParticleLabelAgreement firstView firstReduction)
    (secondLabels : Definition43PositiveParticleLabelAgreement secondView secondReduction)
    (history : TrajectoryPrefixEquivalent terminal gamma delta)
    (noFirst : ¬ CollisionAt epsilon gamma terminal)
    (noSecond : ¬ CollisionAt epsilon delta terminal)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    Definition43OrderedClusterGate reading Lambda Gamma
        (.positiveLayers firstView) first second ↔
      Definition43OrderedClusterGate reading Lambda Gamma
        (.positiveLayers secondView) first second := by
  letI := firstReduction.collisionEventFintype
  letI := secondReduction.collisionEventFintype
  let firstGraph := @closedCollisionEventGraph d N epsilon gamma terminal
    firstReduction.collisionEventFintype
  let secondGraph := @closedCollisionEventGraph d N epsilon delta terminal
    secondReduction.collisionEventFintype
  let comparison := history.closedCollisionEventGraphIso_of_not_terminalCollision
    epsilon noFirst noSecond
    firstReduction.collisionEventFintype secondReduction.collisionEventFintype
  have fixed (particle : Fin N) :
      comparison.componentEquiv (firstGraph.componentOf particle) =
        secondGraph.componentOf particle := rfl
  have graphOwners :
      firstGraph.componentOf first = firstGraph.componentOf second ↔
        secondGraph.componentOf first = secondGraph.componentOf second := by
    constructor
    · intro same
      exact (fixed first).symm.trans
        ((congrArg comparison.componentEquiv same).trans (fixed second))
    · intro same
      apply comparison.componentEquiv.injective
      rw [fixed first, fixed second]
      exact same
  have graphEdges (particle : Fin N) :
      Fintype.card (firstGraph.ComponentEdge (firstGraph.componentOf particle)) =
        Fintype.card (secondGraph.ComponentEdge (secondGraph.componentOf particle)) := by
    have mapped := comparison.componentEdge_card_eq (firstGraph.componentOf particle)
    rw [fixed particle] at mapped
    exact mapped
  have graphVertices (particle : Fin N) :
      Fintype.card (firstGraph.ComponentVertex (firstGraph.componentOf particle)) =
        Fintype.card (secondGraph.ComponentVertex (secondGraph.componentOf particle)) := by
    have mapped := Fintype.card_congr
      (comparison.componentSubgraphVertexEquiv (firstGraph.componentOf particle))
    rw [fixed particle] at mapped
    exact mapped
  have graphRank (particle : Fin N) :
      (firstGraph.componentSubgraph (firstGraph.componentOf particle)).circuitRank =
        (secondGraph.componentSubgraph (secondGraph.componentOf particle)).circuitRank := by
    have mapped := comparison.componentSubgraph_circuitRank_eq
      (firstGraph.componentOf particle)
    rw [fixed particle] at mapped
    exact mapped
  have owners :
      (Definition43CMoleculePrefixView.positiveLayers firstView).componentOfParticle first =
          (Definition43CMoleculePrefixView.positiveLayers firstView).componentOfParticle second ↔
        (Definition43CMoleculePrefixView.positiveLayers secondView).componentOfParticle first =
          (Definition43CMoleculePrefixView.positiveLayers secondView).componentOfParticle second :=
    (definition43Positive_componentOfParticle_eq_iff_eventGraph
      firstView firstReduction firstLabels first second).trans
      (graphOwners.trans
        (definition43Positive_componentOfParticle_eq_iff_eventGraph
          secondView secondReduction secondLabels first second).symm)
  have atoms (particle : Fin N) :
      (Definition43CMoleculePrefixView.positiveLayers firstView).componentAtomNumber
          ((Definition43CMoleculePrefixView.positiveLayers firstView).componentOfParticle particle) =
        (Definition43CMoleculePrefixView.positiveLayers secondView).componentAtomNumber
          ((Definition43CMoleculePrefixView.positiveLayers secondView).componentOfParticle particle) :=
    (definition43Positive_componentAtomNumber_eq_eventGraphEdgeCard
      firstView firstReduction firstLabels particle).trans
      ((graphEdges particle).trans
        (definition43Positive_componentAtomNumber_eq_eventGraphEdgeCard
          secondView secondReduction secondLabels particle).symm)
  have lines (particle : Fin N) :
      (Definition43CMoleculePrefixView.positiveLayers firstView).componentParticleLineNumber
          ((Definition43CMoleculePrefixView.positiveLayers firstView).componentOfParticle particle) =
        (Definition43CMoleculePrefixView.positiveLayers secondView).componentParticleLineNumber
          ((Definition43CMoleculePrefixView.positiveLayers secondView).componentOfParticle particle) :=
    (definition43Positive_componentParticleLineNumber_eq_eventGraphVertexCard
      firstView firstReduction firstLabels particle).trans
      ((graphVertices particle).trans
        (definition43Positive_componentParticleLineNumber_eq_eventGraphVertexCard
          secondView secondReduction secondLabels particle).symm)
  have ranks (particle : Fin N) :
      (Definition43CMoleculePrefixView.positiveLayers firstView).componentRecollisionNumber
          ((Definition43CMoleculePrefixView.positiveLayers firstView).componentOfParticle particle) =
        (Definition43CMoleculePrefixView.positiveLayers secondView).componentRecollisionNumber
          ((Definition43CMoleculePrefixView.positiveLayers secondView).componentOfParticle particle) :=
    (definition43Positive_componentRecollisionNumber_eq_eventGraphRank
      firstView firstReduction firstLabels particle).trans
      ((graphRank particle).trans
        (definition43Positive_componentRecollisionNumber_eq_eventGraphRank
          secondView secondReduction secondLabels particle).symm)
  cases reading <;>
    simp only [Definition43OrderedClusterGate, definition43ClusterSize, ne_eq,
      Definition43SameComponentRecollisionThreshold,
      Definition43DistinctComponentRecollisionThreshold,
      owners, atoms first, atoms second, lines first, lines second, ranks first, ranks second]

namespace ModifiedDynamicsAERealization

/-- At each FIXED query, one initial AE set makes the existing ordered
gate independent of ALL positive reductions of ALL extensions of the same
selected closed history, simultaneously for every reading and threshold.
No selected-map measurability, oracle or candidate-existence premise is used. -/
theorem ae_allClosedHistoryPositiveReductions_orderedClusterGate_iff_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (tau query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (gamma delta : RawTrajectory d M.lineCount),
        TrajectoryPrefixEquivalent query gamma (fun time => realization.flowMap time initial) →
        TrajectoryPrefixEquivalent query delta (fun time => realization.flowMap time initial) →
        ∀ (firstView secondView : Definition43PositiveCMoleculePrefixView M.lineCount)
          (firstReduction : PrescribedTopologicalReduction firstView.data epsilon gamma tau query)
          (secondReduction : PrescribedTopologicalReduction secondView.data epsilon delta tau query),
          Definition43PositiveParticleLabelAgreement firstView firstReduction →
          Definition43PositiveParticleLabelAgreement secondView secondReduction →
          ∀ (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
            (first second : Fin M.lineCount),
            Definition43OrderedClusterGate reading Lambda Gamma
                (.positiveLayers firstView) first second ↔
              Definition43OrderedClusterGate reading Lambda Gamma
                (.positiveLayers secondView) first second := by
  filter_upwards [realization.ae_allClosedHistoryExtensions_noTerminalCollision_of_finiteCollisions
    hd he query finiteHistory] with initial noTerminal
  intro gamma delta firstHistory secondHistory firstView secondView
    firstReduction secondReduction firstLabels secondLabels reading Lambda Gamma first second
  exact definition43OrderedClusterGate_positive_iff_of_sameHistory
    firstView secondView firstReduction secondReduction firstLabels secondLabels
    (firstHistory.trans secondHistory.symm)
    (noTerminal gamma firstHistory) (noTerminal delta secondHistory)
    reading Lambda Gamma first second

end ModifiedDynamicsAERealization

end

end Boltzmann.HardSphere
