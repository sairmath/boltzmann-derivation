module

public import Boltzmann.HardSphere.Definition43GraphIsoGate
public import Boltzmann.HardSphere.CertifiedClosedHistoryCollisionGraph

/-!
# The original positive gate for equal histories of the same certified rule

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17
with Remark 3.16 and Footnote 6, and Definition 4.3, printed pages
27--30 and 35.

Two actual modified-dynamics certificates obey the SAME governing property.
Equality of their closed histories then determines even terminal collision
occurrences: each actual collision is equivalent to the same history-local
enabled condition. The constructed graph comparison therefore transports
the EXISTING positive gate without either terminal-collision exclusion.

This does not apply to arbitrary admissible extensions in a history-reduction
witness. Such extensions need not obey the same governing property, and
their terminal collision ambiguity remains. The two positive reductions
and their physical-label agreements are still explicit actual data; no
oracle soundness, candidate construction, full-molecule uniqueness,
measurability or selected-flow assertion is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {firstInitial secondInitial : Configuration d N}
    {firstTau secondTau terminal : ℝ≥0}
    (source : ModifiedDynamicsCertificate epsilon Pro firstInitial)
    (target : ModifiedDynamicsCertificate epsilon Pro secondInitial)
    (history : TrajectoryPrefixEquivalent terminal source.trajectory target.trajectory)
    (firstView secondView : Definition43PositiveCMoleculePrefixView N)
    (firstReduction : PrescribedTopologicalReduction firstView.data epsilon
      source.trajectory firstTau terminal)
    (secondReduction : PrescribedTopologicalReduction secondView.data epsilon
      target.trajectory secondTau terminal)
    (firstLabels : Definition43PositiveParticleLabelAgreement firstView firstReduction)
    (secondLabels : Definition43PositiveParticleLabelAgreement secondView secondReduction)

include source target history firstReduction secondReduction firstLabels secondLabels

/-- Actual positive reductions of equal closed histories under the SAME
certified rule give the same original ordered gate, including at a terminal
collision. Independent prescribed layer parameters need not be identified. -/
theorem definition43OrderedClusterGate_positive_iff_of_certifiedSameHistory
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    Definition43OrderedClusterGate reading Lambda Gamma
        (.positiveLayers firstView) first second ↔
      Definition43OrderedClusterGate reading Lambda Gamma
        (.positiveLayers secondView) first second := by
  letI := firstReduction.collisionEventFintype
  letI := secondReduction.collisionEventFintype
  let comparison := source.closedCollisionEventGraphIso target history
    firstReduction.collisionEventFintype secondReduction.collisionEventFintype
  have represented := definition43OrderedClusterGate_positive_iff_graph_of_eventGraphIso
    firstView firstReduction firstLabels secondReduction.collisionEventFintype
    (@closedCollisionEventGraph d N epsilon target.trajectory terminal
      secondReduction.collisionEventFintype)
    comparison (by rfl) reading Lambda Gamma first second
  have original := definition43OrderedClusterGate_positive_iff_eventGraph
    secondView secondReduction secondLabels reading Lambda Gamma first second
  exact represented.trans original.symm

/-- The same exact comparison holds for the existing unordered-pair gate;
no alternate pair, orientation premise or endpoint exclusion is introduced. -/
theorem definition43ClusterGate_positive_iff_of_certifiedSameHistory
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    Definition43ClusterGate reading Lambda Gamma (.positiveLayers firstView) pair ↔
      Definition43ClusterGate reading Lambda Gamma (.positiveLayers secondView) pair := by
  unfold Definition43ClusterGate
  rcases pair with ⟨pair, _different⟩
  dsimp only
  refine Sym2.inductionOn pair ?_
  intro first second
  exact definition43OrderedClusterGate_positive_iff_of_certifiedSameHistory
    source target history firstView secondView firstReduction secondReduction
    firstLabels secondLabels reading Lambda Gamma first second

end

end Boltzmann.HardSphere
