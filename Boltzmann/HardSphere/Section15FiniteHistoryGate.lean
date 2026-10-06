module

public import Boltzmann.HardSphere.Section15UnlayeredGraphGate
public import Boltzmann.HardSphere.RegularStrictCollisionEventEnumeration
public import Boltzmann.HardSphere.ClosedStrictCollisionEventGraph

/-!
# A canonical finite-history truncation gate without a layered oracle

Source: arXiv:2408.07818v3, Definitions 3.7, 3.15 and 4.3, Footnote 6,
and Appendix A, printed pages 27, 30, 35 and 187--188. A supplied regular
actual history determines a finite chronological collision multigraph:
vertices are its original particles, edges are its distinct actual events.
This gate uses its strictly-past graph, so the incoming terminal value is
not used to infer an outgoing collision germ. It has no layer parameter.

Equal closed histories give the same decision, even if their future
extensions or terminal collision germs differ. A genuine positive local
prescribed reduction without a terminal collision gives exactly the
existing Definition-4.3 gate, including both source size readings. Hence
different correct layer annotations do not change that local rule.

RegularTrajectoryOn includes the explicit finite-event hypothesis absent
from bare AdmissibleTrajectory. Appendix A's AE regularity cannot be
specialized to arbitrary trajectories here. This finite-history interface
does NOT construct a global ModifiedDynamicsRealization, repair the old
all-time oracle, establish its closed-terminal gate at an actual collision,
or replace the original Definition-4.8 error. Constructing the dynamics and
transport/error identities consuming this same rule remains separate work.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal
noncomputable section

/-- The literal finite cap/rank decision on the original chronological
strict-past collision word. No reduction, layer count, or oracle is input. -/
def RegularTrajectoryOn.section15FiniteHistoryGate
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) : Prop :=
  Section15UnlayeredGraphGate
    (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs)
    reading Lambda Gamma first second

/-- The SAME incoming closed history fixes this gate. A terminal event
can differ between extensions and is not silently added to the pre-event graph. -/
theorem section15FiniteHistoryGate_history_iff
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N} {query : ℝ≥0}
    (firstRegular : RegularTrajectoryOn epsilon gamma query)
    (secondRegular : RegularTrajectoryOn epsilon delta query)
    (history : TrajectoryPrefixEquivalent query gamma delta)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    firstRegular.section15FiniteHistoryGate reading Lambda Gamma first second ↔
      secondRegular.section15FiniteHistoryGate reading Lambda Gamma first second := by
  letI := firstRegular.strictPastCollisionOccurrenceFintype
  letI := secondRegular.strictPastCollisionOccurrenceFintype
  let comparison := firstRegular.strictPastCollisionEventGraphIso.symm.trans
    ((history.strictCollisionEventGraphIso epsilon
      firstRegular.strictPastCollisionOccurrenceFintype
      secondRegular.strictPastCollisionOccurrenceFintype).trans
      secondRegular.strictPastCollisionEventGraphIso)
  exact section15UnlayeredGraphGate_iso_iff comparison reading Lambda Gamma first second

/-- At a genuine local positive reduction with no terminal collision,
the constructed unlayered history gate is EXACTLY the existing source rule. -/
theorem section15FiniteHistoryGate_iff_positive
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (noTerminal : ¬ CollisionAt epsilon gamma query)
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon gamma tau query)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    regular.section15FiniteHistoryGate reading Lambda Gamma first second ↔
      Definition43OrderedClusterGate reading Lambda Gamma (.positiveLayers view) first second := by
  letI := reduction.collisionEventFintype
  letI := regular.strictPastCollisionOccurrenceFintype
  let comparison := (closedCollisionEventGraphIsoStrict_of_not_terminalCollision
    noTerminal reduction.collisionEventFintype regular.strictPastCollisionOccurrenceFintype).trans
    regular.strictPastCollisionEventGraphIso
  exact (definition43OrderedClusterGate_positive_iff_graph_of_eventGraphIso
    view reduction labels (inferInstance)
    (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs)
    comparison rfl reading Lambda Gamma first second).symm

/-- Correct layer annotations are irrelevant to the cap/rank gate on the
same physical history. Both actual local witnesses and their labels remain explicit. -/
theorem section15PositiveGate_independent_of_layers
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau₁ tau₂ query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (noTerminal : ¬ CollisionAt epsilon gamma query)
    (firstView secondView : Definition43PositiveCMoleculePrefixView N)
    (firstReduction : PrescribedTopologicalReduction firstView.data epsilon gamma tau₁ query)
    (secondReduction : PrescribedTopologicalReduction secondView.data epsilon gamma tau₂ query)
    (firstLabels : Definition43PositiveParticleLabelAgreement firstView firstReduction)
    (secondLabels : Definition43PositiveParticleLabelAgreement secondView secondReduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    Definition43OrderedClusterGate reading Lambda Gamma (.positiveLayers firstView) first second ↔
      Definition43OrderedClusterGate reading Lambda Gamma (.positiveLayers secondView) first second :=
  (section15FiniteHistoryGate_iff_positive regular noTerminal firstView firstReduction firstLabels
    reading Lambda Gamma first second).symm.trans
    (section15FiniteHistoryGate_iff_positive regular noTerminal secondView secondReduction secondLabels
      reading Lambda Gamma first second)

end
end Boltzmann.HardSphere
