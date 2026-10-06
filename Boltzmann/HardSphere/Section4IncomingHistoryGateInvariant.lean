module

public import Boltzmann.HardSphere.Section4ActualHistoryGate
public import Boltzmann.HardSphere.HistoryFreeContinuationCollisionGraph

/-!
# Every actual incoming C-reduction reads the same original equation-(4.2) rule

Source: arXiv:2408.07818v3, Definitions 3.7--3.8, 3.15--3.17
and 4.3, printed pages 27--30 and 35. For every actual finite admissible
history, every actual positive prescribed reduction of its literal incoming
free continuation reads precisely its strict-past collision component gate.
The width, layers and choice of reduction do not affect this decision.

The source trajectory may collide at the query. The proof uses an exact
closed-continuation / strict-original event bijection, then the exact
chronological word graph. It never identifies the original terminal
outgoing germ with an incoming germ. Physical vertices are fixed; repeated
collision occurrences remain different edges; both size readings and the
integer Gamma-1 threshold stay unchanged.

The rule itself has already been constructed on ALL admissible histories.
These are universal semantic identification theorems, not a new reduction
selector or an existence assumption for the rule. The separate positive-
query construction supplies a genuine reduction for each finite certified
history. Neither that construction nor these theorems identify an auxiliary
layered carrier with the fixed-width Footnote-6 carrier in its zero band.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal

noncomputable section

/-- On EVERY finite admissible history, any actual incoming positive
reduction reads the exact strict-past graph, with no terminal exclusion. -/
theorem section4FiniteHistoryGate_iff_incomingPositive
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau query)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    regular.section4FiniteHistoryGate reading Lambda Gamma first second ↔
      Definition43OrderedClusterGate reading Lambda Gamma (.positiveLayers view)
        first second := by
  letI := reduction.collisionEventFintype
  letI := regular.strictPastCollisionOccurrenceFintype
  let comparison := (historyFreeContinuationCollisionEventGraphIso regular.admissible query
    reduction.collisionEventFintype regular.strictPastCollisionOccurrenceFintype).trans
      regular.strictPastCollisionEventGraphIso
  exact (definition43OrderedClusterGate_positive_iff_graph_of_eventGraphIso
    view reduction labels (inferInstance)
    (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs)
    comparison rfl reading Lambda Gamma first second).symm

/-- The constructed Boolean rule agrees with the ORIGINAL (4.2) decision
on EVERY genuine incoming reduction of this finite admissible history.
No governing prescription or selected-oracle agreement is a premise. -/
theorem section4CausalHistoryGoverning_iff_incomingPositive
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (history : AdmissibleHistory d N epsilon query)
    (same : restrictTrajectory gamma query = history.1)
    (view : Definition43PositiveCMoleculePrefixView N)
    (reduction : PrescribedTopologicalReduction view.data epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau query)
    (labels : Definition43PositiveParticleLabelAgreement view reduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (pair : DistinctParticlePair N) :
    section4CausalHistoryGoverning reading Lambda Gamma query history pair = true ↔
      Definition43ClusterGate reading Lambda Gamma (.positiveLayers view) pair := by
  rw [section4CausalHistoryGoverning_eq_true_iff,
    section4CausalHistoryGate_iff_regular regular reading Lambda Gamma history same pair]
  unfold RegularTrajectoryOn.section4FiniteHistoryPairGate Definition43ClusterGate
  rcases pair with ⟨pair, _different⟩
  dsimp only
  refine Sym2.inductionOn pair ?_
  intro first second
  exact section4FiniteHistoryGate_iff_incomingPositive regular view reduction labels
    reading Lambda Gamma first second

/-- Two genuine incoming reductions can have different widths and layers.
The SAME original physical history nevertheless gives the SAME (4.2)
decision, without requiring an isomorphism of their layered carriers. -/
theorem section4IncomingPositiveGate_independent_of_width
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau₁ tau₂ query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (firstView secondView : Definition43PositiveCMoleculePrefixView N)
    (firstReduction : PrescribedTopologicalReduction firstView.data epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau₁ query)
    (secondReduction : PrescribedTopologicalReduction secondView.data epsilon
      (historyFreeContinuation (restrictTrajectory gamma query)) tau₂ query)
    (firstLabels : Definition43PositiveParticleLabelAgreement firstView firstReduction)
    (secondLabels : Definition43PositiveParticleLabelAgreement secondView secondReduction)
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (first second : Fin N) :
    Definition43OrderedClusterGate reading Lambda Gamma (.positiveLayers firstView)
        first second ↔
      Definition43OrderedClusterGate reading Lambda Gamma (.positiveLayers secondView)
        first second :=
  (section4FiniteHistoryGate_iff_incomingPositive regular firstView firstReduction firstLabels
    reading Lambda Gamma first second).symm.trans
      (section4FiniteHistoryGate_iff_incomingPositive regular secondView secondReduction secondLabels
        reading Lambda Gamma first second)

end
end Boltzmann.HardSphere
