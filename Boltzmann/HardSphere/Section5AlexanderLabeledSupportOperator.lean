module

public import Boltzmann.HardSphere.Section5ActualReductionReplayAgreement
public import Boltzmann.HardSphere.AlexanderModifiedFiniteFibers
public import Boltzmann.HardSphere.ClusterExpansion

/-!
# Canonical replay operator on the same labeled source support

Source: Definitions 3.8, 3.15 and 3.17 and Remark 3.16, printed pages
28--30, and the support argument for equation (5.7), arXiv:2408.07818v3.
The two canonical Alexander realizations share their exceptional set and
identity fallback. On the actual labeled C-reduction support of the SOURCE
raw trajectory, their incoming endpoint values therefore agree everywhere.
The existing support consumer and independently proved finite raw fibers
give equality of the original signed operators on that SAME indicator.

This is a labeled-support comparison at the exact associated duration.
It identifies neither bare support nor the replay trajectory's own support,
and does not validate the prescribed Footnote-6 oracle or prove full (5.15).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5AlexanderLabeledSupport

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

private theorem flowMap_eq_on_sourceSupport
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (dimension : 2 ≤ d) (diameter : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d data.incidence.lineCount epsilon)
    (labels : NormalizedLineLabeling data.incidence)
    (onlyC : data.IsCMolecule) (tau : PositiveLayerWidth)
    (initial : Configuration d data.incidence.lineCount)
    (supported : reducesByLabeledAssociatedTopologicalReductionCertificate
      d data epsilon tau labels
      ((alexanderModifiedDynamicsRegularRealization dimension diameter Pro).trajectory
        initial)) :
    (alexanderModifiedDynamicsRegularRealization dimension diameter Pro).flowMap
        (associatedTransportTime data tau.1) initial =
      (alexanderModifiedDynamicsRegularRealization dimension diameter
        (section5CausalReplayGoverning labels)).flowMap
          (associatedTransportTime data tau.1) initial := by
  classical
  let source := alexanderModifiedDynamicsRegularRealization dimension diameter Pro
  let replay := alexanderModifiedDynamicsRegularRealization dimension diameter
    (section5CausalReplayGoverning labels)
  let time := associatedTransportTime data tau.1
  change source.flowMap time initial = replay.flowMap time initial
  by_cases bad : initial ∈ source.exceptional
  · have replayBad : initial ∈ replay.exceptional := bad
    simp only [ModifiedDynamicsRegularRealization.flowMap,
      ModifiedDynamicsRegularRealization.trajectory,
      ModifiedDynamicsRegularRealization.extendTrajectory, dite_eq_left bad, dite_eq_left replayBad]
  · have replayGood : initial ∉ replay.exceptional := bad
    have sourceTrajectory : source.trajectory initial =
        (source.certificate initial bad).trajectory :=
      source.extendTrajectory_eq_certificate _ bad
    have replayTrajectory : replay.trajectory initial =
        (replay.certificate initial replayGood).trajectory :=
      replay.extendTrajectory_eq_certificate _ replayGood
    change Nonempty (LabeledAssociatedTopologicalReduction data epsilon
      (source.trajectory initial) tau.1 labels) at supported
    rw [sourceTrajectory] at supported
    obtain ⟨actual⟩ := supported
    have history := (source.certificate initial bad
      ).section5_prefixEquivalent_replay_of_labeledAssociatedReduction
        actual onlyC (replay.certificate initial replayGood) time le_rfl
        ((replay.certificate initial replayGood
          ).regularTrajectoryOn_of_notMem_exceptional replayGood time).collisionTimesFinite
    change source.trajectory initial time = replay.trajectory initial time
    rw [sourceTrajectory, replayTrajectory]
    exact (trajectoryPrefixEquivalent_iff.mp history) time le_rfl

/-- The original canonical source and replay signed operators agree at ALL
outputs on the SAME source labeled indicator, for every real density.
Support agreement and both signed convergence proofs are derived internally. -/
theorem flowOperatorReal_eq_replay_on_sourceSupport
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (dimension : 2 ≤ d) (diameter : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d data.incidence.lineCount epsilon)
    (labels : NormalizedLineLabeling data.incidence)
    (onlyC : data.IsCMolecule) (tau : PositiveLayerWidth)
    (density : Configuration d data.incidence.lineCount → ℝ) :
    let source := alexanderModifiedDynamicsRegularRealization
      dimension diameter Pro
    let replay := alexanderModifiedDynamicsRegularRealization
      dimension diameter (section5CausalReplayGoverning labels)
    let sourceSupport : Set (Configuration d data.incidence.lineCount) :=
      {initial |
        reducesByLabeledAssociatedTopologicalReductionCertificate
          d data epsilon tau labels (source.trajectory initial)}
    source.flowOperatorReal (associatedTransportTime data tau.1)
        (sourceSupport.indicator density) =
      replay.flowOperatorReal (associatedTransportTime data tau.1)
        (sourceSupport.indicator density) := by
  classical
  let source := alexanderModifiedDynamicsRegularRealization dimension diameter Pro
  let replay := alexanderModifiedDynamicsRegularRealization dimension diameter
    (section5CausalReplayGoverning labels)
  let time := associatedTransportTime data tau.1
  let sourceSupport : Set (Configuration d data.incidence.lineCount) :=
    {initial | reducesByLabeledAssociatedTopologicalReductionCertificate
      d data epsilon tau labels (source.trajectory initial)}
  let weighted := sourceSupport.indicator density
  have sourceSummable : Definition55FlowFiberSummable (source.flowMap time) weighted := by
    intro output
    exact summable_alexanderModifiedFlow_fiber dimension diameter Pro time weighted output
  have replaySummable : Definition55FlowFiberSummable (replay.flowMap time) weighted := by
    intro output
    exact summable_alexanderModifiedFlow_fiber dimension diameter
      (section5CausalReplayGoverning labels) time weighted output
  exact definition55FlowOperator_eq_of_agrees_on_support
    sourceSupport (source.flowMap time) (replay.flowMap time)
    (fun initial member =>
      flowMap_eq_on_sourceSupport dimension diameter Pro labels onlyC tau initial member)
    weighted (fun _ outside => Set.indicator_of_notMem outside density)
    sourceSummable replaySummable

end

end Boltzmann.HardSphere.Section5AlexanderLabeledSupport
