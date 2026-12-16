module

public import Boltzmann.HardSphere.Section5ClosedHistoryMeasurability
public import Boltzmann.HardSphere.Section5ReplayLiteralRawFiberIntegral
public import Boltzmann.Molecule.Section5ActualAllOLayerReplay
public import Boltzmann.HardSphere.Section4ActualTruncationGateAgreement

/-!
# Actual C-reduction support of the truncated dynamics

The selected trajectory has the original named C-reduction exactly when
the causal replay has it and their closed histories agree, almost everywhere.
This identifies the actual support with a null-measurable event. Terminal
contact exclusion and closed-history transport are existing dynamical results;
no geometric prescription or unproved support-measurability input is used.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.MoleculeData.WellFormed
open Classical Boltzmann.HardSphere MeasureTheory
open scoped NNReal
noncomputable section

private theorem continuousAt_of_noCollision
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {time : ℝ≥0}
    (admissible : AdmissibleTrajectory epsilon gamma)
    (noCollision : ¬ CollisionAt epsilon gamma time) (particle : Fin N) :
    ContinuousAt (fun query => gamma query particle) time := by
  apply admissible.continuousAt_particle_of_not_particleCollisionAt
  rintro ⟨other, normal, collision⟩
  exact noCollision ⟨particle, other, normal, collision⟩

/-- The original named reduction support of any actual Alexander selection
is identified using its own closed history, on one initial conull set. -/
theorem section5_ae_selectedReduction_iff_replay_and_history
    {data : MoleculeData} {d : ℕ}
    (wf : data.WellFormed) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (onlyC : data.IsCMolecule) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (Pro : ModifiedGoverningProperty d data.incidence.lineCount epsilon) :
    let selected := alexanderModifiedDynamicsRegularRealization hd positive Pro
    let replay := alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning labels)
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      (∃ r : AssociatedTopologicalReduction data epsilon (selected.trajectory initial) tau.1,
        r.lineParticleEquiv = labels) ↔
      (∃ r : AssociatedTopologicalReduction data epsilon (replay.trajectory initial) tau.1,
        r.lineParticleEquiv = labels ∧ r.absoluteClockAtomTimes ∈
          definition73RealAssociatedTimeDomain data.layers tau) ∧
      TrajectoryPrefixEquivalent (associatedTransportTime data tau.1)
        (replay.trajectory initial) (selected.trajectory initial) := by
  let selected := alexanderModifiedDynamicsRegularRealization hd positive Pro
  let replay := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) labels)
  let aeSelected : ModifiedDynamicsAERealization epsilon Pro :=
    ⟨selected.exceptional, selected.exceptional_null, selected.certificate⟩
  let horizon := associatedTransportTime data tau.1
  have finite : ∀ initial (outside : initial ∉ aeSelected.exceptional),
      (collisionTimesUpTo epsilon
        (aeSelected.certificate initial outside).trajectory horizon).Finite := by
    intro initial outside
    exact ((selected.certificate initial outside).regularTrajectoryOn_of_notMem_exceptional
      outside horizon).collisionTimesFinite
  have physical := AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    (AllODeletion.done data wf onlyC) hd positive tau lowest labels
    wf.definition73AtomBranchPresentationFamily wf.parentAcyclic.definition73AtomLinearization
  filter_upwards [physical,
    measure_eq_zero_iff_ae_notMem.mp selected.exceptional_null,
    measure_eq_zero_iff_ae_notMem.mp replay.exceptional_null,
    aeSelected.ae_allTrajectories_noCollisionAt_query_of_finiteCollisions
      (M := data.incidence) (lt_of_lt_of_le (by decide : 0 < 2) hd) positive horizon finite]
    with initial reader selectedGood replayGood excludes
  have selectedEq : selected.trajectory initial = (selected.certificate initial selectedGood).trajectory :=
    selected.extendTrajectory_eq_certificate _ selectedGood
  have replayEq : replay.trajectory initial = (replay.certificate initial replayGood).trajectory :=
    replay.extendTrajectory_eq_certificate _ replayGood
  have atQuery : selected.trajectory initial horizon = aeSelected.flowMap horizon initial := by
    rw [selectedEq]
    exact (aeSelected.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) horizon initial selectedGood).symm
  constructor
  · rintro ⟨r, named⟩
    obtain ⟨_outside, actual, actualNamed, actualDomain, same⟩ :=
      reader (selected.trajectory initial) r (selected.trajectory_zero initial) named
    refine ⟨⟨actual, actualNamed, actualDomain⟩, ?_⟩
    apply trajectoryPrefixEquivalent_iff.mpr
    intro query bounded
    exact funext (same query bounded)
  · rintro ⟨⟨source, named, _domain⟩, history⟩
    have sourceAdmissible : AdmissibleTrajectory epsilon (replay.trajectory initial) := by
      rw [replayEq]
      exact (replay.certificate initial replayGood).admissible
    have targetAdmissible : AdmissibleTrajectory epsilon (selected.trajectory initial) := by
      rw [selectedEq]
      exact (selected.certificate initial selectedGood).admissible
    have targetMotion : FreeFlightTrajectory epsilon (selected.trajectory initial) := by
      rw [selectedEq]
      exact (selected.certificate initial selectedGood).freeFlightTrajectory
    have noSource : ¬ CollisionAt epsilon (replay.trajectory initial) horizon :=
      excludes _ (((trajectoryPrefixEquivalent_iff.mp history) horizon le_rfl).trans atQuery)
    have noTarget : ¬ CollisionAt epsilon (selected.trajectory initial) horizon := excludes _ atQuery
    have noOverlap : IsEmpty data.incidence.OverlapAtom := by
      refine ⟨fun atom => ?_⟩
      have impossible := (onlyC atom.1).symm.trans atom.2
      cases impossible
    let target := source.transportClosedHistoryOfNoOverlapAtoms history
      (continuousAt_of_noCollision sourceAdmissible noSource)
      (continuousAt_of_noCollision targetAdmissible noTarget) noSource noTarget noOverlap
      (admissibleTrajectoryOn_of_admissibleTrajectory targetAdmissible targetMotion
        (associatedReductionTimeWindow data tau.1))
    refine ⟨target, ?_⟩
    have sameLabels : target.lineParticleEquiv = source.lineParticleEquiv := by
      apply Equiv.ext
      intro line
      exact source.transportClosedHistoryOfNoOverlapAtoms_particle history _ _
        noSource noTarget noOverlap _
        (data.incidence.maximalOvSegmentOf (wf.lineEndWellFormed.bottomEndOf line).1)
    exact sameLabels.trans named

/-- Null measurability of the actual truncated trajectory's original named
C-reduction support, with all dynamical and measurability inputs proved. -/
theorem section5_nullMeasurableSet_actualTruncatedReductionSupport
    {data : MoleculeData} {d : ℕ}
    (wf : data.WellFormed) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (onlyC : data.IsCMolecule) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) :
    NullMeasurableSet {initial | ∃ r : AssociatedTopologicalReduction data epsilon
      ((alexanderModifiedDynamicsRegularRealization hd positive
        (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).trajectory initial) tau.1,
      r.lineParticleEquiv = labels}
      (volume : Measure (Configuration d data.incidence.lineCount)) := by
  let selected := alexanderModifiedDynamicsRegularRealization hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma :
      ModifiedGoverningProperty d data.incidence.lineCount epsilon)
  let replay := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) labels)
  have replaySupport := wf.section5_nullMeasurableSet_alexanderReplayReductionSupport
    hd lowest labels wf.definition73AtomBranchPresentationFamily tau positive onlyC
    (definition73RealAssociatedTimeDomain data.layers tau) (fun _ member => member)
    wf.parentAcyclic.definition73AtomLinearization
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau)
  have selectedMeasurable (query : ℝ≥0) : AEMeasurable (selected.flowMap query) volume := by
    change AEMeasurable ((alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query) volume
    rw [section4Causal_flowMap_eq_alexanderTruncated]
    exact aemeasurable_alexanderTruncatedHistoryFlowMap hd positive capPositive query
  have history := nullMeasurableSet_trajectoryPrefixEquivalent volume
    replay.trajectory selected.trajectory
    (aemeasurable_section5CausalReplayFlowMap wf hd positive labels) selectedMeasurable
    (replay.ae_admissible_extendTrajectory _) (selected.ae_admissible_extendTrajectory _)
    (associatedTransportTime data tau.1)
  apply (replaySupport.inter history).congr
  filter_upwards [wf.section5_ae_selectedReduction_iff_replay_and_history hd positive onlyC
    lowest labels tau (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)]
    with initial agrees
  exact propext agrees.symm

end
end Boltzmann.Molecule.MoleculeData.WellFormed
