module

public import Boltzmann.HardSphere.Section5AllOReplayReduction
public import Boltzmann.HardSphere.Section5ActualGeometricBoundary
public import Boltzmann.HardSphere.Definition322323GeometricDynamicsIntegral
public import Boltzmann.Molecule.AssociatedReductionStrictDomainBoundary

/-!
# The complete original mixed reduction on the selected geometric history

The existing original mixed replay theorem constructs a genuine reduction
with the SAME original atom clocks in the strict domain. Its actual global
certificate supplies admissibility. The selected geometric certificate and
the proved terminal rejection supply the other terminal noncollision.
Thus existing closed-history transport applies with real phase continuity,
retaining every original C/O event, overlap pair, particle and atom clock.
Closed history is an explicit intermediate input, supplied by the proved
original full-piece construction in the final forward support consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5SelectedGeometricMixedSupport
open Classical Boltzmann.Molecule MeasureTheory
open Definition322323GeometricDynamicsIntegral Definition317ActualGeometricDynamics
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

/-- On ONE original physical conull set, an actual named mixed reduction
and its identified selected closed history produce an actual reduction
on the selected geometric path with all ORIGINAL absolute atom clocks.
No global admissibility of the arbitrary source history, terminal condition,
selected support or semantic certificate is a premise. -/
theorem ae_actualReduction_selected_geometric_reduction_of_closed_history
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (actual : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → actual.lineParticleEquiv = labels →
        TrajectoryPrefixEquivalent (associatedTransportTime data tau.1)
          (geometricAllOTrajectory deleted labels hd positive tau initial) gamma →
        ∃ selected : AssociatedTopologicalReduction data epsilon
            (geometricAllOTrajectory deleted labels hd positive tau initial) tau.1,
          selected.lineParticleEquiv = labels ∧
          selected.absoluteClockAtomTimes = actual.absoluteClockAtomTimes := by
  let sourceWF := deleted.deletion.source_wellFormed
  let presentations := sourceWF.definition73AtomBranchPresentationFamily
  let schedule := sourceWF.parentAcyclic.definition73AtomLinearization
  let old := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon)
      (deleted.deletion.transportNormalizedLineLabeling labels))
  let geometric := geometricRealization deleted labels hd positive tau
  filter_upwards
    [deleted.deletion.section5_ae_initial_labeledReduction_iff_allOReplay
      hd lowest labels presentations tau positive schedule,
     AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
      deleted.deletion hd positive tau lowest labels presentations schedule,
     schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
      sourceWF.linePathWellFormed presentations
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau,
     Section5ActualGeometricBoundary.ae_actualReduction_geometric_terminal_false
      deleted labels hd positive tau lowest,
     measure_eq_zero_iff_ae_notMem.mp
       (volume_alexanderDynamicalExceptionalSet (d := d)
         (N := data.incidence.lineCount) positive)]
    with initial replayExists replayHistory generic terminalReject outside
  intro gamma actual initialized named selectedHistory
  have domain := (generic gamma actual initialized).2.1
  obtain ⟨oldActual, oldNamed, oldTimes, oldDomain⟩ :=
    (replayExists {times | times = actual.absoluteClockAtomTimes ∧
      times ∈ definition73RealAssociatedTimeDomain data.layers tau}).mp
      ⟨gamma, actual, initialized, named, rfl, domain⟩
  obtain ⟨oldOutside, _targetActual, _targetNamed, _targetDomain, same⟩ :=
    replayHistory gamma actual initialized named
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  let replay : RawTrajectory d data.incidence.lineCount :=
    fun time particle => old.trajectory targetInitial time (finCongr deleted.deletion.lineCount_eq particle)
  have oldGood : targetInitial ∉ old.exceptional := oldOutside
  have geometricGood : initial ∉ geometric.exceptional := outside
  let oldCertificate := old.certificate targetInitial oldGood
  let certificate := geometric.certificate initial geometricGood
  have oldSelected : old.trajectory targetInitial = oldCertificate.trajectory :=
    old.extendTrajectory_eq_certificate (fun state _ => state) oldGood
  have oldAdmissible : AdmissibleTrajectory epsilon (old.trajectory targetInitial) := by
    rw [oldSelected]
    exact oldCertificate.admissible
  have conjugation : TrajectoryConjugate replay (old.trajectory targetInitial)
      (finCongr deleted.deletion.lineCount_eq) := fun _ _ => rfl
  have replayAdmissible : AdmissibleTrajectory epsilon replay :=
    conjugation.symm.admissibleTrajectory_map oldAdmissible
  have selectedEq : geometricAllOTrajectory deleted labels hd positive tau initial =
      certificate.trajectory :=
    (geometricAllOTrajectory_eq deleted labels hd positive tau initial).trans
      (geometric.extendTrajectory_eq_certificate (fun state _ => state) geometricGood)
  have selectedShared : TrajectoryPrefixEquivalent (associatedTransportTime data tau.1)
      certificate.trajectory gamma := by
    rwa [selectedEq] at selectedHistory
  have replayShared : TrajectoryPrefixEquivalent (associatedTransportTime data tau.1) replay gamma := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro query bounded
    exact funext (same query bounded)
  have history : TrajectoryPrefixEquivalent (associatedTransportTime data tau.1)
      replay certificate.trajectory := replayShared.trans selectedShared.symm
  have noSource : ¬ CollisionAt epsilon replay (associatedTransportTime data tau.1) :=
    oldActual.noCollisionAt_associatedHorizon_of_realDomain oldDomain
  have terminalHistory : (certificate.history (associatedTransportTime data tau.1)).1 =
      restrictTrajectory gamma (associatedTransportTime data tau.1) := by
    funext time particle
    exact congrFun ((trajectoryPrefixEquivalent_iff.mp selectedShared) time.1 time.2.2) particle
  have noTarget : ¬ CollisionAt epsilon certificate.trajectory (associatedTransportTime data tau.1) := by
    rintro ⟨first, second, normal, event⟩
    let pair := distinctParticlePair first second event.precollisional.1
    have occurrence : ParticlePairCollisionAt epsilon certificate.trajectory
        (associatedTransportTime data tau.1) pair := ⟨first, second, normal, rfl, event⟩
    have accepted := ((certificate.pairCollision_iff _ pair).mp occurrence).2
    have rejected := terminalReject gamma actual initialized named
      (certificate.history (associatedTransportTime data tau.1)) terminalHistory pair
    exact Bool.noConfusion (rejected.symm.trans accepted)
  have overlapsStrict : ∀ atom : data.incidence.OverlapAtom,
      (oldActual.events.overlapEmbedding atom).time < associatedTransportTime data tau.1 := by
    intro atom
    rw [← oldActual.events.overlap_time]
    exact oldActual.eventTime_lt_associatedHorizon_of_realDomain oldDomain atom.1
  have sourceContinuous := continuousAt_of_noCollision replayAdmissible noSource
  have targetContinuous := continuousAt_of_noCollision certificate.admissible noTarget
  have targetAdmissible := admissibleTrajectoryOn_of_admissibleTrajectory
    certificate.admissible certificate.freeFlightTrajectory (associatedReductionTimeWindow data tau.1)
  let reduction := oldActual.transportClosedHistoryOfStrictOverlaps history
    sourceContinuous targetContinuous noSource noTarget overlapsStrict targetAdmissible
  have reductionNamed : reduction.lineParticleEquiv = labels := by
    have retained : reduction.lineParticleEquiv = oldActual.lineParticleEquiv := by
      apply Equiv.ext
      intro line
      exact oldActual.transportClosedHistoryOfStrictOverlaps_particle history sourceContinuous
        targetContinuous noSource noTarget overlapsStrict targetAdmissible
        (data.incidence.maximalOvSegmentOf (sourceWF.lineEndWellFormed.bottomEndOf line).1)
    exact retained.trans oldNamed
  have reductionTimes : reduction.absoluteClockAtomTimes = actual.absoluteClockAtomTimes :=
    oldTimes
  rw [selectedEq]
  exact ⟨reduction, reductionNamed, reductionTimes⟩

end
end Boltzmann.HardSphere.Section5SelectedGeometricMixedSupport
