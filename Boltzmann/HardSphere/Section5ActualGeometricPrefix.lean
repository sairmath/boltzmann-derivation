module

public import Boltzmann.Molecule.Section5ActualAllOLayerReplay
public import Boltzmann.Molecule.Definition317ActualRelativePrefixAE
public import Boltzmann.HardSphere.Definition317ActualGeometricDynamics
public import Boltzmann.Molecule.StrictPrefixOverlapLocality

/-!
# Genuine geometric prefixes of actual original mixed histories

A genuine complete O-deletion transports an actual mixed reduction to its
physical C-history. The actual C-reduction supplies a full relative
geometric prefix, and the equal closed history reads that prefix on the
ORIGINAL mixed trajectory. At strict interior queries, actual collisions
supply the original next-atom gate for the same completed subset.

This is the forward geometric implication. It does not identify arbitrary
relative witnesses with the actual prefix and does not prove the converse
gate, equality of selected flows, or geometric support existence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualGeometricPrefix
open Classical Boltzmann.Molecule MeasureTheory
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

/-- On ONE original physical-initial conull set, every actual named mixed
reduction has a genuine deleted-C geometric prefix at every CLOSED query.
The SAME completed subset accepts every actual pair collision strictly
before the horizon. All original particles, end statuses and layers are
retained; no fullness or relative-embedding uniqueness is assumed. -/
theorem ae_actualReduction_allO_prefix_geometry
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ query : ℝ≥0, query ≤ associatedTransportTime data tau.1 →
          ∃ completed,
            Definition317GeometricPrefix (epsilon := epsilon) tau.1
              (deleted.deletion.transportNormalizedLineLabeling labels)
              (finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq) query
                (restrictTrajectory gamma query)) completed ∧
            ∀ pair : DistinctParticlePair data.incidence.lineCount,
              query < associatedTransportTime data tau.1 →
              ParticlePairCollisionAt epsilon gamma query pair →
                MoleculePrescribedGate deleted.target
                  (deleted.deletion.transportNormalizedLineLabeling labels) completed
                  (distinctLabelPairCongr (finCongr deleted.deletion.lineCount_eq) pair) := by
  let sourceWF := deleted.deletion.source_wellFormed
  let targetWF := deleted.wellFormed
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
  let selected := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  have targetGeometry := Definition317ActualRelativePrefix.ae_actualReduction_geometricPrefix
    targetWF.parentAcyclic.definition73AtomLinearization targetWF deleted.isCMolecule targetLabels
    targetWF.definition73AtomBranchPresentationFamily (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau
  have preserving : MeasurePreserving (deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume := volume_measurePreserving_piCongrLeft
        (fun _ : Fin deleted.target.incidence.lineCount => PhasePoint d) (finCongr deleted.deletion.lineCount_eq)
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest labels sourceWF.definition73AtomBranchPresentationFamily
      sourceWF.parentAcyclic.definition73AtomLinearization,
    preserving.quasiMeasurePreserving.ae targetGeometry] with initial physical geometry
  intro gamma r initialized named query bounded
  obtain ⟨_outside, actual, actualNamed, _domain, same⟩ := physical gamma r initialized named
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  let actualTrajectory := selected.trajectory targetInitial
  have horizon : associatedTransportTime data tau.1 = associatedTransportTime deleted.target tau.1 :=
    associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1
  have prefixHistory : finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq) query
      (restrictTrajectory gamma query) = restrictTrajectory actualTrajectory query := by
    funext time particle
    change gamma time.1 ((finCongr deleted.deletion.lineCount_eq).symm particle) = actualTrajectory time.1 particle
    have read := same time.1 (time.property.2.trans bounded)
      ((finCongr deleted.deletion.lineCount_eq).symm particle)
    simpa only [Equiv.apply_symm_apply] using read.symm
  refine ⟨actual.completedBefore query, ?_, ?_⟩
  · rw [prefixHistory]
    exact geometry actualTrajectory actual (selected.trajectory_zero targetInitial) actualNamed query
      (bounded.trans horizon.le)
  · intro pair before collision
    let mapped := finiteLabelTrajectoryEquiv (finCongr deleted.deletion.lineCount_eq) gamma
    have conjugacy : TrajectoryConjugate gamma mapped (finCongr deleted.deletion.lineCount_eq) := by
      intro time particle
      change gamma time particle = gamma time
        ((finCongr deleted.deletion.lineCount_eq).symm (finCongr deleted.deletion.lineCount_eq particle))
      rw [Equiv.symm_apply_apply]
    have sameHistory : TrajectoryPrefixEquivalent (associatedTransportTime data tau.1)
        mapped actualTrajectory := by
      apply trajectoryPrefixEquivalent_iff.mpr
      intro time timeBound
      funext particle
      change gamma time ((finCongr deleted.deletion.lineCount_eq).symm particle) = actualTrajectory time particle
      have read := same time timeBound ((finCongr deleted.deletion.lineCount_eq).symm particle)
      simpa only [Equiv.apply_symm_apply] using read.symm
    have actualCollision : ParticlePairCollisionAt epsilon actualTrajectory query
        (distinctLabelPairCongr (finCongr deleted.deletion.lineCount_eq) pair) := by
      obtain ⟨first, second, normal, pairEq, event⟩ := collision
      refine ⟨finCongr deleted.deletion.lineCount_eq first,
        finCongr deleted.deletion.lineCount_eq second, normal, ?_, ?_⟩
      · change Sym2.map _ pair.1 = _
        rw [pairEq, Sym2.map_mk]
      · exact (sameHistory.collisionAtPair_iff_of_lt before epsilon _ _ normal).mp
          ((conjugacy.collisionAtPair_iff epsilon query first second normal).mp event)
    have gate := (actual.section5_particlePairCollision_iff_completedBeforeGate query
      (bounded.trans horizon.le) _).mp actualCollision |>.2
    rw [actualNamed] at gate
    exact gate

/-- Actual collisions pass the TRUE geometric governing test on every
admissible history with the same closed physical prefix. The query is
strictly before the original horizon, as required to transport outgoing
collision germs. No converse rule or global selected support is claimed. -/
theorem ae_actualReduction_geometric_forward
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ query : ℝ≥0, query < associatedTransportTime data tau.1 →
          ∀ history : AdmissibleHistory d data.incidence.lineCount epsilon query,
            history.1 = restrictTrajectory gamma query →
            ∀ pair : DistinctParticlePair data.incidence.lineCount,
              ParticlePairCollisionAt epsilon gamma query pair →
                allOGeometricGoverning deleted labels tau query history pair = true := by
  filter_upwards [ae_actualReduction_allO_prefix_geometry deleted labels hd positive tau lowest]
    with initial geometry
  intro gamma r initialized named query before history same pair collision
  obtain ⟨completed, prefixGeometry, gate⟩ := geometry gamma r initialized named query before.le
  rw [allOGeometricGoverning_eq_true_iff, same]
  exact ⟨completed, prefixGeometry, gate pair before collision⟩

end
end Boltzmann.HardSphere.Section5ActualGeometricPrefix
