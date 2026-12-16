module

public import Boltzmann.Molecule.Definition317GeometricPrefixBoundaryRigidity
public import Boltzmann.HardSphere.Section5ActualGeometricEarlyCoverage

/-!
# Genuine geometric boundary laws on actual original mixed histories

The actual complete O-deletion reader has a global physical certificate.
Its SAME closed history transports extremal prefix rigidity back to the
original mixed trajectory. Terminal rejection needs no future-germ
comparison. The empty-past reverse law uses strict interior queries when
transporting actual collision germs back to the original path.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualGeometricBoundary
open Classical Boltzmann.Molecule MeasureTheory
open Definition317GeometricPrefixBoundaryRigidity Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

/-- On ONE original-input conull set, EVERY geometric prefix on the closed
terminal history of an actual named mixed reduction contains ALL atoms of
the genuine all-O target. This includes arbitrary relative embeddings. -/
theorem ae_actualReduction_allO_terminal_full
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ completed : AtomSubmolecule deleted.target,
          Definition317GeometricPrefix (epsilon := epsilon) tau.1
            (deleted.deletion.transportNormalizedLineLabeling labels)
            (finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq)
              (associatedTransportTime data tau.1)
              (restrictTrajectory gamma (associatedTransportTime data tau.1))) completed →
            completed = Finset.univ := by
  let sourceWF := deleted.deletion.source_wellFormed
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
  let selected := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest labels sourceWF.definition73AtomBranchPresentationFamily
      sourceWF.parentAcyclic.definition73AtomLinearization] with initial physical
  intro gamma r initialized named completed geometry
  obtain ⟨outside, actual, _actualNamed, domain, same⟩ := physical gamma r initialized named
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  let actualTrajectory := selected.trajectory targetInitial
  have actualAdmissible : AdmissibleTrajectory epsilon actualTrajectory := by
    have certificateEq : actualTrajectory = (selected.certificate targetInitial outside).trajectory :=
      selected.extendTrajectory_eq_certificate (fun state _ => state) outside
    rw [certificateEq]
    exact (selected.certificate targetInitial outside).admissible
  have prefixHistory : finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq)
      (associatedTransportTime data tau.1)
      (restrictTrajectory gamma (associatedTransportTime data tau.1)) =
        restrictTrajectory actualTrajectory (associatedTransportTime data tau.1) := by
    funext time particle
    change gamma time.1 ((finCongr deleted.deletion.lineCount_eq).symm particle) = actualTrajectory time.1 particle
    have read := same time.1 time.property.2 ((finCongr deleted.deletion.lineCount_eq).symm particle)
    simpa only [Equiv.apply_symm_apply] using read.symm
  rw [prefixHistory] at geometry
  exact completed_eq_univ_at_terminal actualAdmissible actual deleted.isCMolecule domain
    (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1) geometry

/-- The genuine all-O geometric rule rejects EVERY pair on the closed
terminal history of every actual named original reduction, on ONE original
input conull set. No endpoint collision or outgoing-germ claim is needed. -/
theorem ae_actualReduction_geometric_terminal_false
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ history : AdmissibleHistory d data.incidence.lineCount epsilon
            (associatedTransportTime data tau.1),
          history.1 = restrictTrajectory gamma (associatedTransportTime data tau.1) →
          ∀ pair : DistinctParticlePair data.incidence.lineCount,
            allOGeometricGoverning deleted labels tau _ history pair = false := by
  filter_upwards [ae_actualReduction_allO_terminal_full deleted labels hd positive tau lowest]
    with initial terminalFull
  intro gamma r initialized named history sameHistory pair
  cases decision : allOGeometricGoverning deleted labels tau _ history pair
  · rfl
  · obtain ⟨completed, geometry, atom, ready, _pairOn⟩ :=
      (allOGeometricGoverning_eq_true_iff deleted labels tau _ history pair).mp decision
    rw [sameHistory] at geometry
    have full := terminalFull gamma r initialized named completed geometry
    exact False.elim (ready.2.1 (full ▸ Finset.mem_univ atom))

/-- On an actual original mixed history before its first physical collision,
geometric acceptance plus precollision forces a genuine collision. The
strict horizon bound is retained for the actual outgoing-germ readback.
This does not assert the reverse implication after a nonempty history. -/
theorem ae_actualReduction_geometric_reverse_of_no_strict_past
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ query : ℝ≥0, query < associatedTransportTime data tau.1 →
          (∀ time < query, ¬ CollisionAt epsilon gamma time) →
          ∀ history : AdmissibleHistory d data.incidence.lineCount epsilon query,
            history.1 = restrictTrajectory gamma query →
            ∀ pair : DistinctParticlePair data.incidence.lineCount,
              ParticlePairPrecollisionalAt epsilon gamma query pair →
              allOGeometricGoverning deleted labels tau query history pair = true →
              ParticlePairCollisionAt epsilon gamma query pair := by
  let sourceWF := deleted.deletion.source_wellFormed
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
  let selected := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest labels sourceWF.definition73AtomBranchPresentationFamily
      sourceWF.parentAcyclic.definition73AtomLinearization] with initial physical
  intro gamma r initialized named query before noPast history sameHistory pair precollisional enabled
  obtain ⟨outside, actual, actualNamed, _domain, same⟩ := physical gamma r initialized named
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  let actualTrajectory := selected.trajectory targetInitial
  have actualAdmissible : AdmissibleTrajectory epsilon actualTrajectory := by
    have certificateEq : actualTrajectory = (selected.certificate targetInitial outside).trajectory :=
      selected.extendTrajectory_eq_certificate (fun state _ => state) outside
    rw [certificateEq]
    exact (selected.certificate targetInitial outside).admissible
  let mapped := finiteLabelTrajectoryEquiv (finCongr deleted.deletion.lineCount_eq) gamma
  have conjugacy : TrajectoryConjugate gamma mapped (finCongr deleted.deletion.lineCount_eq) := by
    intro time particle
    change gamma time particle = gamma time
      ((finCongr deleted.deletion.lineCount_eq).symm (finCongr deleted.deletion.lineCount_eq particle))
    rw [Equiv.symm_apply_apply]
  have sameWhole : TrajectoryPrefixEquivalent (associatedTransportTime data tau.1)
      mapped actualTrajectory := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro time timeBound
    funext particle
    change gamma time ((finCongr deleted.deletion.lineCount_eq).symm particle) = actualTrajectory time particle
    have read := same time timeBound ((finCongr deleted.deletion.lineCount_eq).symm particle)
    simpa only [Equiv.apply_symm_apply] using read.symm
  have actualNoPast : ∀ time < query, ¬ CollisionAt epsilon actualTrajectory time := by
    intro time prior collision
    obtain ⟨first, second, normal, event⟩ := collision
    have mappedEvent := (sameWhole.collisionAtPair_iff_of_lt (prior.trans before)
      epsilon first second normal).mpr event
    have sourceEvent := (conjugacy.collisionAtPair_iff epsilon time
      ((finCongr deleted.deletion.lineCount_eq).symm first)
      ((finCongr deleted.deletion.lineCount_eq).symm second) normal).mpr
        (by simpa only [Equiv.apply_symm_apply] using mappedEvent)
    exact noPast time prior ⟨_, _, normal, sourceEvent⟩
  have prefixHistory : finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq) query
      (restrictTrajectory gamma query) = restrictTrajectory actualTrajectory query := by
    funext time particle
    exact congrFun ((trajectoryPrefixEquivalent_iff.mp sameWhole) time.1
      (time.property.2.trans before.le)) particle
  obtain ⟨completed, geometry, gate⟩ :=
    (allOGeometricGoverning_eq_true_iff deleted labels tau query history pair).mp enabled
  rw [sameHistory, prefixHistory] at geometry
  have empty := completed_eq_empty_of_no_strict_past actualAdmissible actualNoPast geometry
  have actualEmpty : actual.completedBefore query = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro atom retained
    have past : actual.events.eventTime atom < query := by
      simpa only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and] using retained
    let event := actual.events.collisionEquiv ⟨atom, deleted.isCMolecule atom⟩
    have eventTime : event.time = actual.events.eventTime atom :=
      (actual.events.collision_time ⟨atom, deleted.isCMolecule atom⟩).symm
    exact actualNoPast event.time (eventTime ▸ past) event.collisionAt
  have actualPre : ParticlePairPrecollisionalAt epsilon actualTrajectory query
      (distinctLabelPairCongr (finCongr deleted.deletion.lineCount_eq) pair) := by
    obtain ⟨first, second, normal, pairEq, pre⟩ := precollisional
    refine ⟨finCongr deleted.deletion.lineCount_eq first,
      finCongr deleted.deletion.lineCount_eq second, normal, ?_, ?_⟩
    · change Sym2.map _ pair.1 = _
      rw [pairEq, Sym2.map_mk]
    · refine ⟨fun equal => pre.1 ((finCongr deleted.deletion.lineCount_eq).injective equal), ?_⟩
      have firstRead : actualTrajectory query (finCongr deleted.deletion.lineCount_eq first) =
          gamma query first := same query before.le first
      have secondRead : actualTrajectory query (finCongr deleted.deletion.lineCount_eq second) =
          gamma query second := same query before.le second
      rw [firstRead, secondRead]
      exact pre.2
  have actualCollision := (actual.section5_particlePairCollision_iff_completedBeforeGate query
    (before.le.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).le) _).mpr
      ⟨actualPre, by simpa only [actualNamed, actualEmpty, empty] using gate⟩
  obtain ⟨first, second, normal, pairEq, event⟩ := actualCollision
  refine ⟨(finCongr deleted.deletion.lineCount_eq).symm first,
    (finCongr deleted.deletion.lineCount_eq).symm second, normal, ?_, ?_⟩
  · have mappedPair := congrArg (Sym2.map (finCongr deleted.deletion.lineCount_eq).symm) pairEq
    change Sym2.map (finCongr deleted.deletion.lineCount_eq).symm
      (Sym2.map (finCongr deleted.deletion.lineCount_eq) pair.1) = _ at mappedPair
    simpa only [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id', Sym2.map_mk, id_eq] using mappedPair
  · apply (conjugacy.collisionAtPair_iff epsilon query _ _ normal).mpr
    simpa only [Equiv.apply_symm_apply] using
      (sameWhole.collisionAtPair_iff_of_lt before epsilon first second normal).mpr event

end
end Boltzmann.HardSphere.Section5ActualGeometricBoundary
