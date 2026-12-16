module

public import Boltzmann.HardSphere.Section5ActualGeometricGateNormalForm
public import Boltzmann.HardSphere.Section5ActualGeometricBoundary
public import Boltzmann.HardSphere.Definition322323GeometricDynamicsIntegral

/-!
# No excess geometric contact on the genuine selected support

The actual geometric realization's own certificate, outside its pulled-back
physical exceptional set, supplies the collision law. On its EXISTING
original mixed support the fixed actual C-reader has the same closed
history. Strict interior collision germs transfer through that history;
terminal rejection instead follows from full-history absorption.

Consequently the initial-past residual can only accept a precollisional
pair already accepted by the actual gate. The residual itself is retained.
This is a necessary property of genuine support, not a construction of
whole support from piece supports or an identification of the two flows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricSupportedGate
open Classical Boltzmann.Molecule MeasureTheory
open Definition317GeometricGateNormalForm Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

/-- ONE original-input conull set gives ONE actual named admissible
C-reader on the genuine selected geometric support, before ALL closed
queries and pairs. At every precollisional contact the residual implies
the actual gate, and the literal geometric and actual gates agree.
No assertion excludes the residual at an actual accepted collision. -/
theorem ae_geometricSupport_gate_compatibility
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      initial ∈ geometricReductionSupport deleted labels hd positive tau →
      ∃ (targetGamma : RawTrajectory d deleted.target.incidence.lineCount)
        (actual : AssociatedTopologicalReduction deleted.target epsilon targetGamma tau.1),
        targetGamma 0 = deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial ∧
        AdmissibleTrajectory epsilon targetGamma ∧
        actual.lineParticleEquiv = deleted.deletion.transportNormalizedLineLabeling labels ∧
        (∀ time ≤ associatedTransportTime data tau.1, ∀ particle,
          targetGamma time (finCongr deleted.deletion.lineCount_eq particle) =
            geometricAllOTrajectory deleted labels hd positive tau initial time particle) ∧
        ∀ query : ℝ≥0, query ≤ associatedTransportTime data tau.1 →
          ∀ pair : DistinctParticlePair deleted.target.incidence.lineCount,
            ParticlePairPrecollisionalAt epsilon targetGamma query pair →
            let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
            let actualGate := MoleculePrescribedGate deleted.target targetLabels (actual.completedBefore query) pair
            (InitialPastResidual targetLabels actual query pair → actualGate) ∧
            ∀ history : AdmissibleHistory d deleted.target.incidence.lineCount epsilon query,
              history.1 = restrictTrajectory targetGamma query →
              (definition317GeometricGoverning tau.1 targetLabels query history pair = true ↔ actualGate) := by
  let sourceWF := deleted.deletion.source_wellFormed
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
  let selected := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  let geometric := alexanderModifiedDynamicsRegularRealization hd positive
    (definition317GeometricGoverning (d := d) (epsilon := epsilon) tau.1 targetLabels)
  have preserving : MeasurePreserving (deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume := volume_measurePreserving_piCongrLeft
        (fun _ : Fin deleted.target.incidence.lineCount => PhasePoint d) (finCongr deleted.deletion.lineCount_eq)
  have normalForm := ae_actualReduction_geometric_gate_iff deleted.wellFormed deleted.isCMolecule targetLabels
    (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau
  have generic := measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderDynamicalExceptionalSet (d := d) (N := deleted.target.incidence.lineCount) positive)
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest labels sourceWF.definition73AtomBranchPresentationFamily
      sourceWF.parentAcyclic.definition73AtomLinearization,
    preserving.quasiMeasurePreserving.ae normalForm,
    preserving.quasiMeasurePreserving.ae generic] with initial physical normal geometricOutside
  rintro ⟨original, originalNamed⟩
  obtain ⟨outside, actual, actualNamed, domain, same⟩ := physical
    (geometricAllOTrajectory deleted labels hd positive tau initial) original
    (geometricAllOTrajectory_zero deleted labels hd positive tau initial) originalNamed
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  let targetGamma := selected.trajectory targetInitial
  have admissible : AdmissibleTrajectory epsilon targetGamma := by
    have certificateEq : targetGamma = (selected.certificate targetInitial outside).trajectory :=
      selected.extendTrajectory_eq_certificate (fun state _ => state) outside
    rw [certificateEq]
    exact (selected.certificate targetInitial outside).admissible
  have good : targetInitial ∉ geometric.exceptional := geometricOutside
  let certificate := geometric.certificate targetInitial good
  have certificateEq : geometric.trajectory targetInitial = certificate.trajectory :=
    geometric.extendTrajectory_eq_certificate (fun state _ => state) good
  have sameClosed : TrajectoryPrefixEquivalent (associatedTransportTime data tau.1)
      targetGamma certificate.trajectory := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro time bounded
    funext particle
    have read := same time bounded ((finCongr deleted.deletion.lineCount_eq).symm particle)
    change targetGamma time (finCongr deleted.deletion.lineCount_eq
      ((finCongr deleted.deletion.lineCount_eq).symm particle)) =
      geometric.trajectory targetInitial time (finCongr deleted.deletion.lineCount_eq
        ((finCongr deleted.deletion.lineCount_eq).symm particle)) at read
    simpa only [Equiv.apply_symm_apply, certificateEq] using read
  refine ⟨targetGamma, actual, selected.trajectory_zero targetInitial, admissible, actualNamed, same, ?_⟩
  intro query bounded pair precollisional
  have targetBound := bounded.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).le
  have residualGate : InitialPastResidual targetLabels actual query pair →
      MoleculePrescribedGate deleted.target targetLabels (actual.completedBefore query) pair := by
    rintro ⟨completed, geometry, atom, ready, atPair, _initialPast⟩
    rcases lt_or_eq_of_le bounded with before | terminal
    · have historyEq : (certificate.history query).1 = restrictTrajectory targetGamma query := by
        funext time particle
        exact congrFun ((trajectoryPrefixEquivalent_iff.mp sameClosed)
          time.1 (time.property.2.trans bounded)) particle |>.symm
      have accepted : definition317GeometricGoverning tau.1 targetLabels query
          (certificate.history query) pair = true := by
        apply (definition317GeometricGoverning_eq_true_iff tau.1 targetLabels query
          (certificate.history query) pair).mpr
        exact ⟨completed, historyEq ▸ geometry, atom, ready, atPair⟩
      have atQuery := (trajectoryPrefixEquivalent_iff.mp sameClosed) query bounded
      have geometricPrecollision : ParticlePairPrecollisionalAt epsilon certificate.trajectory query pair := by
        simpa only [ParticlePairPrecollisionalAt, PrecollisionalAt, atQuery] using precollisional
      have occurred := (certificate.pairCollision_iff query pair).mpr ⟨geometricPrecollision, accepted⟩
      obtain ⟨first, second, direction, pairEq, collision⟩ := occurred
      have actualCollision : ParticlePairCollisionAt epsilon targetGamma query pair :=
        ⟨first, second, direction, pairEq,
          (sameClosed.collisionAtPair_iff_of_lt before epsilon first second direction).mpr collision⟩
      have gate := (actual.section5_particlePairCollision_iff_completedBeforeGate query targetBound pair).mp
        actualCollision |>.2
      simpa only [actualNamed] using gate
    · have full := Definition317GeometricPrefixBoundaryRigidity.completed_eq_univ_at_terminal
        admissible actual deleted.isCMolecule domain
        (terminal.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1)) geometry
      exact False.elim (ready.2.1 (full ▸ Finset.mem_univ atom))
  refine ⟨residualGate, ?_⟩
  intro history historyEq
  have normalRead := normal targetGamma actual (selected.trajectory_zero targetInitial) actualNamed admissible
    query targetBound history historyEq pair
  exact normalRead.trans ⟨fun accepted => accepted.elim id residualGate, Or.inl⟩

end
end Boltzmann.HardSphere.Section5GeometricSupportedGate
