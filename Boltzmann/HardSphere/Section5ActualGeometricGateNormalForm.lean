module

public import Boltzmann.Molecule.Definition317GeometricGateNormalForm
public import Boltzmann.HardSphere.Section5ActualGeometricEarlyCoverage

/-!
# Exact original mixed-history geometric gate and its excess-contact test

ONE original-input conull set and ONE actual named globally admissible
C-reader give the literal geometric gate as actual gate OR its original
initial-past residual. At a physical precollisional contact, geometric
acceptance without an actual collision is EXACTLY residual acceptance
without actual gate acceptance. No residual is excluded or assumed absent.
This gives the original gate comparison required for subsequent whole/piece
compatibility, without strengthening it to all-atom identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualGeometricGateNormalForm
open Classical Boltzmann.Molecule MeasureTheory
open Definition317GeometricGateNormalForm
open scoped NNReal
noncomputable section

/-- The original geometric gate and excess-contact criterion on ONE
original mixed-input conull set after ONE fixed genuine actual C-reader,
before all queries, matching admissible histories and physical pairs.
The residual is a defined original geometric witness, not a new hypothesis. -/
theorem ae_actualReduction_allO_gate_normal_form
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∃ (targetGamma : RawTrajectory d deleted.target.incidence.lineCount)
          (actual : AssociatedTopologicalReduction deleted.target epsilon targetGamma tau.1),
          targetGamma 0 = deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial ∧
          AdmissibleTrajectory epsilon targetGamma ∧
          actual.lineParticleEquiv = deleted.deletion.transportNormalizedLineLabeling labels ∧
          (∀ time ≤ associatedTransportTime data tau.1, ∀ particle,
            targetGamma time (finCongr deleted.deletion.lineCount_eq particle) = gamma time particle) ∧
          ∀ query : ℝ≥0, query ≤ associatedTransportTime data tau.1 →
            ∀ (history : AdmissibleHistory d deleted.target.incidence.lineCount epsilon query),
              history.1 = finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq)
                query (restrictTrajectory gamma query) →
              ∀ pair : DistinctParticlePair deleted.target.incidence.lineCount,
                let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
                let actualGate := MoleculePrescribedGate deleted.target targetLabels (actual.completedBefore query) pair
                (definition317GeometricGoverning tau.1 targetLabels query history pair = true ↔
                  actualGate ∨ InitialPastResidual targetLabels actual query pair) ∧
                (ParticlePairPrecollisionalAt epsilon targetGamma query pair →
                  ((definition317GeometricGoverning tau.1 targetLabels query history pair = true ∧
                    ¬ ParticlePairCollisionAt epsilon targetGamma query pair) ↔
                    InitialPastResidual targetLabels actual query pair ∧ ¬ actualGate)) := by
  let sourceWF := deleted.deletion.source_wellFormed
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
  let selected := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  have normalForm := ae_actualReduction_geometric_gate_iff deleted.wellFormed deleted.isCMolecule targetLabels
    (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau
  have preserving : MeasurePreserving (deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume := volume_measurePreserving_piCongrLeft
        (fun _ : Fin deleted.target.incidence.lineCount => PhasePoint d) (finCongr deleted.deletion.lineCount_eq)
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest labels sourceWF.definition73AtomBranchPresentationFamily
      sourceWF.parentAcyclic.definition73AtomLinearization,
    preserving.quasiMeasurePreserving.ae normalForm] with initial physical normal
  intro gamma r initialized named
  obtain ⟨outside, actual, actualNamed, _domain, same⟩ := physical gamma r initialized named
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  let targetGamma := selected.trajectory targetInitial
  have admissible : AdmissibleTrajectory epsilon targetGamma := by
    have certificateEq : targetGamma = (selected.certificate targetInitial outside).trajectory :=
      selected.extendTrajectory_eq_certificate (fun state _ => state) outside
    rw [certificateEq]
    exact (selected.certificate targetInitial outside).admissible
  refine ⟨targetGamma, actual, selected.trajectory_zero targetInitial, admissible, actualNamed, same, ?_⟩
  intro query bounded history sameHistory pair
  have targetBound := bounded.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).le
  have prefixHistory : finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq) query
      (restrictTrajectory gamma query) = restrictTrajectory targetGamma query := by
    funext time particle
    change gamma time.1 ((finCongr deleted.deletion.lineCount_eq).symm particle) = targetGamma time.1 particle
    have read := same time.1 (time.property.2.trans bounded)
      ((finCongr deleted.deletion.lineCount_eq).symm particle)
    simpa only [Equiv.apply_symm_apply] using read.symm
  have gateRead := normal targetGamma actual (selected.trajectory_zero targetInitial) actualNamed admissible
    query targetBound history (sameHistory.trans prefixHistory) pair
  refine ⟨gateRead, ?_⟩
  intro precollisional
  have actualRead := actual.section5_particlePairCollision_iff_completedBeforeGate query targetBound pair
  rw [actualNamed] at actualRead
  constructor
  · rintro ⟨accepted, noCollision⟩
    have noGate : ¬ MoleculePrescribedGate deleted.target targetLabels (actual.completedBefore query) pair :=
      fun gate => noCollision (actualRead.mpr ⟨precollisional, gate⟩)
    exact ⟨(gateRead.mp accepted).resolve_left noGate, noGate⟩
  · rintro ⟨residual, noGate⟩
    exact ⟨gateRead.mpr (Or.inr residual), fun collision => noGate (actualRead.mp collision).2⟩

end
end Boltzmann.HardSphere.Section5ActualGeometricGateNormalForm
