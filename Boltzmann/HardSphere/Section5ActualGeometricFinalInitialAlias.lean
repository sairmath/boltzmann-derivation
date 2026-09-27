import Boltzmann.Molecule.Definition317RelativeFinalInitialAlias
import Boltzmann.HardSphere.Section5ActualGeometricEarlyCoverage

/-!
# Original mixed-history residual gates carry a concrete same-pair alias

ONE original-input conull set and ONE fixed actual named globally admissible
C-reader give the exhaustive enabled-atom alternative for all candidates.
The remaining initial-past branch has one of the two literal final local
layers and a DIFFERENT retained original atom on the SAME unordered line
pair, with candidate event time equal to the original initial atom's clock.
This necessary witness is not a bad-trajectory or nonzero-weight claim.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualGeometricFinalInitialAlias
open Classical Boltzmann.Molecule MeasureTheory
open Definition317RelativeFinalInitialAlias
open scoped NNReal
noncomputable section

/-- One actual C-reader on one original-input conull set supplies the
complete residual layer/pair/clock witness after every candidate choice.
The original repeated-pair identities are preserved, not identified or
excluded by an additional source restriction. -/
theorem ae_actualReduction_allO_final_initial_alias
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
            ∀ (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
                (historyFreeContinuation (finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq)
                  query (restrictTrajectory gamma query))) tau.1 query)
              (completed : AtomSubmolecule deleted.target)
              (relative : CompletedPrescribedCandidateSubmoleculeRealization
                (deleted.deletion.transportNormalizedLineLabeling labels) candidate completed)
              (atom : deleted.target.incidence.Atom),
        IsEnabledNextCollisionAtom deleted.target completed atom →
          IsEnabledNextCollisionAtom deleted.target (actual.completedBefore query) atom ∨
      (properDescendantsOf deleted.target atom = ∅ ∧ atom ∈ actual.completedBefore query ∧
        ((deleted.target.layers.atomLayer atom).1 - deleted.target.layers.bounds.ellLo + 1 = candidate.data.layers.bounds.ellHi ∨
          (deleted.target.layers.atomLayer atom).1 - deleted.target.layers.bounds.ellLo + 1 = candidate.data.layers.bounds.ellHi + 1) ∧
        ∃ other : RetainedSubmoleculeAtom deleted.target completed,
          other.1 ≠ atom ∧
          deleted.target.incidence.lineEndpoints actual.moleculeWellFormed.atomsHaveTwoBottomPorts other.1 =
            deleted.target.incidence.lineEndpoints actual.moleculeWellFormed.atomsHaveTwoBottomPorts atom ∧
          candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv other) =
            actual.events.eventTime atom) := by
  let sourceWF := deleted.deletion.source_wellFormed
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
  let selected := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest labels sourceWF.definition73AtomBranchPresentationFamily
      sourceWF.parentAcyclic.definition73AtomLinearization] with initial physical
  intro gamma r initialized named
  obtain ⟨outside, actual, actualNamed, domain, same⟩ := physical gamma r initialized named
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  let targetGamma := selected.trajectory targetInitial
  have admissible : AdmissibleTrajectory epsilon targetGamma := by
    have certificateEq : targetGamma = (selected.certificate targetInitial outside).trajectory :=
      selected.extendTrajectory_eq_certificate (fun state _ => state) outside
    rw [certificateEq]
    exact (selected.certificate targetInitial outside).admissible
  refine ⟨targetGamma, actual, selected.trajectory_zero targetInitial, admissible, actualNamed, same, ?_⟩
  intro query bounded
  have prefixHistory : finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq) query
      (restrictTrajectory gamma query) = restrictTrajectory targetGamma query := by
    funext time particle
    change gamma time.1 ((finCongr deleted.deletion.lineCount_eq).symm particle) = targetGamma time.1 particle
    have read := same time.1 (time.property.2.trans bounded)
      ((finCongr deleted.deletion.lineCount_eq).symm particle)
    simpa only [Equiv.apply_symm_apply] using read.symm
  have onHistory (history : TrajectoryHistory d deleted.target.incidence.lineCount query)
      (historyEq : history = restrictTrajectory targetGamma query) :
      ∀ (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
          (historyFreeContinuation history) tau.1 query)
        (completed : AtomSubmolecule deleted.target)
        (relative : CompletedPrescribedCandidateSubmoleculeRealization targetLabels candidate completed)
        (atom : deleted.target.incidence.Atom),
        IsEnabledNextCollisionAtom deleted.target completed atom →
          IsEnabledNextCollisionAtom deleted.target (actual.completedBefore query) atom ∨
      (properDescendantsOf deleted.target atom = ∅ ∧ atom ∈ actual.completedBefore query ∧
        ((deleted.target.layers.atomLayer atom).1 - deleted.target.layers.bounds.ellLo + 1 = candidate.data.layers.bounds.ellHi ∨
          (deleted.target.layers.atomLayer atom).1 - deleted.target.layers.bounds.ellLo + 1 = candidate.data.layers.bounds.ellHi + 1) ∧
        ∃ other : RetainedSubmoleculeAtom deleted.target completed,
          other.1 ≠ atom ∧
          deleted.target.incidence.lineEndpoints actual.moleculeWellFormed.atomsHaveTwoBottomPorts other.1 =
            deleted.target.incidence.lineEndpoints actual.moleculeWellFormed.atomsHaveTwoBottomPorts atom ∧
          candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv other) =
            actual.events.eventTime atom) := by
    subst history
    intro candidate completed relative atom ready
    exact enabled_actual_or_final_initial_alias admissible relative actual deleted.isCMolecule
      (bounded.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).le)
      domain actualNamed ready
  exact onHistory _ prefixHistory

end
end Boltzmann.HardSphere.Section5ActualGeometricFinalInitialAlias
