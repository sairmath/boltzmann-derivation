import Boltzmann.Molecule.Definition317RelativeFinalInitialGate
import Boltzmann.HardSphere.Section5ActualGeometricEarlyCoverage

/-!
# Actual mixed-input location of the residual initial-atom gate alternative

ONE original-input conull set and ONE named globally admissible actual
C-reader precede every query, candidate and enabled original atom. Every
such atom is actually enabled, or is already past, has no proper original
descendants, and its original local layer is the candidate's final layer
or the next one. The strict domain is derived from the actual original
physical theorem. Neither allowed terminal band choice is removed.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualGeometricFinalInitialGate
open Classical Boltzmann.Molecule MeasureTheory
open Definition317RelativeFinalInitialGate
open scoped NNReal
noncomputable section

/-- The exhaustive enabled-atom alternative is localized to its two
possible final original local layers on ONE original-input conull set,
after fixing ONE actual named C-reader before all candidate choices.
The residual initial-past branch remains explicit. -/
theorem ae_actualReduction_allO_final_initial_gate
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
              (_relative : CompletedPrescribedCandidateSubmoleculeRealization
                (deleted.deletion.transportNormalizedLineLabeling labels) candidate completed)
              (atom : deleted.target.incidence.Atom),
        IsEnabledNextCollisionAtom deleted.target completed atom →
          IsEnabledNextCollisionAtom deleted.target (actual.completedBefore query) atom ∨
      (properDescendantsOf deleted.target atom = ∅ ∧ atom ∈ actual.completedBefore query ∧
        ((deleted.target.layers.atomLayer atom).1 - deleted.target.layers.bounds.ellLo + 1 = candidate.data.layers.bounds.ellHi ∨
          (deleted.target.layers.atomLayer atom).1 - deleted.target.layers.bounds.ellLo + 1 = candidate.data.layers.bounds.ellHi + 1)) := by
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
          (deleted.target.layers.atomLayer atom).1 - deleted.target.layers.bounds.ellLo + 1 = candidate.data.layers.bounds.ellHi + 1)) := by
    subst history
    intro candidate completed relative atom ready
    exact enabled_actual_or_final_initial_past admissible relative actual deleted.isCMolecule
      (bounded.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).le)
      domain actualNamed ready
  exact onHistory _ prefixHistory

end
end Boltzmann.HardSphere.Section5ActualGeometricFinalInitialGate
