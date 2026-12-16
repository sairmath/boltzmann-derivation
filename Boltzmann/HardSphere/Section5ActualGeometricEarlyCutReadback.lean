module

public import Boltzmann.Molecule.Definition317RelativeEarlyCutPhases
public import Boltzmann.HardSphere.Section5ActualGeometricEarlyCoverage

/-!
# Original mixed-history early cuts: exact atoms and all incident edge phases

One actual named globally admissible C-reader is fixed before all queries,
candidates and early cuts. At each cut not later than the final-layer START,
the candidate's original strict atom filter is exactly the actual completed
set, and EVERY original edge incident to that set is retained with its SAME
local-clock phase. Empty-line and initial-link data are not inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualGeometricEarlyCutReadback
open Classical Boltzmann.Molecule MeasureTheory
open Definition317RelativePrefixEarlyTimeCut Definition317RelativeEarlyCutPhases
open scoped NNReal
noncomputable section

/-- ONE original-input conull set and ONE actual named C-reader give
simultaneous exact strict-cut atoms AND all original incident-edge phases
for every candidate and every cut before or at its final-layer START.
Both original boundary edges are included without an assumed cut isomorphism. -/
theorem ae_actualReduction_allO_early_cut_readback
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
              (cutoff : ℝ≥0),
              cutoff ≤ ((candidate.data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau.1 →
                (completed.attach.filter (fun atom =>
                  candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv atom) < cutoff)).image
                    Subtype.val = actual.completedBefore cutoff ∧
                ∀ edge : RetainedSubmoleculeEdge deleted.target (actual.completedBefore cutoff),
                  ∃ retained : EdgeMeetsAtomSubmolecule deleted.target completed edge.1,
                    (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
                      (relative.submoleculeRealization.edgeEquiv ⟨edge.1, retained⟩).1)).1.virtualPhase =
                        actual.localClockEdgePhase edge.1 := by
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
        (cutoff : ℝ≥0),
        cutoff ≤ ((candidate.data.layers.bounds.ellHi - 1 : ℕ) : ℝ≥0) * tau.1 →
          (completed.attach.filter (fun atom =>
            candidate.reduction.events.eventTime (relative.submoleculeRealization.atomEquiv atom) < cutoff)).image
              Subtype.val = actual.completedBefore cutoff ∧
          ∀ edge : RetainedSubmoleculeEdge deleted.target (actual.completedBefore cutoff),
            ∃ retained : EdgeMeetsAtomSubmolecule deleted.target completed edge.1,
              (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
                (relative.submoleculeRealization.edgeEquiv ⟨edge.1, retained⟩).1)).1.virtualPhase =
                  actual.localClockEdgePhase edge.1 := by
    subst history
    intro candidate completed relative cutoff cutoffBound
    refine ⟨candidate_early_time_filter_eq_actual admissible relative actual deleted.isCMolecule
      (bounded.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).le)
      domain actualNamed cutoffBound, ?_⟩
    intro edge
    exact original_early_cut_edge_phase admissible relative actual deleted.isCMolecule
      (bounded.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).le)
      domain actualNamed cutoffBound edge
  exact onHistory _ prefixHistory

end
end Boltzmann.HardSphere.Section5ActualGeometricEarlyCutReadback
