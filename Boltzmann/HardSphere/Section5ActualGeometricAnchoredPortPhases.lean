module

public import Boltzmann.Molecule.Definition317RelativeAnchoredPortPhases
public import Boltzmann.HardSphere.Section5ActualGeometricEarlyCoverage

/-!
# Original mixed histories fix actual phases at anchored atom ports

A single actual globally admissible C-reader is fixed before every query,
candidate, earlier line anchor and retained port. Every port based at an
atom on an anchored line has the SAME original local-clock edge phase,
including both sides and the atom's other line. No future piece-carrier
agreement or full layer-cut isomorphism is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualGeometricAnchoredPortPhases
open Classical Boltzmann.Molecule MeasureTheory
open Definition317RelativeAnchoredPortPhases
open scoped NNReal
noncomputable section

/-- ONE original-input conull set gives ONE actual named physical
C-reader per original mixed history. Every genuine candidate reads the
SAME original local-clock phase at ALL retained ports based at atoms on
earlier-anchored lines, on either side and either incident line. -/
theorem ae_actualReduction_allO_anchored_port_phases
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
                (deleted.deletion.transportNormalizedLineLabeling labels) candidate completed),
              ∀ (line : deleted.target.incidence.Line) (earlyAtom : deleted.target.incidence.Atom),
                deleted.target.incidence.AtomOnLine earlyAtom line →
                (deleted.target.layers.atomLayer earlyAtom).1 - deleted.target.layers.bounds.ellLo + 1 <
                  candidate.data.layers.bounds.ellHi →
                ∀ port : RetainedSubmoleculePort deleted.target completed,
                  deleted.target.incidence.AtomOnLine port.atom.1 line →
                  (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
                    (relative.submoleculeRealization.edgeEquiv port.edge).1)).1.virtualPhase =
                    actual.localClockEdgePhase (deleted.target.incidence.portEdge port.1) := by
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
        (relative : CompletedPrescribedCandidateSubmoleculeRealization targetLabels candidate completed),
        ∀ (line : deleted.target.incidence.Line) (earlyAtom : deleted.target.incidence.Atom),
          deleted.target.incidence.AtomOnLine earlyAtom line →
          (deleted.target.layers.atomLayer earlyAtom).1 - deleted.target.layers.bounds.ellLo + 1 <
            candidate.data.layers.bounds.ellHi →
          ∀ port : RetainedSubmoleculePort deleted.target completed,
            deleted.target.incidence.AtomOnLine port.atom.1 line →
            (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf
                    (relative.submoleculeRealization.edgeEquiv port.edge).1)).1.virtualPhase =
              actual.localClockEdgePhase (deleted.target.incidence.portEdge port.1) := by
    subst history
    intro candidate completed relative line earlyAtom earlyOn early port onLine
    exact actual_local_phase_at_anchored_atom_port admissible relative actual deleted.isCMolecule
      (bounded.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).le)
      domain actualNamed line earlyAtom earlyOn early port onLine
  exact onHistory _ prefixHistory

end
end Boltzmann.HardSphere.Section5ActualGeometricAnchoredPortPhases
