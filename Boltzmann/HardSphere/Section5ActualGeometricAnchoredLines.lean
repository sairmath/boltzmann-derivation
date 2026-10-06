module

public import Boltzmann.Molecule.Definition317RelativeAnchoredLinePrefix
public import Boltzmann.HardSphere.Section5ActualGeometricEarlyCoverage

/-!
# Original mixed histories determine all anchored candidate line prefixes

A single genuinely named, globally admissible C-reader is chosen for each
actual original mixed reduction before all query/candidate/line choices.
Every candidate's selected atom set on a line occupied in an earlier layer
is exactly that reader's original completed set on the entire line at the
query, including the candidate's clipped final layer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualGeometricAnchoredLines
open Classical Boltzmann.Molecule MeasureTheory
open Definition317RelativeAnchoredLinePrefix
open scoped NNReal
noncomputable section

/-- ONE original-input conull set constructs ONE actual physical C-reader
per named original mixed history, simultaneously fixing the literal full
query prefix on every earlier-anchored line of every relative candidate. -/
theorem ae_actualReduction_allO_anchored_lines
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
              (completed : AtomSubmolecule deleted.target),
              CompletedPrescribedCandidateSubmoleculeRealization
                (deleted.deletion.transportNormalizedLineLabeling labels) candidate completed →
              ∀ (line : deleted.target.incidence.Line) (earlyAtom : deleted.target.incidence.Atom),
                deleted.target.incidence.AtomOnLine earlyAtom line →
                (deleted.target.layers.atomLayer earlyAtom).1 - deleted.target.layers.bounds.ellLo + 1 <
                  candidate.data.layers.bounds.ellHi →
                completed ∩ deleted.target.incidence.atomsOnLine line =
                  actual.completedBefore query ∩ deleted.target.incidence.atomsOnLine line := by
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
        (completed : AtomSubmolecule deleted.target),
        CompletedPrescribedCandidateSubmoleculeRealization targetLabels candidate completed →
        ∀ (line : deleted.target.incidence.Line) (earlyAtom : deleted.target.incidence.Atom),
          deleted.target.incidence.AtomOnLine earlyAtom line →
          (deleted.target.layers.atomLayer earlyAtom).1 - deleted.target.layers.bounds.ellLo + 1 <
            candidate.data.layers.bounds.ellHi →
          completed ∩ deleted.target.incidence.atomsOnLine line =
            actual.completedBefore query ∩ deleted.target.incidence.atomsOnLine line := by
    subst history
    intro candidate completed relative line atom onLine early
    exact retained_line_eq_actual_of_early_atom admissible relative actual deleted.isCMolecule
      (bounded.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).le)
      domain actualNamed line atom onLine early
  exact onHistory _ prefixHistory

end
end Boltzmann.HardSphere.Section5ActualGeometricAnchoredLines
