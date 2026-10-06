module

public import Boltzmann.Molecule.Definition317RelativeEarlyCutState
public import Boltzmann.HardSphere.Section5ActualGeometricEarlyCoverage

/-!
# Actual mixed-history all-edge early-cut state and incidence

ONE original-input conull set and ONE genuinely named globally admissible
actual C-reader precede all queries, relative candidates and early cuts.
The SAME complete atom/port/edge maps read every original clock and EVERY
canonical-cut local edge phase, including each synthetic empty edge's
actual original bottom phase. Kinds, sides, forms, incidences and full
physical owners are preserved. Initial links and layer/lifespan completion
remain separate; no full molecule isomorphism is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualGeometricEarlyCutState
open Classical Boltzmann.Molecule MeasureTheory
open Definition317RelativeEarlyCutState
open scoped NNReal
noncomputable section

/-- The canonical early-cut incidence maps and ALL local phase/time
readers hold for every candidate on ONE original-input conull set, after
fixing ONE actual named C-reader. Empty-line phases are actual original
bottom phases; no line is removed or assigned a default coordinate. -/
theorem ae_actualReduction_allO_early_cut_state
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
                let selected := Finset.univ.filter (fun atom => candidate.reduction.events.eventTime atom < cutoff)
    ∃ (atoms : RetainedSubmoleculeAtom deleted.target (actual.completedBefore cutoff) ≃
          RetainedSubmoleculeAtom candidate.data selected)
      (ports : RetainedSubmoleculePort deleted.target (actual.completedBefore cutoff) ≃
          RetainedSubmoleculePort candidate.data selected)
      (edges : deleted.target.AllLineAtomPrefixEdge (actual.completedBefore cutoff) ≃
          candidate.data.AllLineAtomPrefixEdge selected),
      (∀ atom, candidate.data.incidence.atomKind (atoms atom).1 = deleted.target.incidence.atomKind atom.1 ∧
        candidate.reduction.events.eventTime (atoms atom).1 = actual.events.eventTime atom.1) ∧
      (∀ port, (ports port).atom = atoms port.atom ∧
        candidate.data.incidence.portSide (ports port).1 = deleted.target.incidence.portSide port.1 ∧
        Sum.inl (ports port).edge = edges (.inl port.edge)) ∧
      (∀ edge, candidate.data.allLineAtomPrefixEdgeForm selected (edges edge) =
          deleted.target.allLineAtomPrefixEdgeForm (actual.completedBefore cutoff) edge ∧
        relative.lineRealization.lineEquiv (candidate.data.allLineAtomPrefixEdgeLine selected (edges edge)) =
          deleted.target.allLineAtomPrefixEdgeLine (actual.completedBefore cutoff) edge) ∧
      (∀ edge,
        (candidate.data.allLineAtomPrefixRealAssociatedState candidate.reduction.moleculeWellFormed selected
          ((fun e => (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf e)).1.virtualPhase),
            fun atom => (candidate.reduction.events.eventTime atom : ℝ))).1
          (candidate.data.allLineAtomPrefixEdgeEquivIdentity selected (edges edge)) =
        (deleted.target.allLineAtomPrefixRealAssociatedState actual.moleculeWellFormed (actual.completedBefore cutoff)
          (actual.localClockEdgePhase, fun atom => (actual.events.eventTime atom : ℝ))).1
          (deleted.target.allLineAtomPrefixEdgeEquivIdentity (actual.completedBefore cutoff) edge)) := by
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
          let selected := Finset.univ.filter (fun atom => candidate.reduction.events.eventTime atom < cutoff)
    ∃ (atoms : RetainedSubmoleculeAtom deleted.target (actual.completedBefore cutoff) ≃
          RetainedSubmoleculeAtom candidate.data selected)
      (ports : RetainedSubmoleculePort deleted.target (actual.completedBefore cutoff) ≃
          RetainedSubmoleculePort candidate.data selected)
      (edges : deleted.target.AllLineAtomPrefixEdge (actual.completedBefore cutoff) ≃
          candidate.data.AllLineAtomPrefixEdge selected),
      (∀ atom, candidate.data.incidence.atomKind (atoms atom).1 = deleted.target.incidence.atomKind atom.1 ∧
        candidate.reduction.events.eventTime (atoms atom).1 = actual.events.eventTime atom.1) ∧
      (∀ port, (ports port).atom = atoms port.atom ∧
        candidate.data.incidence.portSide (ports port).1 = deleted.target.incidence.portSide port.1 ∧
        Sum.inl (ports port).edge = edges (.inl port.edge)) ∧
      (∀ edge, candidate.data.allLineAtomPrefixEdgeForm selected (edges edge) =
          deleted.target.allLineAtomPrefixEdgeForm (actual.completedBefore cutoff) edge ∧
        relative.lineRealization.lineEquiv (candidate.data.allLineAtomPrefixEdgeLine selected (edges edge)) =
          deleted.target.allLineAtomPrefixEdgeLine (actual.completedBefore cutoff) edge) ∧
      (∀ edge,
        (candidate.data.allLineAtomPrefixRealAssociatedState candidate.reduction.moleculeWellFormed selected
          ((fun e => (candidate.reduction.segmentPieceEquiv (candidate.data.incidence.maximalOvSegmentOf e)).1.virtualPhase),
            fun atom => (candidate.reduction.events.eventTime atom : ℝ))).1
          (candidate.data.allLineAtomPrefixEdgeEquivIdentity selected (edges edge)) =
        (deleted.target.allLineAtomPrefixRealAssociatedState actual.moleculeWellFormed (actual.completedBefore cutoff)
          (actual.localClockEdgePhase, fun atom => (actual.events.eventTime atom : ℝ))).1
          (deleted.target.allLineAtomPrefixEdgeEquivIdentity (actual.completedBefore cutoff) edge)) := by
    subst history
    intro candidate completed relative cutoff cutoffBound
    exact early_cut_allLine_state admissible relative actual deleted.isCMolecule
      (bounded.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).le)
      domain actualNamed cutoffBound
  exact onHistory _ prefixHistory

end
end Boltzmann.HardSphere.Section5ActualGeometricEarlyCutState
