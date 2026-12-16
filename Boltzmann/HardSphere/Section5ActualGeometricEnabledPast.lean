module

public import Boltzmann.Molecule.Definition317RelativeEnabledPast
public import Boltzmann.HardSphere.Section5ActualGeometricEarlyCoverage

/-!
# Actual mixed-history classification of arbitrary relative enabled atoms

ONE original-input conull set and ONE genuinely named globally admissible
actual C-reader precede all queries and candidates. Every original atom
that a relative candidate enables is either actually enabled, or is an
already-past atom having no proper descendants. In particular every such
atom with a proper descendant gives the reverse physical collision
implication for its named pair at a precollisional contact. The residual
initial-atom alternative is retained; no unrestricted reverse is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualGeometricEnabledPast
open Classical Boltzmann.Molecule MeasureTheory
open Definition317RelativeEnabledPast
open scoped NNReal
noncomputable section

/-- All relative enabled atoms have the derived actual/initial-past
alternative on ONE original-input conull set after fixing ONE actual named
C-reader. Those with a proper original descendant satisfy the genuine
reverse collision implication at every bounded query, including final-layer
queries. No earlier-layer anchor or strict-domain alignment is assumed. -/
theorem ae_actualReduction_allO_enabled_past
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
          (IsEnabledNextCollisionAtom deleted.target (actual.completedBefore query) atom ∨
            (properDescendantsOf deleted.target atom = ∅ ∧ atom ∈ actual.completedBefore query)) ∧
          ∀ pair : DistinctParticlePair deleted.target.incidence.lineCount,
            NormalizedParticlePairIntersectsAtAtom deleted.target
              (deleted.deletion.transportNormalizedLineLabeling labels) pair atom →
            ParticlePairPrecollisionalAt epsilon targetGamma query pair →
            (properDescendantsOf deleted.target atom).Nonempty →
              ParticlePairCollisionAt epsilon targetGamma query pair := by
  let sourceWF := deleted.deletion.source_wellFormed
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
  let selected := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest labels sourceWF.definition73AtomBranchPresentationFamily
      sourceWF.parentAcyclic.definition73AtomLinearization] with initial physical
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
          (IsEnabledNextCollisionAtom deleted.target (actual.completedBefore query) atom ∨
            (properDescendantsOf deleted.target atom = ∅ ∧ atom ∈ actual.completedBefore query)) ∧
          ∀ pair : DistinctParticlePair deleted.target.incidence.lineCount,
            NormalizedParticlePairIntersectsAtAtom deleted.target
              (deleted.deletion.transportNormalizedLineLabeling labels) pair atom →
            ParticlePairPrecollisionalAt epsilon targetGamma query pair →
            (properDescendantsOf deleted.target atom).Nonempty →
              ParticlePairCollisionAt epsilon targetGamma query pair := by
    subst history
    intro candidate completed relative atom ready
    have targetBound := bounded.trans (associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1).le
    refine ⟨enabled_actual_or_initial_past admissible relative actual deleted.isCMolecule
      targetBound actualNamed ready, ?_⟩
    intro pair atPair precollisional hasDescendant
    exact collision_of_enabled_with_proper_descendant admissible relative actual deleted.isCMolecule
      targetBound actualNamed ready hasDescendant pair atPair precollisional
  exact onHistory _ prefixHistory

end
end Boltzmann.HardSphere.Section5ActualGeometricEnabledPast
