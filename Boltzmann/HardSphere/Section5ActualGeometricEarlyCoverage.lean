module

public import Boltzmann.Molecule.Definition317RelativePrefixEarlyCoverage
public import Boltzmann.HardSphere.Section5ActualGeometricPrefix

/-!
# Arbitrary whole geometric witnesses retain every genuinely earlier layer

The actual deleted-C physical reader supplies a genuinely globally
admissible trajectory. Arbitrary relative candidates are read on that
SAME closed history; their early-layer coverage then returns to the
original mixed history. No global admissibility is inferred merely from
an original associated reduction's local admissibility.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualGeometricEarlyCoverage
open Classical Boltzmann.Molecule MeasureTheory
open Definition317RelativePrefixEarlyCoverage Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

/-- ONE original-input conull set forces every arbitrary full relative
geometric candidate on an actual original mixed history to retain ALL
atoms strictly below its final local layer in the genuine all-O target.
The globally admissible physical reader is constructed from the supplied
actual reduction; global admissibility of the original raw path is not
assumed or inferred from its local reduction certificate. -/
theorem ae_actualReduction_allO_early_coverage
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ query : ℝ≥0, query ≤ associatedTransportTime data tau.1 →
          ∀ (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
              (historyFreeContinuation (finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq)
                query (restrictTrajectory gamma query))) tau.1 query)
            (completed : AtomSubmolecule deleted.target)
            (_relative : CompletedPrescribedCandidateSubmoleculeRealization
              (deleted.deletion.transportNormalizedLineLabeling labels) candidate completed),
            ∀ atom : deleted.target.incidence.Atom,
              (deleted.target.layers.atomLayer atom).1 - deleted.target.layers.bounds.ellLo + 1 <
                candidate.data.layers.bounds.ellHi → atom ∈ completed := by
  let sourceWF := deleted.deletion.source_wellFormed
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
  let selected := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  have targetCoverage := ae_actualReduction_all_early_layers_mem deleted.wellFormed deleted.isCMolecule
    (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau
  have preserving : MeasurePreserving (deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d)
      volume volume := volume_measurePreserving_piCongrLeft
        (fun _ : Fin deleted.target.incidence.lineCount => PhasePoint d) (finCongr deleted.deletion.lineCount_eq)
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest labels sourceWF.definition73AtomBranchPresentationFamily
      sourceWF.parentAcyclic.definition73AtomLinearization,
    preserving.quasiMeasurePreserving.ae targetCoverage] with initial physical coverage
  intro gamma r initialized named query bounded
  obtain ⟨outside, actual, _actualNamed, _domain, same⟩ := physical gamma r initialized named
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  let actualTrajectory := selected.trajectory targetInitial
  have horizon : associatedTransportTime data tau.1 = associatedTransportTime deleted.target tau.1 :=
    associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1
  have actualAdmissible : AdmissibleTrajectory epsilon actualTrajectory := by
    have certificateEq : selected.trajectory targetInitial =
        (selected.certificate targetInitial outside).trajectory :=
      selected.extendTrajectory_eq_certificate (fun state _ => state) outside
    rw [show actualTrajectory = (selected.certificate targetInitial outside).trajectory from certificateEq]
    exact (selected.certificate targetInitial outside).admissible
  have prefixHistory : finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq) query
      (restrictTrajectory gamma query) = restrictTrajectory actualTrajectory query := by
    funext time particle
    change gamma time.1 ((finCongr deleted.deletion.lineCount_eq).symm particle) = actualTrajectory time.1 particle
    have read := same time.1 (time.property.2.trans bounded)
      ((finCongr deleted.deletion.lineCount_eq).symm particle)
    simpa only [Equiv.apply_symm_apply] using read.symm
  have onHistory (history : TrajectoryHistory d deleted.target.incidence.lineCount query)
      (sameHistory : history = restrictTrajectory actualTrajectory query) :
      ∀ (candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
          (historyFreeContinuation history) tau.1 query)
        (completed : AtomSubmolecule deleted.target)
        (_relative : CompletedPrescribedCandidateSubmoleculeRealization targetLabels candidate completed),
        ∀ atom : deleted.target.incidence.Atom,
          (deleted.target.layers.atomLayer atom).1 - deleted.target.layers.bounds.ellLo + 1 <
            candidate.data.layers.bounds.ellHi → atom ∈ completed := by
    subst history
    exact coverage actualTrajectory actual (selected.trajectory_zero targetInitial) actualAdmissible
      query (bounded.trans horizon.le) targetLabels
  exact onHistory _ prefixHistory

/-- At a positive query, a TRUE geometric gate can only accept a collision
atom at or above the final index of a genuine completed prescribed band.
Both printed closed-band alternatives and the partial first layer remain;
no unprinted floor convention or exact current-layer conclusion is added. -/
theorem ae_actualReduction_geometricGate_layer_lower_bound
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ query : ℝ≥0, 0 < query → query ≤ associatedTransportTime data tau.1 →
          ∀ (history : AdmissibleHistory d data.incidence.lineCount epsilon query),
            history.1 = restrictTrajectory gamma query →
            ∀ pair : DistinctParticlePair data.incidence.lineCount,
              allOGeometricGoverning deleted labels tau query history pair = true →
              ∃ (last : ℕ) (atom : deleted.target.incidence.Atom),
                1 ≤ last ∧ InCompletedPrescribedLayerBand last tau.1 query ∧
                deleted.target.incidence.atomKind atom = .C ∧
                NormalizedParticlePairIntersectsAtAtom deleted.target
                  (deleted.deletion.transportNormalizedLineLabeling labels)
                  (distinctLabelPairCongr (finCongr deleted.deletion.lineCount_eq) pair) atom ∧
                last ≤ (deleted.target.layers.atomLayer atom).1 - deleted.target.layers.bounds.ellLo + 1 := by
  filter_upwards [ae_actualReduction_allO_early_coverage deleted labels hd positive tau lowest]
    with initial coverage
  intro gamma r initialized named query queryPositive bounded history sameHistory pair enabled
  obtain ⟨completed, prefixGeometry, atom, ready, pairOn⟩ :=
    (allOGeometricGoverning_eq_true_iff deleted labels tau query history pair).mp enabled
  rw [sameHistory] at prefixGeometry
  rcases prefixGeometry with zero | ⟨candidate, ⟨relative⟩⟩
  · exact False.elim ((ne_of_gt queryPositive) zero.1)
  · have lastPositive : 1 ≤ candidate.data.layers.bounds.ellHi := by
      have ordered := candidate.data.layers.bounds.nonempty
      rw [candidate.reduction.firstLayer_eq_one] at ordered
      exact ordered
    refine ⟨candidate.data.layers.bounds.ellHi, atom, lastPositive,
      candidate.reduction.terminal_in_band, ready.1, pairOn, ?_⟩
    by_contra denied
    exact ready.2.1 (coverage gamma r initialized named query bounded candidate completed relative atom (by omega))

end
end Boltzmann.HardSphere.Section5ActualGeometricEarlyCoverage
