module

public import Boltzmann.Molecule.Definition317FullHistoryAbsorption
public import Boltzmann.HardSphere.Section5ActualGeometricBoundary

/-!
# Permanent geometric rejection after an actual original mixed history

ONE original physical-input conull set works for every actual named mixed
reduction and EVERY later admissible history that agrees on the original
closed window. The history after that window is arbitrary. All original
C-events already inject into each later geometric witness, forcing a full
all-O target and hence rejection of every next-pair gate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualGeometricAbsorption
open Classical Boltzmann.Molecule MeasureTheory
open Definition317FullHistoryAbsorption Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

/-- On ONE original-input conull set, the true all-O geometric rule rejects
every pair after the full original associated window, for EVERY admissible
extension of the SAME closed actual history. No no-future-collision or
selected-flow premise is assumed for the extension. -/
theorem ae_actualReduction_geometric_false_after_horizon
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (lowest : 1 ≤ data.layers.bounds.ellLo) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ (query : ℝ≥0) (after : associatedTransportTime data tau.1 ≤ query),
          ∀ history : AdmissibleHistory d data.incidence.lineCount epsilon query,
            (∀ (time : ℝ≥0) (inside : time ≤ associatedTransportTime data tau.1),
              history.1 ⟨time, zero_le, inside.trans after⟩ = gamma time) →
            ∀ pair : DistinctParticlePair data.incidence.lineCount,
              allOGeometricGoverning deleted labels tau query history pair = false := by
  let sourceWF := deleted.deletion.source_wellFormed
  let targetLabels := deleted.deletion.transportNormalizedLineLabeling labels
  let selected := alexanderModifiedDynamicsRegularRealization hd positive
    (section5CausalReplayGoverning (d := d) (epsilon := epsilon) targetLabels)
  filter_upwards [AllODeletion.Section5ActualLayer.ae_actualReduction_allO_selected_history
    deleted.deletion hd positive tau lowest labels sourceWF.definition73AtomBranchPresentationFamily
      sourceWF.parentAcyclic.definition73AtomLinearization] with initial physical
  intro gamma r initialized named query after history historyAgrees pair
  obtain ⟨_outside, actual, _actualNamed, domain, same⟩ := physical gamma r initialized named
  let targetInitial := deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial
  let actualTrajectory := selected.trajectory targetInitial
  let targetHistory := admissibleHistoryEquiv (finCongr deleted.deletion.lineCount_eq) epsilon query history
  obtain ⟨extension, admissible, restrictEq⟩ := targetHistory.2
  have horizon : associatedTransportTime data tau.1 = associatedTransportTime deleted.target tau.1 :=
    associatedTransportTime_eq_of_bounds deleted.deletion.bounds_eq tau.1
  have sameClosed : TrajectoryPrefixEquivalent (associatedTransportTime deleted.target tau.1)
      actualTrajectory extension := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro time inside
    have sourceInside : time ≤ associatedTransportTime data tau.1 := inside.trans horizon.ge
    have restricted := congrFun restrictEq (⟨time, zero_le, sourceInside.trans after⟩ : HistoryTime query)
    funext particle
    have read := same time sourceInside ((finCongr deleted.deletion.lineCount_eq).symm particle)
    have historyRead := congrFun (historyAgrees time sourceInside)
      ((finCongr deleted.deletion.lineCount_eq).symm particle)
    have extensionRead := congrFun restricted particle
    change extension time particle =
      history.1 ⟨time, zero_le, sourceInside.trans after⟩
        ((finCongr deleted.deletion.lineCount_eq).symm particle) at extensionRead
    simpa only [Equiv.apply_symm_apply] using read.trans (historyRead.symm.trans extensionRead.symm)
  cases decision : allOGeometricGoverning deleted labels tau query history pair
  · rfl
  · obtain ⟨completed, geometry, atom, ready, _pairOn⟩ :=
      (allOGeometricGoverning_eq_true_iff deleted labels tau query history pair).mp decision
    have historyEq : finiteLabelHistoryEquiv (finCongr deleted.deletion.lineCount_eq) query history.1 =
        restrictTrajectory extension query := restrictEq.symm
    rw [historyEq] at geometry
    have full := completed_eq_univ_of_full_actual_history actual deleted.isCMolecule domain
      admissible sameClosed (horizon.ge.trans after) geometry
    exact False.elim (ready.2.1 (full ▸ Finset.mem_univ atom))

end
end Boltzmann.HardSphere.Section5ActualGeometricAbsorption
