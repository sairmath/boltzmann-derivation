import Boltzmann.Molecule.Definition317ActualRelativePrefix
import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity
import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Definition317ActualRelativePrefix
open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem exists_completedBand (tau query : PositiveLayerWidth) :
    ∃ ell : ℕ, 1 ≤ ell ∧ InCompletedPrescribedLayerBand ell tau.1 query.1 := by
  let ell : ℕ := ⌊query.1 / tau.1⌋₊
  have lower : (ell : ℝ≥0) * tau.1 ≤ query.1 :=
    (le_div_iff₀ tau.2).mp (Nat.floor_le (show 0 ≤ query.1 / tau.1 from bot_le))
  have upper : query.1 < ((ell : ℝ≥0) + 1) * tau.1 :=
    (div_lt_iff₀ tau.2).mp (Nat.lt_floor_add_one (query.1 / tau.1))
  by_cases positive : 1 ≤ ell
  · exact ⟨ell, positive, Or.inl ⟨lower, by simpa only [Nat.cast_add, Nat.cast_one] using upper.le⟩⟩
  · have zero : ell = 0 := by omega
    have first : query.1 ≤ tau.1 := by simpa only [zero, Nat.cast_zero, zero_add, one_mul] using upper.le
    exact ⟨1, le_rfl, Or.inr ⟨rfl, query.2, first⟩⟩

/-- ONE physical-initial conull set precedes EVERY genuine normalized
associated C-reduction and EVERY query in its original CLOSED horizon.
The actual strict completed subset is a full geometric relative prefix,
with no fullness, consumed-end or lowest-layer-one restriction. -/
theorem ae_actualReduction_geometricPrefix {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (wf : data.WellFormed) (onlyC : data.IsCMolecule)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d data.incidence.lineCount)
        (r : AssociatedTopologicalReduction data epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∀ query : ℝ≥0, query ≤ associatedTransportTime data tau.1 →
          Definition317GeometricPrefix (epsilon := epsilon) tau.1 labels
            (restrictTrajectory gamma query) (r.completedBefore query) := by
  filter_upwards [schedule.ae_definition73PhysicalInitial_actualReduction_regularContact_domain_injective
    wf.linePathWellFormed presentations hd he tau] with initial generic
  intro gamma r initialized named query bounded
  by_cases zero : query = 0
  · subst query
    refine Or.inl ⟨rfl, ?_⟩
    simp only [AssociatedTopologicalReduction.completedBefore, not_lt_zero, Finset.filter_false]
  have positive : 0 < query := bot_lt_iff_ne_bot.mpr zero
  obtain ⟨ell, ellPositive, band⟩ := exists_completedBand tau ⟨query, positive⟩
  obtain ⟨regular, domain, injective⟩ := generic gamma r initialized
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv r.realClockOrigin).symm state
  let source := wf.definition73AssembledGeneralAssociatedReduction r.dimension_at_least_two
    r.lowestLayerPositive labels presentations tau he state regular domain injective
  have generated := regularState_geometricPrefix wf onlyC r.dimension_at_least_two
    r.lowestLayerPositive labels presentations tau he state regular domain injective
    ⟨query, positive⟩ ell ellPositive band
  have history : restrictTrajectory
      (wf.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2) query =
      restrictTrajectory gamma query := by
    funext time
    have recovered := r.eqOn_definition73AssembledTrajectory_absoluteClock_symm
      ⟨time.property.1, time.property.2.trans bounded⟩
    rw [named] at recovered
    exact recovered.symm
  have completed : source.completedBefore query = r.completedBefore query := by
    ext atom
    have read : atom ∈ source.completedBefore query ↔ shifted.2 atom < (query : ℝ) :=
      wf.mem_definition73AssembledGeneralAssociatedReduction_completedBefore_iff
        r.dimension_at_least_two r.lowestLayerPositive labels presentations tau he state regular
        domain injective query atom
    rw [read]
    change (r.events.eventTime atom : ℝ) + r.realClockOrigin - r.realClockOrigin < (query : ℝ) ↔ _
    simp only [add_sub_cancel_right, AssociatedTopologicalReduction.completedBefore,
      Finset.mem_filter, Finset.mem_univ, true_and, NNReal.coe_lt_coe]
  change Definition317GeometricPrefix (epsilon := epsilon) tau.1 labels
    (restrictTrajectory
      (wf.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2) query)
    (source.completedBefore query) at generated
  rw [history, completed] at generated
  exact generated

end
end Boltzmann.Molecule.Definition317ActualRelativePrefix
