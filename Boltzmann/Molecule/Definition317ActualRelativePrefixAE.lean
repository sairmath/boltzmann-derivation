module

public import Boltzmann.Molecule.Definition317ActualRelativePrefix
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity
public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Definition317ActualRelativePrefix
open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem exists_completedBand (tau query : PositiveLayerWidth) :
    ∃ ell : ℕ, 1 ≤ ell ∧ InCompletedPrescribedLayerBand ell tau.1 query.1 := by
  have band := InPrescribedPositiveLayerBand.ceil tau.1 query.1 tau.2 query.2
  exact ⟨⌈query.1 / tau.1⌉₊, band.1, band⟩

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
