module

public import Boltzmann.Molecule.SingleLayerCandidateAssembly
public import Boltzmann.Molecule.Definition73AssembledFreeTail
public import Boltzmann.Molecule.CompletedPrescribedReduction

/-!
# A genuine first-layer reduction before the original width is exhausted

The same actual regular state is assembled at its positive endpoint.
Reuse the existing prescribed relayer to return to the ORIGINAL width tau,
with a single local layer and the SAME endpoint and complete geometry.
The exact free-tail theorem identifies the entire trajectory with the
incoming continuation of its closed history.

Every stored event clock and physical particle reader is derived. No
target history, prescribed reduction or completed local witness is a
premise. Original-source relative incidence is supplied separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem horizonCast_particle {d N : ℕ} {gamma : RawTrajectory d N}
    {first last : ℝ≥0} (same : first = last)
    (piece : MaximalTrajectoryLinearPiece gamma first) :
    ((Equiv.cast (congrArg (MaximalTrajectoryLinearPiece gamma) same)) piece).1.particle =
      piece.1.particle := by
  subst last
  rfl

/-- Original regular coordinates give the complete actual prescribed
reduction throughout the first positive band, including terminal < tau.
The original event clocks and all physical particle owners are retained. -/
theorem exists_singleLayerPrescribedAssembly
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (dimension : 2 ≤ d) {epsilon : ℝ} (diameter : 0 < epsilon)
    (tau terminal : PositiveLayerWidth) (bounded : terminal.1 ≤ tau.1)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (times : ∀ atom, 0 < state.2 atom ∧ state.2 atom < (terminal.1 : ℝ))
    (ordered : ∀ parent child, data.incidence.Parent parent child → state.2 child < state.2 parent)
    (distinct : Function.Injective state.2) :
    ∃ actual : CompletedPrescribedTopologicalReduction data.singleLayerCandidateData epsilon
        (historyFreeContinuation (restrictTrajectory
          (wellFormed.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2)
          terminal.1)) tau.1 terminal.1,
      (∀ atom, (actual.events.eventTime atom : ℝ) = state.2 atom) ∧
      ∀ edge : data.incidence.Edge,
        (actual.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle =
          labels (data.incidence.lineOfEdge edge) := by
  rw [← wellFormed.linePathWellFormed.definition73AssembledTrajectory_eq_historyFreeContinuation_of_all_before
    labels state.1 state.2 terminal.1 (fun atom => (times atom).2)]
  obtain ⟨associated, named, _, actualTimes⟩ :=
    data.exists_singleLayerCandidateAssociatedReduction wellFormed dimension diameter
      terminal labels presentations state regular times ordered distinct
  let auxiliary := data.singleLayerCandidateData
  have zero : associated.realClockOrigin = 0 := by
    simp only [AssociatedTopologicalReduction.realClockOrigin, singleLayerCandidateData,
      Nat.cast_one, sub_self, zero_mul]
  have clocks (atom : data.incidence.Atom) :
      (associated.events.eventTime atom : ℝ) = state.2 atom := by
    have original := congrFun actualTimes atom
    change (associated.events.eventTime atom : ℝ) + associated.realClockOrigin =
      state.2 atom at original
    simpa only [zero, add_zero] using original
  have horizon : associatedTransportTime auxiliary terminal.1 = terminal.1 := by
    change (((1 - 1 + 1 : ℕ) : ℝ≥0) * terminal.1) = terminal.1
    simp only [Nat.sub_self, Nat.zero_add, Nat.cast_one, one_mul]
  have band : InCompletedPrescribedLayerBand auxiliary.layers.bounds.ellHi tau.1 terminal.1 := by
    change 1 ≤ 1 ∧ (((1 - 1 : ℕ) : ℝ≥0) * tau.1 < terminal.1) ∧
      terminal.1 ≤ (1 : ℕ) * tau.1
    simpa only [Nat.sub_self, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] using
      (show 1 ≤ 1 ∧ 0 < terminal.1 ∧ terminal.1 ≤ tau.1 from ⟨le_rfl, terminal.2, bounded⟩)
  have windows (atom : data.incidence.Atom) :
      associated.events.eventTime atom ∈ prescribedLayerTimeWindow auxiliary tau.1 terminal.1
        (auxiliary.layers.atomLayer atom) := by
    change associated.events.eventTime atom ∈
      Set.Icc (((1 - 1 : ℕ) : ℝ≥0) * tau.1) terminal.1
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
    refine ⟨zero_le, ?_⟩
    have upper : (associated.events.eventTime atom : ℝ) ≤ (terminal.1 : ℝ) := by
      rw [clocks]
      exact (times atom).2.le
    exact_mod_cast upper
  let actual := associated.toCompletedPrescribedWithLayers auxiliary.layers auxiliary.links
    tau.1 terminal.1 rfl tau.2 horizon
    (data.singleLayerCandidateData_wellFormed wellFormed) band windows
  refine ⟨actual, ?_, ?_⟩
  · intro atom
    dsimp only [actual]
    rw [AssociatedTopologicalReduction.toCompletedPrescribedWithLayers_eventTime]
    exact clocks atom
  · intro edge
    have particle : (actual.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle =
        (associated.segmentPieceEquiv (data.incidence.maximalOvSegmentOf edge)).1.particle := by
      dsimp only [actual]
      rw [AssociatedTopologicalReduction.toCompletedPrescribedWithLayers_segmentPieceEquiv]
      exact horizonCast_particle horizon _
    refine particle.trans ((associated.segmentPiece_particle_eq_lineParticle edge).trans ?_)
    change associated.lineParticleEquiv (data.incidence.lineOfEdge edge) = _
    rw [named]
    rfl

end
end Boltzmann.Molecule.MoleculeData
