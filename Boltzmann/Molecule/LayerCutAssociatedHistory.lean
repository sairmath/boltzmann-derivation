module

public import Boltzmann.Molecule.LayerCutAssociatedMotion
public import Boltzmann.Molecule.Definition73AssembledClockCovariance
public import Boltzmann.Molecule.AssociatedReductionTrajectoryRecovery
public import Boltzmann.Molecule.AssociatedReductionRegularityNongrazing
public import Boltzmann.Molecule.AssociatedReductionCollisionTimeInjectivity

/-!
# Actual associated cut geometry with the same closed local history

The actual original C-reduction supplies regular contacts, distinct clocks
and the strict original time domain. Existing associated assembly constructs
the genuine cut reduction. The proved cut-state history and exact clock
covariance identify its entire closed local history with the same original
trajectory on the original occurring-line carrier, including empty lines.

No target reduction, history equality or selected-flow identity is assumed.
Identification with a different source-piece carrier remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- After the actual inverse clock shift, the cut reads the original
assembly throughout the closed local interval from zero to one layer width. -/
theorem MoleculeData.layerCutAssociatedState_localHistory
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (labels : NormalizedLineLabeling data.incidence) (lowest : 1 ≤ layer.1)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (localLabels : NormalizedLineLabeling (data.layerCutMoleculeData wellFormed layer).incidence)
    (query : ℝ≥0) (bounded : query ≤ tau.1)
    (line : (data.layerCutMoleculeData wellFormed layer).incidence.Line) :
    let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
    let cutState := data.layerCutAssociatedState wellFormed layer state
      (data.layerCutBoundaryPhases wellFormed layer tau state labels)
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((layer.1 : ℝ) - 1) * (tau.1 : ℝ))).symm cutState
    (data.layerCutMoleculeData_wellFormed wellFormed layer).linePathWellFormed.definition73AssembledTrajectory
        localLabels shifted.1 shifted.2 query (localLabels line) =
      wellFormed.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2
        (query + start) (labels ((data.layerCutLineEquivIdentity layer).symm line).1) := by
  dsimp only
  let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
  let cutState := data.layerCutAssociatedState wellFormed layer state
    (data.layerCutBoundaryPhases wellFormed layer tau state labels)
  have origin : (((layer.1 : ℝ) - 1) * (tau.1 : ℝ)) = (start : ℝ) := by
    simp only [start, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub lowest, Nat.cast_one]
  have finish : tau.1 + start = (layer.1 : ℝ≥0) * tau.1 := by
    calc
      tau.1 + start = ((layer.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      _ = (layer.1 : ℝ≥0) * tau.1 := by rw [Nat.sub_add_cancel lowest]
  have lower : start ≤ query + start := le_add_of_nonneg_left zero_le
  have upper : query + start ≤ (layer.1 : ℝ≥0) * tau.1 := by
    calc
      query + start ≤ tau.1 + start := by gcongr
      _ = (layer.1 : ℝ≥0) * tau.1 := finish
  have shifted := congrFun
    ((data.layerCutMoleculeData_wellFormed wellFormed layer).linePathWellFormed.definition73AssembledTrajectory_clockOrigin_symm
      localLabels start cutState query)
    (localLabels line)
  rw [origin]
  exact shifted.trans (data.layerCutAssociatedState_assembledTrajectory wellFormed layer tau
    state labels lowest domain localLabels (query + start) lower upper line)

/-- An actual normalized C-reduction constructs a genuine associated
single-layer cut whose entire closed local history is the original history
on the exact occurring particles. All coordinate and particle readers are
derived along with it; no new regularity or injectivity premise is added. -/
theorem AssociatedTopologicalReduction.exists_layerCutAssociatedHistory_of_isCMolecule
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : RawTrajectory d data.incidence.lineCount}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau.1)
    (firstLayer : data.layers.bounds.ellLo = 1) (onlyC : data.IsCMolecule)
    (domain : reduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (layer : AtomLayer data.layers.bounds)
    (localLabels : NormalizedLineLabeling
      (data.layerCutMoleculeData reduction.moleculeWellFormed layer).incidence) :
    let cut := data.layerCutMoleculeData reduction.moleculeWellFormed layer
    let cutWF := data.layerCutMoleculeData_wellFormed reduction.moleculeWellFormed layer
    let state := (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes)
    let cutState := data.layerCutAssociatedState reduction.moleculeWellFormed layer state
      (data.layerCutBoundaryPhases reduction.moleculeWellFormed layer tau state reduction.lineParticleEquiv)
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((layer.1 : ℝ) - 1) * (tau.1 : ℝ))).symm cutState
    let localGamma := cutWF.linePathWellFormed.definition73AssembledTrajectory
      localLabels shifted.1 shifted.2
    ∃ actual : AssociatedTopologicalReduction cut epsilon localGamma tau.1,
      actual.lineParticleEquiv = localLabels ∧
      actual.absoluteClockEdgePhase = cutState.1 ∧ actual.absoluteClockAtomTimes = cutState.2 ∧
      ∀ query ≤ tau.1, ∀ line : cut.incidence.Line,
        localGamma query (localLabels line) =
          gamma (query + ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1)
            (reduction.lineParticleEquiv ((data.layerCutLineEquivIdentity layer).symm line).1) := by
  dsimp only
  let state := (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes)
  let presentations := reduction.moleculeWellFormed.definition73AtomBranchPresentationFamily
  have regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    apply (reduction.absoluteClock_regularContact_iff_overlap_nongrazing presentations).mpr
    intro atom overlap
    have impossible := (onlyC atom).symm.trans overlap
    cases impossible
  have distinct := reduction.absoluteClockAtomTimes_injective_of_isCMolecule onlyC
  have lowest : 1 ≤ layer.1 := firstLayer ▸ layer.lower_le
  obtain ⟨actual, named, phases, times⟩ := data.layerCutAssociatedState_assembledReduction
    reduction.moleculeWellFormed layer reduction.dimension_at_least_two reduction.epsilon_pos
    tau lowest localLabels state
    (data.layerCutBoundaryPhases reduction.moleculeWellFormed layer tau state reduction.lineParticleEquiv)
    presentations regular domain distinct
  refine ⟨actual, named, phases, times, ?_⟩
  intro query bounded line
  have cutHistory := data.layerCutAssociatedState_localHistory reduction.moleculeWellFormed
    layer tau state reduction.lineParticleEquiv lowest domain localLabels query bounded line
  refine cutHistory.trans ?_
  let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
  have finish : tau.1 + start = (layer.1 : ℝ≥0) * tau.1 := by
    calc
      tau.1 + start = ((layer.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      _ = (layer.1 : ℝ≥0) * tau.1 := by rw [Nat.sub_add_cancel lowest]
  have horizon : associatedTransportTime data tau.1 = (data.layers.bounds.ellHi : ℝ≥0) * tau.1 :=
    associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one firstLayer
  have originalBound : query + start ≤ associatedTransportTime data tau.1 := by
    rw [horizon]
    calc
      query + start ≤ tau.1 + start := by gcongr
      _ = (layer.1 : ℝ≥0) * tau.1 := finish
      _ ≤ (data.layers.bounds.ellHi : ℝ≥0) * tau.1 := by
        gcongr
        exact_mod_cast layer.le_upper
  have origin : reduction.realClockOrigin = 0 := by
    simp only [AssociatedTopologicalReduction.realClockOrigin, firstLayer,
      Nat.cast_one, sub_self, zero_mul]
  have edgePhases : reduction.absoluteClockEdgePhase = reduction.localClockEdgePhase := by
    funext edge
    simp only [AssociatedTopologicalReduction.absoluteClockEdgePhase, origin,
      neg_zero, Kinetic.freeTransport_zero]
  have atomTimes : reduction.absoluteClockAtomTimes =
      fun atom => (reduction.events.eventTime atom : ℝ) := by
    funext atom
    simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes, origin, add_zero]
  have recovered := congrFun
    (reduction.eqOn_definition73AssembledTrajectory_localClock ⟨zero_le, originalBound⟩)
    (reduction.lineParticleEquiv ((data.layerCutLineEquivIdentity layer).symm line).1)
  simpa only [state, edgePhases, atomTimes] using recovered.symm

end
end Boltzmann.Molecule
