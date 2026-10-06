module

public import Boltzmann.Molecule.Definition317CandidateSourceState
public import Boltzmann.Molecule.LayerCutComponentAssociatedHistory

/-!
# Actual source-particle history of the same arbitrary geometric candidate

Use the normalized actual grid reduction, its real state, the literal
temporal cut and the canonical source-particle restriction. Existing
associated assembly constructs the actual target reduction. Normalized
trajectory recovery and the proved original particle readers identify
its entire closed local history with the same arbitrary candidate's
incoming continuation on exactly the original occurring particles.

The original whole reduction may be mixed C/O. No target history, source
particle alignment, geometric support equality or desired reduction is
assumed. A partial-terminal prescribed candidate and the complete local
relative witness are subsequent consumers of these actual coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem inverseZeroClock {d : ℕ} {raw : RawIncidence}
    (state : Definition73AllEdgeRealAssociatedVariables d raw) :
    (definition73AllEdgeClockOriginMeasurableEquiv 0).symm state = state := by
  apply Prod.ext
  · funext edge
    exact Kinetic.freeTransport_zero _
  · funext atom
    exact sub_zero _

private theorem cancelParticleCast {first second : ℕ} (same : first = second)
    (particle : Fin second) : Fin.cast same (Fin.cast same.symm particle) = particle := by
  cases same
  rfl

variable {d : ℕ} {ambient : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth} {query : ℝ≥0}
  {labels : NormalizedLineLabeling ambient.incidence}
  {gamma : RawTrajectory d ambient.incidence.lineCount}
  (admissible : AdmissibleTrajectory epsilon gamma)
  {candidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
    (historyFreeContinuation (restrictTrajectory gamma query)) tau.1 query}
  {completed : AtomSubmolecule ambient}
  (relative : CompletedPrescribedCandidateSubmoleculeRealization labels candidate completed)
  (layer : AtomLayer candidate.data.layers.bounds)
  (originalLayer : AtomLayer ambient.layers.bounds)

local notation "Full" => candidate.data.allLineLayerCompletion
local notation "FullWF" => candidate.data.allLineLayerCompletion_wellFormed
  candidate.reduction.moleculeWellFormed
local notation "Cut" => MoleculeData.layerCutMoleculeData Full FullWF layer
local notation "Reduction" => relative.lineRealization.normalizedFreeTailAssociatedAtGrid admissible
local notation "State" => (AssociatedTopologicalReduction.absoluteClockEdgePhase (data := candidate.data) Reduction,
  AssociatedTopologicalReduction.absoluteClockAtomTimes (data := candidate.data) Reduction)

/-- The constructed actual source-particle reduction reads the original
candidate continuation on the exact original physical particles throughout
the CLOSED local layer interval, with all state and particle readers proved. -/
theorem exists_candidateLayerSourceAssociatedHistory
    (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (targetLabels : NormalizedLineLabeling
      (relative.candidateLayerSourceRestriction layer originalLayer).incidence) :
    let source := relative.candidateLayerSourceRestriction layer originalLayer
    let sourceWF := relative.candidateLayerSourceRestriction_wellFormed layer originalLayer
    let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
    let state := relative.candidateLayerSourceState admissible layer originalLayer
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv (start : ℝ)).symm state
    let localGamma := sourceWF.linePathWellFormed.definition73AssembledTrajectory
      targetLabels shifted.1 shifted.2
    ∃ actual : AssociatedTopologicalReduction source epsilon localGamma tau.1,
      actual.lineParticleEquiv = targetLabels ∧ actual.absoluteClockEdgePhase = state.1 ∧
        actual.absoluteClockAtomTimes = state.2 ∧
      ∀ time ≤ tau.1, ∀ line : source.incidence.Line,
        localGamma time (targetLabels line) =
          historyFreeContinuation (restrictTrajectory gamma query) (time + start)
            (labels (relative.candidateLayerSourceLineEquiv layer originalLayer aligned line).1) := by
  dsimp only
  let reduction := Reduction
  let restriction := relative.candidateLayerSourceComponentRealization layer originalLayer
  let presentations := (FullWF).definition73AtomBranchPresentationFamily
  have properties : (∀ atom, State ∈
      (presentations atom).definition73RegularContactStateSet epsilon) ∧
      Function.Injective (Reduction).absoluteClockAtomTimes := by
    constructor
    · apply ((Reduction).absoluteClock_regularContact_iff_overlap_nongrazing presentations).mpr
      intro atom overlap
      have impossible := (candidate.isCMolecule atom).symm.trans overlap
      cases impossible
    · exact (Reduction).absoluteClockAtomTimes_injective_of_isCMolecule candidate.isCMolecule
  have originalDomain := relative.lineRealization.normalizedFreeTailAssociatedAtGrid_timeDomain_of_actualReduction
    admissible whole bounded domain
  have lowest : 1 ≤ layer.1 := candidate.reduction.firstLayer_eq_one ▸ layer.lower_le
  let cutLabels : NormalizedLineLabeling (Cut).incidence := Identity.equivFin
  obtain ⟨actual, named, phases, times, history⟩ :=
    (Full).exists_layerCutComponentAssociatedHistory FullWF layer restriction
      candidate.reduction.dimension_at_least_two candidate.reduction.epsilon_pos tau lowest
      State (Reduction).lineParticleEquiv presentations properties.1 originalDomain properties.2
      cutLabels targetLabels
  refine ⟨actual, named, phases, times, ?_⟩
  intro time timeBound line
  let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
  let originalLine := ((Full).layerCutLineEquivIdentity layer).symm
    (restriction.lineEquiv.symm line).1
  have finish : tau.1 + start = (layer.1 : ℝ≥0) * tau.1 := by
    calc
      tau.1 + start = ((layer.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      _ = (layer.1 : ℝ≥0) * tau.1 := by rw [Nat.sub_add_cancel lowest]
  have gridBound : time + start ≤ associatedTransportTime candidate.data tau.1 := by
    rw [associatedTransportTime_eq_reductionHorizon_of_ellLo_eq_one
      candidate.reduction.firstLayer_eq_one]
    calc
      time + start ≤ tau.1 + start := by gcongr
      _ = (layer.1 : ℝ≥0) * tau.1 := finish
      _ ≤ (candidate.data.layers.bounds.ellHi : ℝ≥0) * tau.1 := by
        gcongr
        exact_mod_cast layer.le_upper
  have origin : reduction.realClockOrigin = 0 := by
    simp only [AssociatedTopologicalReduction.realClockOrigin,
      candidate.reduction.firstLayer_eq_one, Nat.cast_one, sub_self, zero_mul]
  have recovered := congrFun
    (reduction.eqOn_definition73AssembledTrajectory_absoluteClock_symm ⟨zero_le, gridBound⟩)
    (reduction.lineParticleEquiv originalLine.1)
  rw [origin, inverseZeroClock] at recovered
  have result := (history time timeBound line).trans recovered.symm
  change _ = historyFreeContinuation (restrictTrajectory gamma query) (time + start)
    (Fin.cast relative.lineRealization.lineCount_eq
      ((Reduction).lineParticleEquiv originalLine.1)) at result
  rw [relative.lineRealization.normalizedFreeTailAssociatedAtGrid_lineParticle admissible,
    cancelParticleCast] at result
  exact result

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
