module

public import Boltzmann.Molecule.Definition317CandidateSourceState
public import Boltzmann.Molecule.SingleLayerPrescribedAssembly

/-!
# Actual prescribed geometry on the unfinished final source layer

The original candidate's final-layer source state has its own event
clocks strictly after the layer start and strictly before the original
query. Shift that actual state by the same start and assemble it at the
positive remaining time, which is at most the ORIGINAL width tau.

The existing one-layer prescribed construction preserves all actual
incidence, particle owners and event clocks. Its endpoint is query minus
the layer start, including a first layer whose time has not reached tau.
No local time-domain, target regularity or desired history is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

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

/-- The actual final source layer has complete prescribed geometry at
its own positive remaining time and the ORIGINAL layer width. The local
clocks and full physical-particle readers are conclusions of construction. -/
theorem exists_candidateFinalLayerSourcePrescribed
    (last : layer.1 = candidate.data.layers.bounds.ellHi)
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
    ∃ actual : CompletedPrescribedTopologicalReduction source.singleLayerCandidateData epsilon
        (historyFreeContinuation (restrictTrajectory localGamma (query - start))) tau.1 (query - start),
      (∀ atom, (actual.events.eventTime atom : ℝ) = state.2 atom - (start : ℝ)) ∧
      ∀ edge : source.incidence.Edge,
        (actual.segmentPieceEquiv (source.incidence.maximalOvSegmentOf edge)).1.particle =
          targetLabels (source.incidence.lineOfEdge edge) := by
  dsimp only
  let source := relative.candidateLayerSourceRestriction layer originalLayer
  let sourceWF := relative.candidateLayerSourceRestriction_wellFormed layer originalLayer
  let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
  let state := relative.candidateLayerSourceState admissible layer originalLayer
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv (start : ℝ)).symm state
  let presentations := sourceWF.definition73AtomBranchPresentationFamily
  have lowest : 1 ≤ layer.1 := candidate.reduction.firstLayer_eq_one ▸ layer.lower_le
  have startStrict : start < query := by
    simpa only [start, last] using candidate.reduction.terminal_in_band.2.1
  have finish : start + tau.1 = (layer.1 : ℝ≥0) * tau.1 := by
    calc
      start + tau.1 = ((layer.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      _ = (layer.1 : ℝ≥0) * tau.1 := by rw [Nat.sub_add_cancel lowest]
  let terminal : PositiveLayerWidth := ⟨query - start, tsub_pos_iff_lt.mpr startStrict⟩
  have terminalBound : terminal.1 ≤ tau.1 := by
    apply tsub_le_iff_right.mpr
    rw [add_comm, finish, last]
    exact candidate.reduction.terminal_in_band.2.2
  have regular : ∀ atom, shifted ∈
      (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon (start : ℝ) shifted).mp
    simpa only [shifted, MeasurableEquiv.apply_symm_apply] using
      relative.candidateLayerSourceState_regular admissible layer originalLayer presentations atom
  have originalDomain := candidate.eventTimes_mem_realAssociatedTimeDomain_of_actualReduction
    admissible whole bounded domain
  have times : ∀ atom : source.incidence.Atom,
      0 < shifted.2 atom ∧ shifted.2 atom < (terminal.1 : ℝ) := by
    intro atom
    let restriction := relative.candidateLayerSourceComponentRealization layer originalLayer
    let decoded := (candidate.data.allLineLayerCompletion.layerCutAtomEquivIdentity layer).symm
      (restriction.atomEquiv.symm atom).1
    have inLayer : candidate.data.layers.atomLayer decoded.1 = layer :=
      (candidate.data.layers.mem_atomsAt layer decoded.1).mp decoded.2
    have lower := (originalDomain.1 decoded.1).1
    rw [inLayer] at lower
    have startReal : (start : ℝ) = ((layer.1 : ℝ) - 1) * (tau.1 : ℝ) := by
      simp only [start, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub lowest, Nat.cast_one]
    have ownClock : state.2 atom = (candidate.reduction.events.eventTime decoded.1 : ℝ) :=
      relative.candidateLayerSourceState_atom admissible layer originalLayer atom
    let collisionAtom : candidate.data.incidence.CollisionAtom :=
      ⟨decoded.1, candidate.isCMolecule decoded.1⟩
    let occurrence := candidate.reduction.events.collisionEquiv collisionAtom
    have past := (collisionAt_historyFreeContinuation_iff admissible query occurrence.time).mp
      occurrence.collisionAt
    have before : candidate.reduction.events.eventTime decoded.1 < query := by
      rw [candidate.reduction.events.collision_time collisionAtom]
      exact past.1
    have beforeReal : (candidate.reduction.events.eventTime decoded.1 : ℝ) < (query : ℝ) :=
      by exact_mod_cast before
    change 0 < state.2 atom - (start : ℝ) ∧
      state.2 atom - (start : ℝ) < ((query - start : ℝ≥0) : ℝ)
    rw [NNReal.coe_sub startStrict.le, ownClock]
    constructor
    · rw [startReal]
      linarith
    · exact sub_lt_sub_right beforeReal _
  have sourceDomain := relative.candidateLayerSourceState_timeDomain admissible layer originalLayer
    whole bounded domain
  have ordered : ∀ parent child, source.incidence.Parent parent child →
      shifted.2 child < shifted.2 parent := by
    intro parent child related
    exact sub_lt_sub_right (sourceDomain.2 parent child related) (start : ℝ)
  have distinct : Function.Injective shifted.2 := by
    intro first second equal
    apply relative.candidateLayerSourceState_time_injective admissible layer originalLayer
    change state.2 first - (start : ℝ) = state.2 second - (start : ℝ) at equal
    linarith
  exact source.exists_singleLayerPrescribedAssembly sourceWF
    candidate.reduction.dimension_at_least_two candidate.reduction.epsilon_pos tau terminal
    terminalBound targetLabels presentations shifted regular times ordered distinct

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
