module

public import Boltzmann.Molecule.Definition317CandidateSourceHistory
public import Boltzmann.Molecule.Definition317CandidateSourcePrescribed
public import Boltzmann.Molecule.Definition317CandidateSourceLineReadback
public import Boltzmann.Molecule.CompletedPrescribedCountTransport

/-!
# A genuine local relative candidate on the original source history

Combine the actual candidate's source-particle history, its actual final
partial prescribed geometry, and its proved incidence realization inside
the ORIGINAL temporal molecule. The full source-particle equivalence
determines both the particle count and all physical labels.

The resulting candidate is on the incoming continuation of the explicit
original closed local history, at query minus the original candidate's
layer start and with the ORIGINAL width tau. Every relative-witness field
is constructed. No local candidate, desired history equality, geometric
support implication or whole-to-piece gate equivalence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open scoped NNReal
noncomputable section

private theorem castInverseParticle {n m : ℕ} (count : n = m) (particle : Fin m) :
    Fin.cast count (finCongr count.symm particle) = particle := by
  cases count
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

include admissible in
/-- An arbitrary original relative candidate supplies a complete genuine
local relative witness on the exact original source particles and history.
The local terminal may be strictly smaller than tau, including layer one. -/
theorem exists_candidateFinalLayerSourceRelativeHistory
    (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1)
    (last : layer.1 = candidate.data.layers.bounds.ellHi)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (cutLabels : NormalizedLineLabeling
      (ambient.layerCutMoleculeData relative.submoleculeRealization.ambientWellFormed originalLayer).incidence) :
    let original := ambient.layerCutMoleculeData relative.submoleculeRealization.ambientWellFormed originalLayer
    let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
    let localGamma : RawTrajectory d original.incidence.lineCount := fun time particle =>
      historyFreeContinuation (restrictTrajectory gamma query) (time + start)
        (labels ((ambient.layerCutLineEquivIdentity originalLayer).symm (cutLabels.symm particle)).1)
    ∃ localCandidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
        (historyFreeContinuation (restrictTrajectory localGamma (query - start))) tau.1 (query - start),
      localCandidate.data = (relative.candidateLayerSourceRestriction layer originalLayer).singleLayerCandidateData ∧
      Nonempty (CompletedPrescribedCandidateSubmoleculeRealization cutLabels localCandidate
        (relative.candidateLayerOriginalCompletedAtoms originalLayer)) := by
  dsimp only
  let original := ambient.layerCutMoleculeData relative.submoleculeRealization.ambientWellFormed originalLayer
  let source := relative.candidateLayerSourceRestriction layer originalLayer
  let sourceWF := relative.candidateLayerSourceRestriction_wellFormed layer originalLayer
  let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
  let fullLines : source.incidence.Line ≃ original.incidence.Line :=
    (relative.candidateLayerSourceLineEquiv layer originalLayer aligned).trans
      (ambient.layerCutLineEquivIdentity originalLayer)
  have count : source.incidence.lineCount = original.incidence.lineCount := by
    simpa only [Identity.card] using Fintype.card_congr fullLines
  let targetLabels : NormalizedLineLabeling source.incidence :=
    (fullLines.trans cutLabels).trans (finCongr count.symm)
  let state := relative.candidateLayerSourceState admissible layer originalLayer
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv (start : ℝ)).symm state
  let assembled := sourceWF.linePathWellFormed.definition73AssembledTrajectory
    targetLabels shifted.1 shifted.2
  let actualHistory : RawTrajectory d original.incidence.lineCount := fun time particle =>
    historyFreeContinuation (restrictTrajectory gamma query) (time + start)
      (labels ((ambient.layerCutLineEquivIdentity originalLayer).symm (cutLabels.symm particle)).1)
  have lowest : 1 ≤ layer.1 := candidate.reduction.firstLayer_eq_one ▸ layer.lower_le
  have startStrict : start < query := by
    simpa only [start, last] using candidate.reduction.terminal_in_band.2.1
  have finish : start + tau.1 = (layer.1 : ℝ≥0) * tau.1 := by
    calc
      start + tau.1 = ((layer.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      _ = (layer.1 : ℝ≥0) * tau.1 := by rw [Nat.sub_add_cancel lowest]
  have remainingBound : query - start ≤ tau.1 := by
    apply tsub_le_iff_right.mpr
    rw [add_comm, finish, last]
    exact candidate.reduction.terminal_in_band.2.2
  obtain ⟨_, _, _, _, history⟩ := relative.exists_candidateLayerSourceAssociatedHistory admissible
    layer originalLayer aligned whole bounded domain targetLabels
  have closedHistory : restrictTrajectory
      (fun time particle => assembled time (Fin.cast count.symm particle)) (query - start) =
      restrictTrajectory actualHistory (query - start) := by
    funext time particle
    let line := fullLines.symm (cutLabels.symm particle)
    have label : targetLabels line = Fin.cast count.symm particle := by
      change finCongr count.symm (cutLabels (fullLines (fullLines.symm (cutLabels.symm particle)))) = _
      simp only [Equiv.apply_symm_apply]
      rfl
    change assembled time.1 (Fin.cast count.symm particle) = actualHistory time.1 particle
    rw [← label]
    have value := history time.1 (time.2.2.trans remainingBound) line
    change assembled time.1 (targetLabels line) = _ at value
    refine value.trans ?_
    change historyFreeContinuation (restrictTrajectory gamma query) (time.1 + start)
        (labels (relative.candidateLayerSourceLineEquiv layer originalLayer aligned
          (fullLines.symm (cutLabels.symm particle))).1) = _
    congr 2
    have reader := congrArg (ambient.layerCutLineEquivIdentity originalLayer).symm
      (fullLines.apply_symm_apply (cutLabels.symm particle))
    change (ambient.layerCutLineEquivIdentity originalLayer).symm
      (ambient.layerCutLineEquivIdentity originalLayer
        (relative.candidateLayerSourceLineEquiv layer originalLayer aligned
          (fullLines.symm (cutLabels.symm particle)))) = _ at reader
    simpa only [Equiv.symm_apply_apply] using congrArg Subtype.val reader
  obtain ⟨prescribed, _, owners⟩ := relative.exists_candidateFinalLayerSourcePrescribed admissible
    layer originalLayer last whole bounded domain targetLabels
  have transported : ∃ actual : CompletedPrescribedTopologicalReduction source.singleLayerCandidateData
      epsilon (historyFreeContinuation (restrictTrajectory
        (fun time particle => assembled time (Fin.cast count.symm particle)) (query - start))) tau.1 (query - start),
      ∀ edge : source.incidence.Edge,
        (actual.segmentPieceEquiv (source.incidence.maximalOvSegmentOf edge)).1.particle =
          cutLabels (fullLines (source.incidence.lineOfEdge edge)) := by
    refine ⟨prescribed.castParticleCount count, ?_⟩
    intro edge
    exact (prescribed.castParticleCount_segmentPiece_particle count
      (source.incidence.maximalOvSegmentOf edge)).trans
        ((congrArg (Fin.cast count) (owners edge)).trans (castInverseParticle count _))
  rw [closedHistory] at transported
  obtain ⟨actual, owners⟩ := transported
  let localCandidate : CompletedPrescribedCMoleculeReductionCandidate epsilon
      (historyFreeContinuation (restrictTrajectory actualHistory (query - start))) tau.1 (query - start) :=
    ⟨source.singleLayerCandidateData,
      relative.candidateLayerSourceRestriction_isCMolecule layer originalLayer aligned, actual⟩
  refine ⟨localCandidate, rfl, ⟨{
    lineRealization := { lineEquiv := fullLines, particleLabel_map := ?_ }
    submoleculeRealization := (relative.candidateLayerSourceLocalRealization originalLayer layer aligned).singleLayerCandidateData
    ambientLowestLayerPositive := ?_
    atomLayer_map := ?_
    atomIncidentLine_map := ?_ }⟩⟩
  · intro segment
    let edge := (source.incidence.orientedCSkeletonEdge sourceWF.linePathWellFormed segment).firstEdge
    have segmentEq : source.incidence.maximalOvSegmentOf edge = segment :=
      Subtype.ext (source.incidence.eq_of_mem_maximalOvSegments_of_mem
        (source.incidence.maximalOvSegmentEdges_mem_maximalOvSegments _) segment.2
        (source.incidence.self_mem_maximalOvSegmentEdges _)
        (source.incidence.firstEdge_mem_segment sourceWF.linePathWellFormed segment))
    change (actual.segmentPieceEquiv segment).1.particle =
      cutLabels (fullLines (source.incidence.lineOfEdge edge))
    simpa only [segmentEq] using owners edge
  · exact relative.ambientLowestLayerPositive.trans originalLayer.lower_le
  · intro atom
    change 1 = originalLayer.1 - originalLayer.1 + 1
    omega
  · intro line
    exact (relative.candidateLayerSourceLocalRealization_lineSource layer originalLayer aligned line).symm

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
