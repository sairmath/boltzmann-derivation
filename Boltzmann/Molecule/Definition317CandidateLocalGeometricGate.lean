module

public import Boltzmann.Molecule.Definition317CandidateSourceRelativeHistory
public import Boltzmann.Molecule.Definition317CandidateSourceGate

/-!
# The genuine local geometric prefix and next-atom test

The constructed full local relative witness gives the literal local
Definition 3.17 geometric prefix. On its CLOSED prefix, the candidate's
incoming continuation reads the actual ORIGINAL whole trajectory, so the
local input is exactly that trajectory restarted on the original layer
particles. This history equality is proved from the actual time bounds.

At an original enabled CURRENT-layer atom, the same normalized local pair
therefore passes both the constructed prefix and the original next-atom
test. No local witness, history correspondence, support implication or
whole-to-piece dynamics equality is a premise. Identifying a query's next
atom as current and recovering the Fig. 11 piece remain consumer tasks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
open Classical Boltzmann.HardSphere
open MoleculeData.Section5LayerCutGoverning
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

local notation "Original" => MoleculeData.layerCutMoleculeData ambient
  relative.submoleculeRealization.ambientWellFormed originalLayer

include admissible in
/-- The full constructed candidate gives the genuine local geometric
prefix on the actual original closed history, at its own remaining time. -/
theorem candidateFinalLayerSource_geometricPrefix
    (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1)
    (last : layer.1 = candidate.data.layers.bounds.ellHi)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (cutLabels : NormalizedLineLabeling (Original).incidence) :
    let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
    let localGamma : RawTrajectory d (Original).incidence.lineCount := fun time particle =>
      gamma (time + start)
        (labels ((ambient.layerCutLineEquivIdentity originalLayer).symm (cutLabels.symm particle)).1)
    Definition317GeometricPrefix (epsilon := epsilon) tau.1 cutLabels
      (restrictTrajectory localGamma (query - start))
      (relative.candidateLayerOriginalCompletedAtoms originalLayer) := by
  dsimp only
  let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
  let incoming : RawTrajectory d (Original).incidence.lineCount := fun time particle =>
    historyFreeContinuation (restrictTrajectory gamma query) (time + start)
      (labels ((ambient.layerCutLineEquivIdentity originalLayer).symm (cutLabels.symm particle)).1)
  let localGamma : RawTrajectory d (Original).incidence.lineCount := fun time particle =>
    gamma (time + start)
      (labels ((ambient.layerCutLineEquivIdentity originalLayer).symm (cutLabels.symm particle)).1)
  obtain ⟨actual, _, witness⟩ := relative.exists_candidateFinalLayerSourceRelativeHistory
    admissible layer originalLayer aligned last whole bounded domain cutLabels
  have geometric : Definition317GeometricPrefix (epsilon := epsilon) tau.1 cutLabels
      (restrictTrajectory incoming (query - start))
      (relative.candidateLayerOriginalCompletedAtoms originalLayer) := Or.inr ⟨actual, witness⟩
  have startBound : start ≤ query := by
    have strict : start < query := by
      simpa only [start, last] using candidate.reduction.terminal_in_band.2.1
    exact strict.le
  have same : restrictTrajectory incoming (query - start) =
      restrictTrajectory localGamma (query - start) := by
    funext time particle
    have boundedQuery : time.1 + start ≤ query := by
      calc
        time.1 + start ≤ (query - start) + start := add_le_add time.2.2 (le_refl start)
        _ = query := tsub_add_cancel_of_le startBound
    change historyFreeContinuation (restrictTrajectory gamma query) (time.1 + start)
        (labels ((ambient.layerCutLineEquivIdentity originalLayer).symm (cutLabels.symm particle)).1) =
      gamma (time.1 + start)
        (labels ((ambient.layerCutLineEquivIdentity originalLayer).symm (cutLabels.symm particle)).1)
    simp only [historyFreeContinuation, dite_eq_left boundedQuery, restrictTrajectory]
  rw [same] at geometric
  exact geometric

include admissible in
/-- The arbitrary whole candidate and an actual enabled current-layer
atom produce BOTH parts of the literal local geometric next-atom test. -/
theorem candidateFinalLayerSource_geometricNext
    (aligned : layer.1 = originalLayer.1 - ambient.layers.bounds.ellLo + 1)
    (last : layer.1 = candidate.data.layers.bounds.ellHi)
    (whole : AssociatedTopologicalReduction ambient epsilon gamma tau.1)
    (bounded : query ≤ associatedTransportTime ambient tau.1)
    (domain : whole.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain ambient.layers tau)
    (cutLabels : NormalizedLineLabeling (Original).incidence)
    (pair : DistinctParticlePair (Original).incidence.lineCount)
    (atom : ambient.incidence.AtomIn (ambient.layers.atomsAt originalLayer))
    (ready : IsEnabledNextCollisionAtom ambient completed atom.1)
    (atPair : NormalizedParticlePairIntersectsAtAtom ambient labels
      (particlePair ambient relative.submoleculeRealization.ambientWellFormed originalLayer cutLabels labels pair) atom.1) :
    let start : ℝ≥0 := ((layer.1 - 1 : ℕ) : ℝ≥0) * tau.1
    let localGamma : RawTrajectory d (Original).incidence.lineCount := fun time particle =>
      gamma (time + start)
        (labels ((ambient.layerCutLineEquivIdentity originalLayer).symm (cutLabels.symm particle)).1)
    ∃ localCompleted,
      Definition317GeometricPrefix (epsilon := epsilon) tau.1 cutLabels
        (restrictTrajectory localGamma (query - start)) localCompleted ∧
      MoleculePrescribedGate Original cutLabels localCompleted pair := by
  exact ⟨relative.candidateLayerOriginalCompletedAtoms originalLayer,
    relative.candidateFinalLayerSource_geometricPrefix admissible layer originalLayer
      aligned last whole bounded domain cutLabels,
    relative.candidateLayerOriginalCompletedAtoms_gate_of_current originalLayer
      cutLabels pair atom ready atPair⟩

end
end Boltzmann.Molecule.CompletedPrescribedCandidateSubmoleculeRealization
