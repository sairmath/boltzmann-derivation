module

public import Boltzmann.HardSphere.Section5WholeResidualSourcePair
public import Boltzmann.HardSphere.Section5GeometricPieceWholeCollision

/-!
# Exact local geometric test at every whole residual physical contact

Genuine original piece supports construct one original whole history and
one named actual C-reader. Every whole initial-past residual contact is
read at two DISTINCT particles of the current ORIGINAL source piece. The
physical precollision transfers through the original labels and closed
phase readbacks. At that same contact, an actual whole collision is exactly
existence of the literal LOCAL geometric-prefix-and-next-atom witness.

No local geometric witness is supplied as a premise or inferred merely
from the whole residual. That remaining witness-transfer obligation is
now expressed on the genuine local trajectory, at the same physical pair.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5WholeResidualLocalContact
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricSourceStages Section5GeometricSourceNullImages
open Section5GeometricSupportHistory Definition322323GeometricDynamicsIntegral
open Definition317GeometricGateNormalForm
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- On genuine piece supports, every original whole residual precollision
has a distinct original source pair at the SAME local physical contact.
A whole collision there is equivalent to the actual local geometric test.
Both histories/readers are fixed before all piece, query and pair choices. -/
theorem ae_geometricPieceSupport_residual_local_contact
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let inputs := fun piece particle => stage sequence deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))
      let trajectories := fun piece =>
        geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau (inputs piece)
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        inputs piece ∈ geometricReductionSupport (deleted piece) (pieceLabels piece) hd positive tau) →
      ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1)
        (targetGamma : RawTrajectory d globalDeleted.target.incidence.lineCount)
        (actual : AssociatedTopologicalReduction globalDeleted.target epsilon targetGamma tau.1),
        gamma 0 = initial ∧ whole.lineParticleEquiv = labels ∧
        composition sequence deleted labels pieceLabels hd positive tau initial =
          gamma (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) ∧
        targetGamma 0 = globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial ∧
        AdmissibleTrajectory epsilon targetGamma ∧
        actual.lineParticleEquiv = globalDeleted.deletion.transportNormalizedLineLabeling labels ∧
        (∀ time ≤ associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1, ∀ particle,
          targetGamma time (finCongr globalDeleted.deletion.lineCount_eq particle) = gamma time particle) ∧
        ∀ (piece : PositiveCumulantLayerIndex ell.1) (query : ℝ≥0), 0 < query → query ≤ tau.1 →
          ∀ pair : DistinctParticlePair (equation588CandidateMoleculeData sequence).incidence.lineCount,
            let absoluteQuery := query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
            let targetPair := distinctLabelPairCongr (finCongr globalDeleted.deletion.lineCount_eq) pair
            InitialPastResidual (globalDeleted.deletion.transportNormalizedLineLabeling labels) actual
              absoluteQuery targetPair →
            ParticlePairPrecollisionalAt epsilon targetGamma absoluteQuery targetPair →
            ∃ (first second : Fin (sequence.pieces piece).1.data.incidence.lineCount) (different : first ≠ second),
              let localPair := distinctParticlePair first second different
              pair.1 = Sym2.mk (pieceEmbedding sequence piece labels (pieceLabels piece) first)
                (pieceEmbedding sequence piece labels (pieceLabels piece) second) ∧
              ParticlePairPrecollisionalAt epsilon (trajectories piece) query localPair ∧
              (ParticlePairCollisionAt epsilon gamma absoluteQuery pair ↔
                ∃ completed,
                  Definition317GeometricPrefix (epsilon := epsilon) tau.1
                    ((deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece))
                    (finiteLabelHistoryEquiv (finCongr (deleted piece).deletion.lineCount_eq) query
                      (restrictTrajectory (trajectories piece) query)) completed ∧
                  MoleculePrescribedGate (deleted piece).target
                    ((deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece)) completed
                    (distinctLabelPairCongr (finCongr (deleted piece).deletion.lineCount_eq) localPair)) := by
  filter_upwards [Section5GeometricPieceWholeCollision.ae_geometricPieceSupport_whole_collision_iff
    sequence deleted labels pieceLabels hd positive tau,
    ae_actualSupports_original_history sequence deleted labels pieceLabels hd positive tau,
    Section5WholeResidualSourcePair.ae_actualReduction_residual_source_pair
      sequence globalDeleted labels pieceLabels hd positive tau] with initial assembled histories readers
  dsimp only
  intro supported
  obtain ⟨gamma, whole, initialized, named, endpoint, collisions⟩ := assembled supported
  choose reductions pieceNamed using supported
  have history := histories gamma whole initialized named reductions pieceNamed
  obtain ⟨targetGamma, actual, targetInitial, admissible, actualNamed, same, carriers⟩ :=
    readers gamma whole initialized named
  refine ⟨gamma, whole, targetGamma, actual, initialized, named, endpoint, targetInitial,
    admissible, actualNamed, same, ?_⟩
  intro piece query queryPositive bounded pair residual precollisional
  obtain ⟨first, second, different, pairEq⟩ := carriers piece query queryPositive bounded pair residual
  let embedding := pieceEmbedding sequence piece labels (pieceLabels piece)
  let start := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
  let countChart := finCongr globalDeleted.deletion.lineCount_eq
  let input := fun particle => stage sequence deleted labels pieceLabels hd positive tau
    (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
    (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))
  let localGamma := geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau input
  have finish : tau.1 + start = (piece.1 : ℝ≥0) * tau.1 := by
    calc
      tau.1 + start = ((piece.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      _ = (piece.1 : ℝ≥0) * tau.1 := by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp piece.2).1]
  have wholeHorizon : associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 =
      (ell.1 : ℝ≥0) * tau.1 := by
    change ((ell.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 = _
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ell.2).1]
  have timeBound : query + start ≤ associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 := by
    rw [wholeHorizon]
    calc
      query + start ≤ tau.1 + start := by gcongr
      _ = (piece.1 : ℝ≥0) * tau.1 := finish
      _ ≤ (ell.1 : ℝ≥0) * tau.1 := by
        gcongr
        exact_mod_cast (Finset.mem_Icc.mp piece.2).2
  have phase (particle : Fin (sequence.pieces piece).1.data.incidence.lineCount) :
      targetGamma (query + start) (countChart (embedding particle)) = localGamma query particle := by
    have originalRead := same (query + start) timeBound (embedding particle)
    have localRead : localGamma query particle = gamma (query + start) (embedding particle) := by
      simpa only [localGamma, input, embedding, pieceEmbedding, start, Function.Embedding.coeFn_mk,
        Equiv.apply_symm_apply] using history piece query bounded ((pieceLabels piece).symm particle)
    exact originalRead.trans localRead.symm
  have targetPairEq : distinctLabelPairCongr countChart pair =
      distinctParticlePair (countChart (embedding first)) (countChart (embedding second))
        (fun equal => different (embedding.injective (countChart.injective equal))) := by
    apply Subtype.ext
    change Sym2.map countChart pair.1 = _
    rw [pairEq, Sym2.map_mk]
    rfl
  rw [targetPairEq] at precollisional
  obtain ⟨normal, physical⟩ := (particlePairPrecollisionalAt_distinctParticlePair_iff _).mp precollisional
  have localPrecollision : ParticlePairPrecollisionalAt epsilon localGamma query
      (distinctParticlePair first second different) := by
    apply (particlePairPrecollisionalAt_distinctParticlePair_iff different).mpr
    refine ⟨normal, different, ?_⟩
    have contact : PrecollisionalAtNormal epsilon
        (targetGamma (query + start) (countChart (embedding first)))
        (targetGamma (query + start) (countChart (embedding second))) normal := physical.2
    rw [phase first, phase second] at contact
    exact contact
  refine ⟨first, second, different, pairEq, localPrecollision, ?_⟩
  have originalPairEq : pair = distinctParticlePair (embedding first) (embedding second)
      (fun equal => different (embedding.injective equal)) := Subtype.ext pairEq
  rw [originalPairEq]
  exact (collisions piece query bounded first second different).trans
    (and_iff_right localPrecollision)

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5WholeResidualLocalContact
