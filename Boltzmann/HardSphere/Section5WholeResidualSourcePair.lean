module

public import Boltzmann.HardSphere.Section5ActualResidualCurrentLayer
public import Boltzmann.HardSphere.Section5GeometricSourceStages

/-!
# Whole geometric residuals use an actual original source-piece pair

For any original whole actual reduction, every whole initial-past residual
at a positive local query belongs to the current ORIGINAL source-piece
particle embedding. Current-layer occurrence is proved from actual event
counts and transported through the actual O-deletion; the original
occurring-line equivalence then supplies the source particles. No complete
geometric candidate on the piece is assumed or constructed by this result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5WholeResidualSourcePair
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricSourceStages Definition317GeometricGateNormalForm
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- ONE original whole-input conull set gives ONE actual named C-reader
before all source pieces, local queries and whole residual pairs. Each
such pair is the literal embedding of a DISTINCT original source pair.
All original source lines and the upper layer endpoint are retained. -/
theorem ae_actualReduction_residual_source_pair
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (r : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial → r.lineParticleEquiv = labels →
        ∃ (targetGamma : RawTrajectory d deleted.target.incidence.lineCount)
          (actual : AssociatedTopologicalReduction deleted.target epsilon targetGamma tau.1),
          targetGamma 0 = deleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial ∧
          AdmissibleTrajectory epsilon targetGamma ∧
          actual.lineParticleEquiv = deleted.deletion.transportNormalizedLineLabeling labels ∧
          (∀ time ≤ associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1, ∀ particle,
            targetGamma time (finCongr deleted.deletion.lineCount_eq particle) = gamma time particle) ∧
          ∀ (piece : PositiveCumulantLayerIndex ell.1) (query : ℝ≥0), 0 < query → query ≤ tau.1 →
            ∀ pair : DistinctParticlePair (equation588CandidateMoleculeData sequence).incidence.lineCount,
              InitialPastResidual (deleted.deletion.transportNormalizedLineLabeling labels) actual
                (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
                (distinctLabelPairCongr (finCongr deleted.deletion.lineCount_eq) pair) →
              ∃ first second : Fin (sequence.pieces piece).1.data.incidence.lineCount,
                first ≠ second ∧
                pair.1 = Sym2.mk (pieceEmbedding sequence piece labels (pieceLabels piece) first)
                  (pieceEmbedding sequence piece labels (pieceLabels piece) second) := by
  filter_upwards [Section5ActualResidualCurrentLayer.ae_actualReduction_allO_residual_current_layer
    deleted labels hd positive tau (by exact Nat.le_refl 1)] with initial readers
  intro gamma r initialized named
  obtain ⟨targetGamma, actual, targetInitial, admissible, actualNamed, same, active⟩ :=
    readers gamma r initialized named
  refine ⟨targetGamma, actual, targetInitial, admissible, actualNamed, same, ?_⟩
  intro piece query queryPositive bounded pair residual
  let start := ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1
  have finish : tau.1 + start = (piece.1 : ℝ≥0) * tau.1 := by
    calc
      tau.1 + start = ((piece.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      _ = (piece.1 : ℝ≥0) * tau.1 := by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp piece.2).1]
  have upper : query + start ≤ (piece.1 : ℝ≥0) * tau.1 := by
    rw [← finish]
    gcongr
  have wholeHorizon : associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 =
      (ell.1 : ℝ≥0) * tau.1 := by
    change ((ell.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1 = _
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp ell.2).1]
  have timeBound : query + start ≤ associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 := by
    rw [wholeHorizon]
    apply upper.trans
    gcongr
    exact_mod_cast (Finset.mem_Icc.mp piece.2).2
  have afterLower : (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1) < query + start :=
    lt_add_of_pos_left start queryPositive
  have beforeUpper : query + start ≤ (((piece.1 - 1 + 1 : ℕ) : ℝ≥0) * tau.1) := by
    simpa only [Nat.sub_add_cancel (Finset.mem_Icc.mp piece.2).1] using upper
  obtain ⟨first, second, pairEq, firstOccurs, secondOccurs⟩ :=
    active (equation588CandidatePieceLayer piece) (query + start) timeBound afterLower beforeUpper pair residual
  obtain ⟨first, rfl⟩ :=
    (equation588_exists_pieceLine_iff_mem_candidateLinesOccurringAt sequence piece first).mpr firstOccurs
  obtain ⟨second, rfl⟩ :=
    (equation588_exists_pieceLine_iff_mem_candidateLinesOccurringAt sequence piece second).mpr secondOccurs
  have different : first ≠ second := by
    intro equal
    subst second
    apply pair.2
    rw [pairEq]
    exact Sym2.mk_isDiag_iff.mpr rfl
  refine ⟨pieceLabels piece first, pieceLabels piece second,
    fun equal => different ((pieceLabels piece).injective equal), ?_⟩
  simpa only [pieceEmbedding, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply] using pairEq

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5WholeResidualSourcePair
