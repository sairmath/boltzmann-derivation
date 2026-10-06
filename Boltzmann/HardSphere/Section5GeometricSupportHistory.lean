module

public import Boltzmann.HardSphere.Section5GeometricSupportedStages
public import Boltzmann.HardSphere.Section5GeometricSourceNullImages
public import Boltzmann.HardSphere.Section5SourcePieceAllOStagesForward
public import Boltzmann.HardSphere.Section5StructuralSpliceAllOExistence

/-!
# Original physical history readback on actual geometric piece supports

The supported geometric prefix comparison is combined with actual whole
physical readers. Every original piece line agrees with the same whole
trajectory at its ORIGINAL shifted time, including both layer endpoints.
The T1/pieces/T2 composition recovers the whole physical endpoint on these
simultaneous supports. No selected global geometric support is inferred.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSupportHistory
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricSourceStages Section5GeometricSupportedStages
open Section5GeometricSourceNullImages Section5SourcePieceStages
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- At every closed local query, each actual geometric piece history is
exactly the original whole history on its complete original particle
carrier, with the original absolute layer shift. This comparison requires
actual piece and whole reductions; it supplies no missing support direction. -/
theorem ae_actualSupports_original_history
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let trajectories := fun piece =>
        geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau
          (fun particle => stage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial → whole.lineParticleEquiv = labels →
        ∀ reductions : ∀ piece, AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
          (trajectories piece) tau.1,
          (∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece) →
          ∀ piece (query : ℝ≥0), query ≤ tau.1 →
            ∀ line : (sequence.pieces piece).1.data.incidence.Line,
              trajectories piece query ((pieceLabels piece) line) =
                gamma (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
                  (labels (equation588PieceLineToCandidateRaw sequence piece line)) := by
  let globalDeleted := Classical.choice (structuralSplice_allODeletedCMolecule_nonempty sequence deleted)
  let replayLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece)
  filter_upwards [ae_actualSupports_replayComparison sequence deleted labels pieceLabels hd positive tau,
    ae_actualReduction_sourcePieceAllOStage_inputs sequence globalDeleted deleted labels replayLabels hd positive tau,
    ae_all_iff.mpr (fun piece => Section5SourcePieceTrajectory.ae_actualReduction_sourcePieceAllO_selectedTrajectory
      sequence piece globalDeleted.deletion (deleted piece).deletion labels (replayLabels piece) hd positive tau)]
    with initial comparison inputs histories
  dsimp only
  intro gamma whole initialized named reductions pieceNamed piece query bounded line
  obtain ⟨stages, localHistory⟩ := comparison reductions pieceNamed
  have localRead := localHistory piece query bounded line
  have inputEq : (fun p => stage sequence deleted labels pieceLabels hd positive tau
      (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
      (labels (equation588PieceLineToCandidateRaw sequence piece
        ((deleted piece).deletion.lineEquiv.symm ((replayLabels piece).symm p))))) =
      (fun p => gamma (((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
        (labels (equation588PieceLineToCandidateRaw sequence piece
          ((deleted piece).deletion.lineEquiv.symm ((replayLabels piece).symm p))))) := by
    funext p
    rw [stages]
    exact inputs gamma whole initialized named piece _
  rw [inputEq] at localRead
  exact localRead.symm.trans (histories piece gamma whole initialized named query bounded line)

/-- The literal original T1 / all genuine geometric piece flows / T2
composition agrees with ANY actual original whole reduction at the same
input and labeling whenever the actual piece reductions are also present.
This is a supported physical endpoint comparison, not equation (5.94) on
whole geometric support alone and not a support-factorization theorem. -/
theorem ae_actualSupports_original_endpoint
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let trajectories := fun piece =>
        geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau
          (fun particle => stage sequence deleted labels pieceLabels hd positive tau
            (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
            (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))
      ∀ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (whole : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial → whole.lineParticleEquiv = labels →
        ∀ reductions : ∀ piece, AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
          (trajectories piece) tau.1,
          (∀ piece, (reductions piece).lineParticleEquiv = pieceLabels piece) →
          composition sequence deleted labels pieceLabels hd positive tau initial =
            gamma (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) := by
  let globalDeleted := Classical.choice (structuralSplice_allODeletedCMolecule_nonempty sequence deleted)
  let replayLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece)
  filter_upwards [ae_actualSupports_replayComparison sequence deleted labels pieceLabels hd positive tau,
    Section5SourcePieceComposition.ae_actualReduction_equation594_sourcePieceAllOComposition
      sequence globalDeleted deleted labels replayLabels hd positive tau]
    with initial comparison endpoint
  dsimp only
  intro gamma whole initialized named reductions pieceNamed
  obtain ⟨stages, _localHistory⟩ := comparison reductions pieceNamed
  unfold composition
  rw [stages]
  rw [equation594SourcePieceAllOStage_final]
  exact endpoint gamma whole initialized named

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSupportHistory
