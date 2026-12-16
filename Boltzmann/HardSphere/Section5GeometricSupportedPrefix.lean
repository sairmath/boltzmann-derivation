module

public import Boltzmann.HardSphere.Section5ActualGeometricPrefix
public import Boltzmann.HardSphere.Section5GeometricSupportedAssembly

/-!
# Genuine whole geometric prefixes assembled from original piece supports

Every supported original geometric piece history assembles into one actual
whole physical reduction with its original labels and input. The SAME
assembled whole history has full geometric relative prefixes throughout
its closed original horizon. Each actual interior collision supplies the
next-atom gate for that same prefix. The local histories and final endpoint
remain exactly those of the genuine original geometric source stages.

The reverse geometric gate and membership in whole SELECTED geometric
support are not consequences asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSupportedPrefix
open Classical Boltzmann.Molecule MeasureTheory
open Section5ActualGeometricPrefix Section5GeometricSupportedAssembly
open Section5GeometricSourceStages Section5GeometricSourceNullImages
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Actual original piece geometric supports construct ONE original whole
physical history, all closed local history readbacks, its composition
endpoint, and full genuine whole relative geometric prefixes. At strict
interior queries actual collisions pass the next-atom gate for the very
same prefix. No whole geometric support or reverse gate is a premise. -/
theorem ae_geometricPieceSupport_whole_prefix
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        (fun particle => stage sequence deleted labels pieceLabels hd positive tau
          (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
          (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))) ∈
            geometricReductionSupport (deleted piece) (pieceLabels piece) hd positive tau) →
      ∃ (gamma : RawTrajectory d (equation588CandidateMoleculeData sequence).incidence.lineCount)
        (actual : AssociatedTopologicalReduction (equation588CandidateMoleculeData sequence) epsilon gamma tau.1),
        gamma 0 = initial ∧ actual.lineParticleEquiv = labels ∧
          composition sequence deleted labels pieceLabels hd positive tau initial =
            gamma (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) ∧
          (∀ piece (query : ℝ≥0), query ≤ tau.1 →
            ∀ line : (sequence.pieces piece).1.data.incidence.Line,
              geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau
                (fun particle => stage sequence deleted labels pieceLabels hd positive tau
                  (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
                  (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle))))
                query ((pieceLabels piece) line) =
                  gamma (query + ((piece.1 - 1 : ℕ) : ℝ≥0) * tau.1)
                    (labels (equation588PieceLineToCandidateRaw sequence piece line))) ∧
          ∀ query : ℝ≥0, query ≤ associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 →
            ∃ completed,
              Definition317GeometricPrefix (epsilon := epsilon) tau.1
                (globalDeleted.deletion.transportNormalizedLineLabeling labels)
                (finiteLabelHistoryEquiv (finCongr globalDeleted.deletion.lineCount_eq) query
                  (restrictTrajectory gamma query)) completed ∧
              ∀ pair : DistinctParticlePair (equation588CandidateMoleculeData sequence).incidence.lineCount,
                query < associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1 →
                ParticlePairCollisionAt epsilon gamma query pair →
                  MoleculePrescribedGate globalDeleted.target
                    (globalDeleted.deletion.transportNormalizedLineLabeling labels) completed
                    (distinctLabelPairCongr (finCongr globalDeleted.deletion.lineCount_eq) pair) := by
  filter_upwards [ae_geometricPieceSupport_original_history sequence deleted labels pieceLabels hd positive tau,
    ae_actualReduction_allO_prefix_geometry globalDeleted labels hd positive tau (by exact Nat.le_refl 1)]
    with initial assembled geometry
  intro supported
  obtain ⟨gamma, actual, initialized, named, endpoint, history⟩ := assembled supported
  exact ⟨gamma, actual, initialized, named, endpoint, history,
    geometry gamma actual initialized named⟩

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSupportedPrefix
