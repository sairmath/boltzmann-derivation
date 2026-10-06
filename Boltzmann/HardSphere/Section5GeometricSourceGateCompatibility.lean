module

public import Boltzmann.HardSphere.Section5GeometricSupportedGate
public import Boltzmann.HardSphere.Section5GeometricSourceStagesAE

/-!
# Genuine geometric gate compatibility at all original source-piece inputs

The actual T1 and ordered genuine geometric stage maps pull back the
proved selected-support compatibility to ONE original whole-input conull
set. Every original piece and all its particle coordinates are retained.
Each actual C-reader is fixed before its local query, pair and history.
The closed local horizon is the literal single-layer width, including zero
and the terminal endpoint. Whole/piece support transfer is not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSourceGateCompatibility
open Classical Boltzmann.Molecule MeasureTheory
open Section5GeometricSourceStages Section5GeometricSourceStagesAE
open Definition317GeometricGateNormalForm Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- On ONE original whole-input conull set, every genuinely supported
original source piece has ONE actual named admissible C-reader, with all
closed local phases, and no excess geometric acceptance at any physical
precollisional pair. The implication assumes only each piece's EXISTING
support and does not require or conclude whole selected support. -/
theorem ae_sourcePieceSupport_gate_compatibility
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ piece : PositiveCumulantLayerIndex ell.1,
        let pieceInitial := fun particle => stage sequence deleted labels pieceLabels hd positive tau
          (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
          (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))
        pieceInitial ∈ geometricReductionSupport (deleted piece) (pieceLabels piece) hd positive tau →
        ∃ (targetGamma : RawTrajectory d (deleted piece).target.incidence.lineCount)
          (actual : AssociatedTopologicalReduction (deleted piece).target epsilon targetGamma tau.1),
          targetGamma 0 = (deleted piece).deletion.definition73PhysicalConfigurationMeasurableEquiv d pieceInitial ∧
          AdmissibleTrajectory epsilon targetGamma ∧
          actual.lineParticleEquiv = (deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece) ∧
          (∀ time ≤ tau.1, ∀ particle,
            targetGamma time (finCongr (deleted piece).deletion.lineCount_eq particle) =
              geometricAllOTrajectory (deleted piece) (pieceLabels piece) hd positive tau pieceInitial time particle) ∧
          ∀ query : ℝ≥0, query ≤ tau.1 →
            ∀ pair : DistinctParticlePair (deleted piece).target.incidence.lineCount,
              ParticlePairPrecollisionalAt epsilon targetGamma query pair →
              let targetLabels := (deleted piece).deletion.transportNormalizedLineLabeling (pieceLabels piece)
              let actualGate := MoleculePrescribedGate (deleted piece).target targetLabels (actual.completedBefore query) pair
              (InitialPastResidual targetLabels actual query pair → actualGate) ∧
              ∀ history : AdmissibleHistory d (deleted piece).target.incidence.lineCount epsilon query,
                history.1 = restrictTrajectory targetGamma query →
                (definition317GeometricGoverning tau.1 targetLabels query history pair = true ↔ actualGate) := by
  have lowest (piece : PositiveCumulantLayerIndex ell.1) :
      1 ≤ (sequence.pieces piece).1.data.layers.bounds.ellLo := by
    rw [(sequence.piece_singleLayer piece).1]
    exact (Finset.mem_Icc.mp piece.2).1
  have inputs := ae_inputs sequence deleted labels pieceLabels hd positive tau _
    (fun piece => Section5GeometricSupportedGate.ae_geometricSupport_gate_compatibility
      (deleted piece) (pieceLabels piece) hd positive tau (lowest piece))
  filter_upwards [inputs] with initial compatible
  intro piece
  have horizon : associatedTransportTime (sequence.pieces piece).1.data tau.1 = tau.1 := by
    simp only [associatedTransportTime, associatedLayerCount,
      (sequence.piece_singleLayer piece).1, (sequence.piece_singleLayer piece).2,
      Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  simpa only [horizon] using compatible piece

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5GeometricSourceGateCompatibility
