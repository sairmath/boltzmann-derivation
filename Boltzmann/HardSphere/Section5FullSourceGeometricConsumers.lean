module

public import Boltzmann.HardSphere.Section5FullSourceDeletion
public import Boltzmann.HardSphere.Section5OriginalPieceWholeGeometricSupport
public import Boltzmann.HardSphere.Section5GeometricOperatorPieceIndicator

/-!
# Original full-source geometric consumers with deletion supplied

Use the original no-fixed-end source already required by the forward
support and operator theorems. The genuine whole and piece deletion chains
are constructed once by existing full-molecule normalization. Both results
keep the same original support, selected geometric dynamics, clocks and
shears. Reverse support and removal of the piece indicator remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5FullSourceGeometricConsumers
open Classical Boltzmann.Molecule MeasureTheory
open Section15StructuralEngine.Section5GeometricSourceStages
open Section15StructuralEngine.Section5GeometricSourceNullImages
open Section15StructuralEngine.Section5GeometricOperatorProduct
open Definition322323GeometricDynamicsIntegral Section5GeometricCompositionFibers
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Original full pieces supply their own genuine complete deletions and
the whole's deletion. Their actual geometric supports imply the original
whole geometric support and exact composition endpoint on one initial
conull set, with no deletion-existence premise. -/
theorem ae_fullSource_geometricPieceSupport_whole_support
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let structural := Section15StructuralSequence.ofRegular sequence
    let deleted := Section15StructuralEngine.section5FullSourcePieceDeletion structural full
    let globalDeleted := Section15StructuralEngine.section5FullSourceWholeDeletion structural full
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let inputs := fun piece particle => stage structural deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        inputs piece ∈ geometricReductionSupport (deleted piece) (pieceLabels piece) hd positive tau) →
      initial ∈ geometricReductionSupport globalDeleted labels hd positive tau ∧
      composition structural deleted labels pieceLabels hd positive tau initial =
        geometricAllOTrajectory globalDeleted labels hd positive tau initial
          (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) :=
  Section5OriginalPieceWholeGeometricSupport.ae_geometricPieceSupport_whole_geometric_support
    sequence full
    (Section15StructuralEngine.section5FullSourceWholeDeletion (.ofRegular sequence) full)
    (Section15StructuralEngine.section5FullSourcePieceDeletion (.ofRegular sequence) full)
    labels pieceLabels hd positive tau

/-- On one original output conull set before all real densities, the
original full-source operator product has the previously proved exact
piece-indicator formula with its deletion inputs now constructed. The
piece indicator is retained; this is not the unmasked equation (5.92). -/
theorem ae_fullSource_geometricOperatorProduct_with_piece_indicator
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let structural := Section15StructuralSequence.ofRegular sequence
    let deleted := Section15StructuralEngine.section5FullSourcePieceDeletion structural full
    let globalDeleted := Section15StructuralEngine.section5FullSourceWholeDeletion structural full
    ∀ᵐ output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ density : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ,
        operatorProduct structural deleted labels pieceLabels hd positive tau density output =
        geometricUnsignedOperator globalDeleted labels hd positive tau
          ((originalPieceSupport sequence deleted labels pieceLabels hd positive tau).indicator
            (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial)))
          (equation593FinalShear labels (tau.1 : ℝ) output) :=
  Section5GeometricOperatorPieceIndicator.ae_geometricOperatorProduct_eq_whole_with_piece_indicator
    sequence full
    (Section15StructuralEngine.section5FullSourceWholeDeletion (.ofRegular sequence) full)
    (Section15StructuralEngine.section5FullSourcePieceDeletion (.ofRegular sequence) full)
    labels pieceLabels hd positive tau

end
end Boltzmann.HardSphere.Section5FullSourceGeometricConsumers
