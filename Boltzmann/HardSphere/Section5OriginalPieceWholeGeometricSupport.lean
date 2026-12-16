module

public import Boltzmann.HardSphere.Section5OriginalPieceSelectedWholeHistory
public import Boltzmann.HardSphere.Section5SelectedGeometricMixedSupport

/-!
# Original full-piece geometric supports imply whole geometric support

The actual original piece supports supply the identified whole closed
history. The generic mixed-reduction transport consumes that history and
constructs the complete original reduction on the selected whole path.
The original T1/pieces/T2 endpoint is the SAME whole geometric endpoint.
No target support, gate compatibility, history agreement or terminal
condition is assumed. The reverse support direction remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5OriginalPieceWholeGeometricSupport
open Classical Boltzmann.Molecule MeasureTheory
open Section15StructuralEngine.Section5GeometricSourceStages Section15StructuralEngine.Section5GeometricSourceNullImages
open Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

/-- On ONE original initial conull set, genuine geometric supports of
all original full pieces imply genuine geometric support of the original
mixed whole, together with the exact original composition endpoint. -/
theorem ae_geometricPieceSupport_whole_geometric_support
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      let inputs := fun piece particle => stage (Section15StructuralSequence.ofRegular sequence) deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial
        (labels (equation588PieceLineToCandidateRaw sequence piece ((pieceLabels piece).symm particle)))
      (∀ piece : PositiveCumulantLayerIndex ell.1,
        inputs piece ∈ geometricReductionSupport (deleted piece) (pieceLabels piece) hd positive tau) →
      initial ∈ geometricReductionSupport globalDeleted labels hd positive tau ∧
      composition (Section15StructuralSequence.ofRegular sequence) deleted labels pieceLabels hd positive tau initial =
        geometricAllOTrajectory globalDeleted labels hd positive tau initial
          (associatedTransportTime (equation588CandidateMoleculeData sequence) tau.1) := by
  filter_upwards
    [Section5OriginalPieceSelectedWholeHistory.ae_geometricPieceSupport_selected_whole_history
      sequence full globalDeleted deleted labels pieceLabels hd positive tau,
     Section5SelectedGeometricMixedSupport.ae_actualReduction_selected_geometric_reduction_of_closed_history
      globalDeleted labels hd positive tau (show 1 ≤ (equation588CandidateMoleculeData sequence).layers.bounds.ellLo from le_rfl)]
    with initial assembled transport
  dsimp only
  intro supported
  obtain ⟨gamma, actual, initialized, named, history, endpoint⟩ := assembled supported
  obtain ⟨selected, selectedNamed, _sameOriginalTimes⟩ :=
    transport gamma actual initialized named (trajectoryPrefixEquivalent_iff.mpr history)
  exact ⟨⟨selected, selectedNamed⟩, endpoint⟩

end
end Boltzmann.HardSphere.Section5OriginalPieceWholeGeometricSupport
