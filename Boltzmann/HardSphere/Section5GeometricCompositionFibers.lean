module

public import Boltzmann.HardSphere.Section5OriginalPieceWholeGeometricSupport
public import Boltzmann.HardSphere.Section5OriginalUnsignedOperatorNaturality
public import Boltzmann.HardSphere.Section5GeometricOperatorProduct

/-!
# Actual geometric composition fibers with the original piece indicator

The proved original piece-to-whole support implication identifies the
composition with the selected whole endpoint on the actual piece support.
The EXISTING public raw-fiber theorem uses both physical null images and
finite supported predecessors to retain ONE output conull set before every
real density and every possibly infinite nonnegative weight. The whole
side keeps the original piece indicator; its removal is exactly the still
separate reverse support obligation. No support equivalence is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricCompositionFibers
open Classical Boltzmann.Molecule MeasureTheory Set
open Section15StructuralEngine.Section5GeometricSourceStages Section15StructuralEngine.Section5GeometricSourceNullImages
open Section15StructuralEngine.Section5GeometricPieceOperators
open Definition322323GeometricDynamicsIntegral
open scoped NNReal ENNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Every original geometric piece indicator evaluated at its literal
T1 and preceding-piece input. The original physical carrier is retained. -/
def originalPieceSupport
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    Set (Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :=
  {initial | ∀ piece, stage (Section15StructuralSequence.ofRegular sequence) deleted labels pieceLabels hd positive tau
    (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
    pieceSupport (Section15StructuralSequence.ofRegular sequence) piece (deleted piece) labels (pieceLabels piece) hd positive tau}

/-- ONE original-output conull set identifies the actual composition raw
fibers with whole geometric fibers restricted by the SAME original piece
indicator. Real absolute summability is derived; all nonnegative weights,
including infinite values, are retained. Reverse support is not assumed. -/
theorem ae_originalPieceSupport_geometric_raw_fibers
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    let source := equation588CandidateMoleculeData sequence
    let pieces := originalPieceSupport sequence deleted labels pieceLabels hd positive tau
    let supported := geometricReductionSupport globalDeleted labels hd positive tau ∩ pieces
    let endpoint := fun initial => geometricAllOTrajectory globalDeleted labels hd positive tau initial
      (associatedTransportTime source tau.1)
    let composite := composition (Section15StructuralSequence.ofRegular sequence) deleted labels pieceLabels hd positive tau
    ∀ᵐ output : Configuration d source.incidence.lineCount ∂volume,
      (∀ density : Configuration d source.incidence.lineCount → ℝ,
        Summable (fun initial : {initial // endpoint initial = output} =>
          supported.indicator (fun x => |density x|) initial.1) ∧
        Summable (fun initial : {initial // composite initial = output} =>
          pieces.indicator (fun x => |density x|) initial.1) ∧
        (∑' initial : {initial // endpoint initial = output}, supported.indicator density initial.1) =
          ∑' initial : {initial // composite initial = output}, pieces.indicator density initial.1) ∧
      ∀ weight : Configuration d source.incidence.lineCount → ℝ≥0∞,
        (∑' initial : {initial // endpoint initial = output}, supported.indicator weight initial.1) =
          ∑' initial : {initial // composite initial = output}, pieces.indicator weight initial.1 := by
  let source := equation588CandidateMoleculeData sequence
  let pieces := originalPieceSupport sequence deleted labels pieceLabels hd positive tau
  let supported := geometricReductionSupport globalDeleted labels hd positive tau ∩ pieces
  let endpoint := fun initial => geometricAllOTrajectory globalDeleted labels hd positive tau initial
    (associatedTransportTime source tau.1)
  let composite := composition (Section15StructuralSequence.ofRegular sequence) deleted labels pieceLabels hd positive tau
  apply Section5OriginalUnsignedOperatorNaturality.ae_raw_fibers_of_supported_null_images
    endpoint composite supported pieces
  · filter_upwards [Section5OriginalPieceWholeGeometricSupport.ae_geometricPieceSupport_whole_geometric_support
      sequence full globalDeleted deleted labels pieceLabels hd positive tau] with initial forward
    have assembled (active : initial ∈ pieces) :
        initial ∈ geometricReductionSupport globalDeleted labels hd positive tau ∧ composite initial = endpoint initial :=
      forward active
    exact ⟨⟨fun active => active.2, fun active => ⟨(assembled active).1, active⟩⟩,
      fun active => (assembled active.2).2.symm⟩
  · intro bad badNull
    have images := volume_associatedReduction_physicalQuery_image_eq_zero
      (data := source) (lt_of_lt_of_le (by decide : 0 < 2) hd) positive tau.1
      (associatedTransportTime source tau.1) ⟨zero_le, le_rfl⟩ bad badNull
    apply measure_mono_null _ images
    rintro output ⟨initial, ⟨inBad, ⟨actual, _named⟩, _pieces⟩, rfl⟩
    refine ⟨geometricAllOTrajectory globalDeleted labels hd positive tau initial, actual, ?_, rfl⟩
    rw [geometricAllOTrajectory_zero]
    exact inBad
  · intro bad badNull
    exact measure_mono_null (image_mono inter_subset_left)
      (volume_composition_image_of_null (Section15StructuralSequence.ofRegular sequence)
        deleted labels pieceLabels hd positive tau bad badNull)
  · intro output
    apply (finite_geometricSupportedFiber globalDeleted labels hd positive tau output).subset
    exact fun _ member => ⟨member.1, member.2.1⟩

end
end Boltzmann.HardSphere.Section5GeometricCompositionFibers
