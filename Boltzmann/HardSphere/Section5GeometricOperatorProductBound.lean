module

public import Boltzmann.HardSphere.Section5GeometricOperatorPieceIndicator

/-!
# Whole geometric majorant for the original ordered piece operators

The proved product identity retains the original piece-support indicator.
For nonnegative inputs this indicator can be dropped by positivity of the
actual supported-fiber sum. This gives the direction needed by (5.95),
without asserting the reverse support implication or the equality (5.92).
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5GeometricOperatorProductBound
open Classical Boltzmann.Molecule MeasureTheory Set
open Section15StructuralEngine.Section5GeometricOperatorProduct
open Definition322323GeometricDynamicsIntegral
noncomputable section

/-- The genuine whole unsigned operator preserves pointwise order.
All supported fibers are already summable for arbitrary real densities. -/
theorem geometricUnsignedOperator_mono
    {data : MoleculeData} (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : Configuration d data.incidence.lineCount → ℝ)
    (ordered : ∀ initial, first initial ≤ second initial)
    (output : Configuration d data.incidence.lineCount) :
    geometricUnsignedOperator deleted labels hd positive tau first output ≤
      geometricUnsignedOperator deleted labels hd positive tau second output := by
  apply Summable.tsum_le_tsum _
    (summable_geometricSupportedFiber deleted labels hd positive tau first output)
    (summable_geometricSupportedFiber deleted labels hd positive tau second output)
  intro initial
  exact Set.indicator_le_indicator (ordered initial.1)

/-- One original output conull set precedes every nonnegative density.
The original product is bounded by the SAME whole geometric operator with
exactly the original T1 and T2 shears; no reverse-support premise is used. -/
theorem ae_geometricOperatorProduct_le_whole
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ density : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ,
        (∀ initial, 0 ≤ density initial) →
        operatorProduct (Section15StructuralSequence.ofRegular sequence)
          deleted labels pieceLabels hd positive tau density output ≤
        geometricUnsignedOperator globalDeleted labels hd positive tau
          (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
          (equation593FinalShear labels (tau.1 : ℝ) output) := by
  filter_upwards [Section5GeometricOperatorPieceIndicator.ae_geometricOperatorProduct_eq_whole_with_piece_indicator
    sequence full globalDeleted deleted labels pieceLabels hd positive tau] with output identity
  intro density nonnegative
  rw [identity density]
  apply geometricUnsignedOperator_mono
  intro initial
  exact Set.indicator_le_self' (fun current _ => nonnegative _) initial

end
end Boltzmann.HardSphere.Section5GeometricOperatorProductBound
