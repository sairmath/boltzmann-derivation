module

public import Boltzmann.HardSphere.Section5GeometricCompositionFibers

/-!
# The actual ordered geometric operators with the original piece indicator

The existing ordered finite-fiber expansion and original T1/T2 shear
charts convert the new actual geometric raw-fiber identity to the literal
ordered piece operators. The selected whole unsigned operator retains the
same original piece-support indicator on its input. Its deletion is the
remaining reverse geometric support step, not an assumption hidden in the
proof. One output conull set precedes ALL arbitrary real densities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricOperatorPieceIndicator
open Classical Boltzmann.Molecule MeasureTheory Set
open Section15StructuralEngine.Section5GeometricSourceStages
open Section15StructuralEngine.Section5GeometricOperatorProduct
open Section5GeometricCompositionFibers Definition322323GeometricDynamicsIntegral
open scoped NNReal
noncomputable section

/-- The exact original geometric ordered product equals the whole
geometric unsigned operator with the original piece indicator and literal
T1/T2 shears. No sign, separability, integrability, summability, support
comparison or endpoint equality premise is imposed on the density. The
piece indicator is explicit; this is not yet the unmasked (5.92). -/
theorem ae_geometricOperatorProduct_eq_whole_with_piece_indicator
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
        operatorProduct (Section15StructuralSequence.ofRegular sequence)
          deleted labels pieceLabels hd positive tau density output =
        geometricUnsignedOperator globalDeleted labels hd positive tau
          ((originalPieceSupport sequence deleted labels pieceLabels hd positive tau).indicator
            (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial)))
          (equation593FinalShear labels (tau.1 : ℝ) output) := by
  let source := equation588CandidateMoleculeData sequence
  let structural := Section15StructuralSequence.ofRegular sequence
  let stage := Section15StructuralEngine.Section5GeometricSourceStages.stage
    structural deleted labels pieceLabels hd positive tau
  let support := originalPieceSupport sequence deleted labels pieceLabels hd positive tau
  let finalChart : Configuration d source.incidence.lineCount ≃ᵐ Configuration d source.incidence.lineCount :=
    MeasurableEquiv.piCongrRight fun particle => Kinetic.freeTransportMeasurableEquiv
      (equation593FinalShearDuration source (tau.1 : ℝ) (labels.symm particle))
  have finalPreserving : MeasurePreserving finalChart volume volume :=
    volume_preserving_pi fun particle => Kinetic.measurePreserving_freeTransport
      (equation593FinalShearDuration source (tau.1 : ℝ) (labels.symm particle))
  have transported := ae_originalPieceSupport_geometric_raw_fibers
    sequence full globalDeleted deleted labels pieceLabels hd positive tau
  filter_upwards [finalPreserving.quasiMeasurePreserving.ae transported] with output equal
  intro density
  have raw := (equal.1 (fun initial => density
    (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))).2.2
  have raw' : geometricUnsignedOperator globalDeleted labels hd positive tau
      (support.indicator (fun initial => density
        (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))) (finalChart output) =
      ∑' initial : {initial // finalChart (stage ell.1 le_rfl initial) = finalChart output},
        support.indicator (fun initial => density
          (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial)) initial.1 := by
    unfold geometricUnsignedOperator
    simp only [indicator_indicator]
    exact raw
  rw [operatorProduct_eq_rawFiber]
  have fiberEq : (fun initial => finalChart (stage ell.1 le_rfl initial) = finalChart output) =
      (fun initial => stage ell.1 le_rfl initial = output) := by
    funext initial
    exact propext finalChart.injective.eq_iff
  rw [fiberEq] at raw'
  exact raw'.symm

end
end Boltzmann.HardSphere.Section5GeometricOperatorPieceIndicator
