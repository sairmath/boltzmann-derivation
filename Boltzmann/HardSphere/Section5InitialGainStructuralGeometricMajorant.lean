module

public import Boltzmann.HardSphere.Section5InitialGainGeometricMajorant
public import Boltzmann.HardSphere.Section5ExceptionalTerminalPositiveIntegral

/-!
# The same initial gain at the actual exceptional geometric terminal

Instantiate the existing structural whole-product bound on the corrected
birth input. The terminal remains exceptional. The initial gain occurs
once in the input and once in the identical whole-Q output definition;
no regular-terminal replacement or geometric integrability premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainStructuralGeometricMajorant
open Classical Boltzmann.Molecule MeasureTheory
open Section15StructuralEngine
open Section15StructuralEngine.Section5GeometricOperatorProduct
open Section15StructuralEngine.Section5SourcePieceUnsignedQIntegral
open Section15StructuralEngine.Section5ExceptionalTerminalPositiveIntegral
open Section5InitialGainGeometricMajorant
open scoped NNReal ENNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Section15StructuralSequence parameters ell H)
  (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
  (gain : InitialGainSet (Section15StructuralEngine.equation588CandidateMoleculeData sequence))
  (globalDeleted : AllODeletedCMolecule (Section15StructuralEngine.equation588CandidateMoleculeData sequence))
  (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
  (labels : NormalizedLineLabeling (Section15StructuralEngine.equation588CandidateMoleculeData sequence).incidence)
  (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

include full in
/-- The actual structural source, including an exceptional top, has the
same corrected whole-Q majorant on its original root/nonroot coordinates.
All input densities and initial-link boundaries share one root conull set. -/
theorem ae_root_initialGainStructuralBirthProduct_lintegral_le_absoluteQ :
    let source := Section15StructuralEngine.equation588CandidateMoleculeData sequence
    ∀ᵐ root : MoleculeRootConfiguration d source ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d)
        (boundary : source.incidence.Link → InitialLinkBoundaryConvention),
      let input := fun initial => gain.factor d epsilon *
        sourcePieceUnsignedBirthInput sequence labels tau epsilon fA boundary initial
      ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
        (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
          (operatorProduct sequence deleted labels pieceLabels hd positive tau input
            (assembleMoleculeConfiguration labels (root, nonroot)))) ≤
        initialGainGeometricUnsignedIntegral gain globalDeleted labels (by exact Nat.le_refl 1)
          hd positive tau fA boundary root := by
  filter_upwards [ae_root_structuralGeometricOperatorProduct_lintegral_le_whole sequence full globalDeleted
    deleted labels pieceLabels hd positive tau] with root bound
  intro fA boundary
  let input := fun initial => gain.factor d epsilon *
    sourcePieceUnsignedBirthInput sequence labels tau epsilon fA boundary initial
  have nonnegative (initial) : 0 ≤ input initial := by
    have shifted := sourcePieceUnsignedBirthInput_comp_initialShear sequence labels tau positive fA boundary
      ((equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ)).symm initial)
    rw [MeasurableEquiv.apply_symm_apply] at shifted
    apply mul_nonneg (gain.factor_pos d positive).le
    rw [shifted]
    exact abs_nonneg _
  have result := bound input nonnegative
  have inputs := fun initial => sourcePieceUnsignedBirthInput_comp_initialShear
    sequence labels tau positive fA boundary initial
  simpa only [input, inputs, initialGainGeometricUnsignedIntegral,
    InitialGainSet.associatedInputQ, abs_mul, abs_of_pos (gain.factor_pos d positive),
    absoluteAssociatedInputQ] using result

end
end Boltzmann.HardSphere.Section5InitialGainStructuralGeometricMajorant
