module

public import Boltzmann.HardSphere.Section5GeometricOperatorProductBound
public import Boltzmann.HardSphere.Section5SourcePieceUnsignedQIntegral

/-!
# Original nonroot majorant for the geometric piece product

The proved one-sided product bound is disintegrated in the actual root and
nonroot coordinates. The original T2 shear preserves the nonroot measure
and fixes the same root. The nonnegative integral needs no finiteness or
all-root integrability premise. Original T1 turns the original birth input
into absolute Q, using the existing input theorem.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5GeometricProductMajorantIntegral
open Classical Boltzmann.Molecule MeasureTheory
open Section15StructuralEngine.Section5GeometricOperatorProduct
open Section15StructuralEngine.Section5SourcePieceUnsignedQIntegral
open Section5GeometricOperatorProductBound Definition322323GeometricDynamicsIntegral
open scoped NNReal ENNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
  (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
  (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
  (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
  (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
  (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

include full in
/-- On one original root conull set, all nonnegative inputs satisfy the
actual epsilon-weighted nonroot bound. Infinite nonnegative integrals are
allowed; the final shear is removed at the SAME root. -/
theorem ae_root_geometricOperatorProduct_lintegral_le_whole :
    let source := equation588CandidateMoleculeData sequence
    ∀ᵐ root : MoleculeRootConfiguration d source ∂volume,
      ∀ density : Configuration d source.incidence.lineCount → ℝ,
        (∀ initial, 0 ≤ density initial) →
        ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
          (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
            (operatorProduct (Section15StructuralSequence.ofRegular sequence)
              deleted labels pieceLabels hd positive tau density
              (assembleMoleculeConfiguration labels (root, nonroot)))) ≤
        ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
          (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
            (geometricUnsignedOperator globalDeleted labels hd positive tau
              (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
              (assembleMoleculeConfiguration labels (root, nonroot)))) := by
  let source := equation588CandidateMoleculeData sequence
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d source)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d source)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d source labels
  have inversePreserving : MeasurePreserving chart.symm
      ((volume : Measure (MoleculeRootConfiguration d source)).prod
        (volume : Measure (MoleculeNonrootConfiguration d source)))
      (volume : Measure (Configuration d source.incidence.lineCount)) :=
    (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d source labels).symm
  have operators := ae_geometricOperatorProduct_le_whole sequence full globalDeleted deleted
    labels pieceLabels hd positive tau
  filter_upwards [Measure.ae_ae_of_ae_prod (inversePreserving.quasiMeasurePreserving.ae operators)]
    with root good
  intro density nonnegative
  apply mul_le_mul_right
  let whole := geometricUnsignedOperator globalDeleted labels hd positive tau
    (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
  have bound : (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
      (operatorProduct (Section15StructuralSequence.ofRegular sequence)
        deleted labels pieceLabels hd positive tau density
        (assembleMoleculeConfiguration labels (root, nonroot)))) ≤
      ∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
        (whole (equation593FinalShear labels (tau.1 : ℝ)
          (assembleMoleculeConfiguration labels (root, nonroot)))) := by
    apply lintegral_mono_ae
    filter_upwards [good] with nonroot ordered
    apply ENNReal.ofReal_le_ofReal
    have result := ordered density nonnegative
    simpa only [chart, moleculeConfigurationSplitMeasurableEquiv_symm_apply] using result
  apply bound.trans_eq
  simp_rw [equation593FinalShear_assemble]
  exact (measurePreserving_equation593NonrootShear d source (tau.1 : ℝ)).lintegral_comp_emb
    (equation593NonrootShearMeasurableEquiv d source (tau.1 : ℝ)).measurableEmbedding
    (fun nonroot => ENNReal.ofReal (whole (assembleMoleculeConfiguration labels (root, nonroot))))

include full in
/-- The original birth/H0/link input gives the literal whole absolute-Q
majorant needed in (5.95), on the original nonroot carrier and at AE roots.
No reverse geometric support or unproved real-integrability input is used. -/
theorem ae_root_geometricBirthProduct_lintegral_le_absoluteQ :
    let structural := Section15StructuralSequence.ofRegular sequence
    let source := equation588CandidateMoleculeData sequence
    ∀ᵐ root : MoleculeRootConfiguration d source ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d)
        (boundary : source.incidence.Link → InitialLinkBoundaryConvention),
      let input := sourcePieceUnsignedBirthInput structural labels tau epsilon fA boundary
      ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
        (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
          (operatorProduct structural deleted labels pieceLabels hd positive tau input
            (assembleMoleculeConfiguration labels (root, nonroot)))) ≤
      geometricUnsignedIntegral globalDeleted labels (by exact Nat.le_refl 1)
        hd positive tau fA boundary root := by
  filter_upwards [ae_root_geometricOperatorProduct_lintegral_le_whole sequence full globalDeleted
    deleted labels pieceLabels hd positive tau] with root bound
  intro fA boundary
  let structural := Section15StructuralSequence.ofRegular sequence
  let input := sourcePieceUnsignedBirthInput structural labels tau epsilon fA boundary
  have nonnegative (initial) : 0 ≤ input initial := by
    have shifted := sourcePieceUnsignedBirthInput_comp_initialShear structural labels tau positive fA boundary
      ((equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ)).symm initial)
    rw [MeasurableEquiv.apply_symm_apply] at shifted
    rw [show input initial = _ from shifted]
    exact abs_nonneg _
  have result := bound input nonnegative
  have inputs := fun initial => sourcePieceUnsignedBirthInput_comp_initialShear
    structural labels tau positive fA boundary initial
  simpa only [structural, input, inputs, geometricUnsignedIntegral] using result

end
end Boltzmann.HardSphere.Section5GeometricProductMajorantIntegral
