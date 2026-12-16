module

public import Boltzmann.HardSphere.Section5GeometricProductMajorantIntegral
public import Boltzmann.Molecule.InitialGainWeight

/-!
# One initial gain in the same whole geometric Q integral

The actual corrected PAPER history feeds the original geometric product
with its initial gain times the original birth/H0/link input. The existing
whole-product comparison applies to this input directly. Linearity of the
same whole fiber sum and positive integral extracts that gain exactly once.
No geometric integrability, new dynamics or product bound is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainGeometricMajorant
open Classical Boltzmann.Molecule MeasureTheory
open Definition322323GeometricDynamicsIntegral
open Section15StructuralEngine.Section5GeometricOperatorProduct
open Section15StructuralEngine.Section5SourcePieceUnsignedQIntegral
open Section5GeometricProductMajorantIntegral
open scoped NNReal ENNReal
noncomputable section

private theorem native_const_mul {data : MoleculeData}
    (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (coefficient : ℝ)
    (density : Configuration d data.incidence.lineCount → ℝ)
    (output : Configuration d data.incidence.lineCount) :
    geometricUnsignedOperator deleted labels hd positive tau
        (fun initial => coefficient * density initial) output =
      coefficient * geometricUnsignedOperator deleted labels hd positive tau density output := by
  unfold geometricUnsignedOperator
  rw [← tsum_mul_left]
  apply tsum_congr
  intro initial
  by_cases member : initial.1 ∈ geometricReductionSupport deleted labels hd positive tau
  · simp only [Set.indicator_of_mem member]
  · simp only [Set.indicator_of_notMem member, mul_zero]

/-- The actual unsigned whole integral with the corrected Q input.
Its root, all nonroot variables, flow and epsilon prefactor are unchanged. -/
def initialGainGeometricUnsignedIntegral {data : MoleculeData}
    (gain : InitialGainSet data) (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) : ℝ≥0∞ :=
  ENNReal.ofReal (associatedIntegralEpsilonFactor d data epsilon) *
    ∫⁻ nonroot : MoleculeNonrootConfiguration d data, ENNReal.ofReal
      (geometricUnsignedOperator deleted labels hd positive tau
        (fun initial => |gain.associatedInputQ lowest labels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary deleted.deletion.source_wellFormed
            labels epsilon boundary) initial|)
        (assembleMoleculeConfiguration labels (root, nonroot)))

/-- The same initial gain is extracted once, including infinite positive
integrals. This is an identity of the genuine corrected Q input. -/
theorem initialGainGeometricUnsignedIntegral_eq {data : MoleculeData}
    (gain : InitialGainSet data) (deleted : AllODeletedCMolecule data)
    (labels : NormalizedLineLabeling data.incidence)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (root : MoleculeRootConfiguration d data) :
    initialGainGeometricUnsignedIntegral gain deleted labels lowest hd positive tau fA boundary root =
      ENNReal.ofReal (gain.factor d epsilon) *
        geometricUnsignedIntegral deleted labels lowest hd positive tau fA boundary root := by
  unfold initialGainGeometricUnsignedIntegral InitialGainSet.associatedInputQ
  simp_rw [abs_mul, abs_of_pos (gain.factor_pos d positive), native_const_mul,
    ENNReal.ofReal_mul (gain.factor_pos d positive).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_left_comm _ _ _

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
  (full : ∀ piece, (sequence.pieces piece).1.data.IsFull)
  (gain : InitialGainSet (equation588CandidateMoleculeData sequence))
  (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
  (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
  (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
  (pieceLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

include full in
/-- The corrected actual birth input is bounded by the corrected SAME
whole Q. The initial gain is part of the input, not an additional gain
attached at every step. The root conull set precedes all fA/boundary choices. -/
theorem ae_root_initialGainBirthProduct_lintegral_le_absoluteQ :
    let structural := Section15StructuralSequence.ofRegular sequence
    let source := equation588CandidateMoleculeData sequence
    ∀ᵐ root : MoleculeRootConfiguration d source ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d)
        (boundary : source.incidence.Link → InitialLinkBoundaryConvention),
      let input := fun initial => gain.factor d epsilon *
        sourcePieceUnsignedBirthInput structural labels tau epsilon fA boundary initial
      ENNReal.ofReal (associatedIntegralEpsilonFactor d source epsilon) *
        (∫⁻ nonroot : MoleculeNonrootConfiguration d source, ENNReal.ofReal
          (operatorProduct structural deleted labels pieceLabels hd positive tau input
            (assembleMoleculeConfiguration labels (root, nonroot)))) ≤
        initialGainGeometricUnsignedIntegral gain globalDeleted labels (by exact Nat.le_refl 1)
          hd positive tau fA boundary root := by
  filter_upwards [ae_root_geometricOperatorProduct_lintegral_le_whole sequence full globalDeleted
    deleted labels pieceLabels hd positive tau] with root bound
  intro fA boundary
  let structural := Section15StructuralSequence.ofRegular sequence
  let input := fun initial => gain.factor d epsilon *
    sourcePieceUnsignedBirthInput structural labels tau epsilon fA boundary initial
  have nonnegative (initial) : 0 ≤ input initial := by
    have shifted := sourcePieceUnsignedBirthInput_comp_initialShear structural labels tau positive fA boundary
      ((equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ)).symm initial)
    rw [MeasurableEquiv.apply_symm_apply] at shifted
    apply mul_nonneg (gain.factor_pos d positive).le
    rw [shifted]
    exact abs_nonneg _
  have result := bound input nonnegative
  have inputs := fun initial => sourcePieceUnsignedBirthInput_comp_initialShear
    structural labels tau positive fA boundary initial
  simpa only [structural, input, inputs, initialGainGeometricUnsignedIntegral,
    InitialGainSet.associatedInputQ, abs_mul, abs_of_pos (gain.factor_pos d positive),
    absoluteAssociatedInputQ] using result

end
end Boltzmann.HardSphere.Section5InitialGainGeometricMajorant
