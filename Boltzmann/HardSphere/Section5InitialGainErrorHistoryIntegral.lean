module

public import Boltzmann.HardSphere.Section5InitialGainErrorHistoryProduct
public import Boltzmann.HardSphere.Section5InitialGainStructuralGeometricMajorant

/-!
# The actual exceptional PAPER row reaches its same decorated whole Q

The corrected prefix and original exceptional terminal use their actual
joint history. Its proven piece chart and the existing structural nonroot
chart give the same operator integral. The structural majorant then keeps
the full initial forest and its single gain factor on the original roots.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryIntegral
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperSum
open Section5InitialGainErrorSource Section5InitialGainErrorPaperBound
open Section5InitialGainErrorHistoryInput Section5InitialGainErrorHistoryComparison
open Section5InitialGainErrorHistoryCoordinates Section5InitialGainErrorHistoryProduct
open Section5InitialGainGeometricMajorant Section5InitialGainStructuralGeometricMajorant
open Section15StructuralEngine Section5SpliceMeasure
open Section5GeometricOperatorProduct Section5SourcePieceUnsignedQIntegral
open scoped NNReal BigOperators ENNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {N s : ℕ}
  (two : 2 ≤ ell.1)
  (retained : FullErrorRetainedClass (N := N) (ell := ell.1) (s := s)
    (parameters := parameters.definition57ParametersAt ell))
  (H : Finset ℕ)
  (included : H ⊆ (fullErrorRetainedOneLayer retained).molecule.labels.labelSet)

private abbrev terminal := (fullErrorRetainedOneLayer retained).molecule

section Choice
variable (choice : SourceChoice (normalizedSections parameters) (ell.1 - 1) H)

private abbrev prior := sequence (ell := prefixLayer two) (normalizedSections parameters) choice
private abbrev S := errorSourceSequence two retained H included choice
private abbrev whole := Section15StructuralEngine.equation588CandidateMoleculeData (S two retained H included choice)

variable (full : ∀ piece, ((prior two H choice).pieces piece).1.data.IsFull)
  (positiveH : ∀ label ∈ H, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (ell := prefixLayer two) (normalizedSections parameters) choice).Edge → InitialLinkBoundaryConvention)

private abbrev NativeNonroot (piece : PositiveCumulantLayerIndex ell.1) :=
  MoleculeNonrootConfiguration d ((S two retained H included choice).pieces piece).1.data
private abbrev JointHistory :=
  MoleculeNonrootConfiguration d (terminal retained).data × ErrorHistory two H ⟨choice, full⟩ (d := d)

private def actualInput : Configuration d (whole two retained H included choice).incidence.lineCount → ℝ :=
  fun initial => (decoratedErrorSource two retained H included choice).gain.factor d epsilon *
    sourcePieceUnsignedBirthInput (S two retained H included choice) Identity.equivFin tau epsilon fA
      (errorSourceInitialBoundary two retained H included choice boundary) initial

private theorem history_integral_readback
    (coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1,
        NativeNonroot (d := d) two retained H included choice piece) ≃ᵐ
      MoleculeNonrootConfiguration d (whole two retained H included choice))
    (owners : ∀ z piece (line : NonrootLine ((S two retained H included choice).pieces piece).1.data.layers),
      ∃ target : NonrootLine (whole two retained H included choice).layers,
        target.1 = Section15StructuralEngine.equation588PieceLineToCandidateRaw
          (S two retained H included choice) piece line.1 ∧ coordinates z target = z piece line)
    (root : MoleculeRootConfiguration d (terminal retained).data) :
    (∫⁻ paired : JointHistory (d := d) two retained H choice full,
      ENNReal.ofReal (errorSourceGeometricHistoryKernel two retained H included positiveH
        ⟨choice, full⟩ hd positive tau fA boundary root paired)) =
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        ENNReal.ofReal (associatedIntegralEpsilonFactor d ((S two retained H included choice).pieces piece).1.data epsilon)) *
      ∫⁻ z : ∀ piece : PositiveCumulantLayerIndex ell.1,
          NativeNonroot (d := d) two retained H included choice piece,
        ENNReal.ofReal (operatorProduct (S two retained H included choice)
          (section5FullSourcePieceDeletion (S two retained H included choice)
            (errorSourceSequence_isFull two retained H included choice full))
          Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
          (actualInput two retained H included choice (epsilon := epsilon) tau fA boundary)
          (assembleMoleculeConfiguration Identity.equivFin
            (rootChart two retained H included choice root, coordinates z))) := by
  let kernel := errorSourceGeometricHistoryKernel two retained H included positiveH
    ⟨choice, full⟩ hd positive tau fA boundary root
  let integrand := fun z : ∀ piece : PositiveCumulantLayerIndex ell.1,
      NativeNonroot (d := d) two retained H included choice piece =>
    ENNReal.ofReal (operatorProduct (S two retained H included choice)
      (section5FullSourcePieceDeletion (S two retained H included choice)
        (errorSourceSequence_isFull two retained H included choice full))
      Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
      (actualInput two retained H included choice (epsilon := epsilon) tau fA boundary)
      (assembleMoleculeConfiguration Identity.equivFin
        (rootChart two retained H included choice root, coordinates z)))
  let factor := ∏ piece : PositiveCumulantLayerIndex ell.1,
    associatedIntegralEpsilonFactor d ((S two retained H included choice).pieces piece).1.data epsilon
  have factorNonnegative : 0 ≤ factor :=
    Finset.prod_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos positive).le)
  have reindex := (piecesToJoint_preserving two retained H included choice full hd positive tau fA boundary).lintegral_comp_emb
    (piecesToJoint two retained H included choice full hd positive tau fA boundary).measurableEmbedding
    (fun paired => ENNReal.ofReal (kernel paired))
  have pointwise (z : ∀ piece : PositiveCumulantLayerIndex ell.1,
      NativeNonroot (d := d) two retained H included choice piece) :
      ENNReal.ofReal (kernel (piecesToJoint two retained H included choice full hd positive tau fA boundary z)) =
        ENNReal.ofReal factor * integrand z := by
    have read := errorSource_geometricHistory_eq_operatorProduct two retained H included choice full hd positive tau fA boundary
      (assembleMoleculeConfiguration Identity.equivFin
        (rootChart two retained H included choice root, coordinates z))
    rw [coordinates_read two retained H included choice full hd positive tau fA boundary coordinates owners root z] at read
    change kernel (piecesToJoint two retained H included choice full hd positive tau fA boundary z) = _ at read
    rw [read, ENNReal.ofReal_mul factorNonnegative]
    rfl
  change (∫⁻ paired, ENNReal.ofReal (kernel paired)) = _
  refine reindex.symm.trans ((lintegral_congr pointwise).trans ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos positive).le)

/-- The actual exceptional whole Q on the original terminal roots,
with the same complete initial forest and the same gain decoration. -/
def errorSourceWholeGeometricMajorant
    (root : MoleculeRootConfiguration d (terminal retained).data) : ℝ≥0∞ :=
  initialGainGeometricUnsignedIntegral (decoratedErrorSource two retained H included choice).gain
    (section5FullSourceWholeDeletion (S two retained H included choice)
      (errorSourceSequence_isFull two retained H included choice full))
    Identity.equivFin (by exact le_rfl) hd positive tau fA
    (errorSourceInitialBoundary two retained H included choice boundary)
    (rootChart two retained H included choice root)

private theorem ae_geometricHistory_whole_majorant :
    ∀ᵐ root : MoleculeRootConfiguration d (terminal retained).data ∂volume,
      (∫⁻ paired : JointHistory (d := d) two retained H choice full,
        ENNReal.ofReal (errorSourceGeometricHistoryKernel two retained H included positiveH
          ⟨choice, full⟩ hd positive tau fA boundary root paired)) ≤
        errorSourceWholeGeometricMajorant two retained H included choice full hd positive tau fA boundary root := by
  obtain ⟨coordinates, owners, preserving, factor, _shear⟩ :=
    structuralSplice_nonrootVolume_epsilon_and_finalShear (S two retained H included choice) d epsilon positive
  have majorant := ae_root_initialGainStructuralBirthProduct_lintegral_le_absoluteQ
    (S two retained H included choice) (errorSourceSequence_isFull two retained H included choice full)
    (decoratedErrorSource two retained H included choice).gain
    (section5FullSourceWholeDeletion (S two retained H included choice)
      (errorSourceSequence_isFull two retained H included choice full))
    (section5FullSourcePieceDeletion (S two retained H included choice)
      (errorSourceSequence_isFull two retained H included choice full))
    Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
  filter_upwards [(rootChart_preserving (d := d) two retained H included choice).quasiMeasurePreserving.ae majorant]
    with root good
  rw [history_integral_readback two retained H included choice full positiveH hd positive tau fA boundary coordinates owners root]
  let integrand : MoleculeNonrootConfiguration d (whole two retained H included choice) → ℝ≥0∞ := fun nonroot =>
    ENNReal.ofReal (operatorProduct (S two retained H included choice)
      (section5FullSourcePieceDeletion (S two retained H included choice)
        (errorSourceSequence_isFull two retained H included choice full))
      Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
      (actualInput two retained H included choice (epsilon := epsilon) tau fA boundary)
      (assembleMoleculeConfiguration Identity.equivFin
        (rootChart two retained H included choice root, nonroot)))
  have reindex := preserving.lintegral_comp_emb coordinates.measurableEmbedding integrand
  have prefactor : (∏ piece : PositiveCumulantLayerIndex ell.1,
      ENNReal.ofReal (associatedIntegralEpsilonFactor d ((S two retained H included choice).pieces piece).1.data epsilon)) =
      ENNReal.ofReal (associatedIntegralEpsilonFactor d (whole two retained H included choice) epsilon) := by
    rw [factor, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos positive).le)]
  change _ * (∫⁻ z, integrand (coordinates z)) ≤ _
  rw [reindex, prefactor]
  exact good fA (errorSourceInitialBoundary two retained H included choice boundary)

end Choice

/-- The original exceptional terminal acting on the corrected PAPER
prefix is bounded by its same actual whole Q. This positive-integral
comparison introduces no output L1 or geometric-integrability premise. -/
theorem ae_errorSourceTerminalGeometricRow_le_wholeMajorant
    (positiveH : ∀ label ∈ H, 1 ≤ label)
    (source : FullSource parameters (prefixLayer two) H)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (boundary : (forest (normalizedSections parameters) source.1).Edge → InitialLinkBoundaryConvention) :
    ∀ᵐ root : MoleculeRootConfiguration d (terminal retained).data ∂volume,
      errorSourceTerminalGeometricRow two retained H included positiveH source hd positive tau fA boundary root ≤
        errorSourceWholeGeometricMajorant two retained H included source.1 source.2 hd positive tau fA boundary root := by
  have paper := ae_errorSourceTerminalGeometricRow_le_geometricHistory
    two retained H included positiveH source hd positive tau fA boundary
  have geometric := ae_geometricHistory_whole_majorant
    two retained H included source.1 source.2 positiveH hd positive tau fA boundary
  filter_upwards [paper, geometric] with root paperBound geometricBound
  exact paperBound.trans geometricBound

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainErrorHistoryIntegral
