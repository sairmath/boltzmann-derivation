module

public import Boltzmann.HardSphere.Section5InitialGainFullSourceHistoryCoordinates
public import Boltzmann.HardSphere.Section5InitialGainGeometricMajorant

/-!
# The corrected actual PAPER source bounded by its same whole Q

The existing structural nonroot chart and epsilon identity identify the
corrected history integral with its actual operator product. The proven
whole majorant contains the source's actual gain decoration once. Neither
geometric integrability nor a target weight identity is an assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourceGeometricHistoryIntegral
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5FullSourcePaperHistory (normalizedSections)
open Section5InitialGainRecursiveSource Section5InitialGainFullSourcePaperHistory
open Section5InitialGainPaperHistoryGeometricReadback Section5InitialGainGeometricHistoryProduct
open Section5InitialGainFullSourceHistoryCoordinates Section5InitialGainGeometricMajorant
open Section15StructuralEngine Section5SpliceMeasure
open Section5GeometricOperatorProduct Section5SourcePieceUnsignedQIntegral
open scoped NNReal BigOperators ENNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (choice : SourceChoice (normalizedSections parameters) ell.1 H)

private abbrev source := sequence (normalizedSections parameters) choice
private abbrev structural := Section15StructuralSequence.ofRegular (source choice)
private abbrev whole := Section15StructuralEngine.equation588CandidateMoleculeData (structural choice)
private abbrev raw (piece : PositiveCumulantLayerIndex ell.1) :=
  Section15StructuralEngine.equation588PieceLineToCandidateRaw (structural choice) piece

variable (full : ∀ piece, ((source choice).pieces piece).1.data.IsFull)
  (positiveH : ∀ label ∈ H, 1 ≤ label)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  (boundary : (forest (normalizedSections parameters) choice).Edge → InitialLinkBoundaryConvention)

private abbrev historyCarrier {X R : Type*} (_kernel : X × R → ℝ) := R
private abbrev History :=
  historyCarrier (geometricHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl)
private abbrev NativeNonroot (piece : PositiveCumulantLayerIndex ell.1) :=
  MoleculeNonrootConfiguration d ((source choice).pieces piece).1.data

private def actualInput : Configuration d (whole choice).incidence.lineCount → ℝ :=
  fun initial => (decoratedCandidate (normalizedSections parameters) choice).gain.factor d epsilon *
    sourcePieceUnsignedBirthInput (structural choice) Identity.equivFin tau epsilon fA
      (initialGainSourceBoundary choice boundary) initial

private theorem history_integral_readback
    (coordinates : (∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) ≃ᵐ
      MoleculeNonrootConfiguration d (whole choice))
    (owners : ∀ z piece (line : NonrootLine ((source choice).pieces piece).1.data.layers),
      ∃ target : NonrootLine (whole choice).layers,
        target.1 = raw choice piece line.1 ∧ coordinates z target = z piece line)
    (root : LabelConfiguration d H) :
    (∫⁻ history : History choice full positiveH hd positive tau fA boundary,
      ENNReal.ofReal (geometricHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl
        (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) root, history))) =
      (∏ piece : PositiveCumulantLayerIndex ell.1,
        ENNReal.ofReal (associatedIntegralEpsilonFactor d ((source choice).pieces piece).1.data epsilon)) *
      ∫⁻ z : ∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece,
        ENNReal.ofReal (operatorProduct (structural choice)
          (section5FullSourcePieceDeletion (structural choice) full)
          Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
          (actualInput choice (epsilon := epsilon) tau fA boundary)
          (assembleMoleculeConfiguration Identity.equivFin (fullSourceLiteralRootChart choice root, coordinates z))) := by
  let rootRead := Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) root
  let kernel := geometricHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl
  let integrand := fun z : ∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece =>
    ENNReal.ofReal (operatorProduct (structural choice)
      (section5FullSourcePieceDeletion (structural choice) full)
      Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
      (actualInput choice (epsilon := epsilon) tau fA boundary)
      (assembleMoleculeConfiguration Identity.equivFin (fullSourceLiteralRootChart choice root, coordinates z)))
  let factor := ∏ piece : PositiveCumulantLayerIndex ell.1,
    associatedIntegralEpsilonFactor d ((source choice).pieces piece).1.data epsilon
  have factorNonnegative : 0 ≤ factor :=
    Finset.prod_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos positive).le)
  have reindex := (measurePreserving_fullSourcePiecesToHistory choice full positiveH hd positive tau fA boundary).lintegral_comp_emb
    (fullSourcePiecesToHistory choice full positiveH hd positive tau fA boundary).measurableEmbedding
    (fun history => ENNReal.ofReal (kernel (rootRead, history)))
  have pointwise (z : ∀ piece : PositiveCumulantLayerIndex ell.1, NativeNonroot (d := d) choice piece) :
      ENNReal.ofReal (kernel (rootRead, fullSourcePiecesToHistory choice full positiveH hd positive tau fA boundary z)) =
        ENNReal.ofReal factor * integrand z := by
    have read := fullSource_geometricHistory_eq_operatorProduct choice full positiveH hd positive tau fA boundary
      (assembleMoleculeConfiguration Identity.equivFin (fullSourceLiteralRootChart choice root, coordinates z))
    rw [fullSourceHistoryCoordinates_read choice full positiveH hd positive tau fA boundary coordinates owners root z] at read
    change kernel (rootRead, fullSourcePiecesToHistory choice full positiveH hd positive tau fA boundary z) = _ at read
    rw [read, ENNReal.ofReal_mul factorNonnegative]
    rfl
  change (∫⁻ history, ENNReal.ofReal (kernel (rootRead, history))) = _
  rw [← reindex]
  simp_rw [pointwise]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos positive).le)

/-- The same whole geometric Q at the original literal terminal roots,
with its actual initial gain decoration and every original ordinary link. -/
def fullSourceWholeGeometricMajorant (root : LabelConfiguration d H) : ℝ≥0∞ :=
  initialGainGeometricUnsignedIntegral (decoratedCandidate (normalizedSections parameters) choice).gain
    (section5FullSourceWholeDeletion (structural choice) full) Identity.equivFin (by exact le_rfl)
    hd positive tau fA (initialGainSourceBoundary choice boundary) (fullSourceLiteralRootChart choice root)

private theorem ae_geometricHistory_whole_majorant :
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      (∫⁻ history : History choice full positiveH hd positive tau fA boundary,
        ENNReal.ofReal (geometricHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl
          (Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) root, history))) ≤
        fullSourceWholeGeometricMajorant choice full hd positive tau fA boundary root := by
  obtain ⟨coordinates, owners, preserving, factor, _shear⟩ :=
    structuralSplice_nonrootVolume_epsilon_and_finalShear (structural choice) d epsilon positive
  have majorant := ae_root_initialGainBirthProduct_lintegral_le_absoluteQ (source choice) full
    (decoratedCandidate (normalizedSections parameters) choice).gain
    (section5FullSourceWholeDeletion (structural choice) full)
    (section5FullSourcePieceDeletion (structural choice) full)
    Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
  filter_upwards [(measurePreserving_fullSourceLiteralRootChart (d := d) choice).quasiMeasurePreserving.ae majorant]
    with root good
  rw [history_integral_readback choice full positiveH hd positive tau fA boundary coordinates owners root]
  let integrand : MoleculeNonrootConfiguration d (whole choice) → ℝ≥0∞ := fun nonroot =>
    ENNReal.ofReal (operatorProduct (structural choice)
      (section5FullSourcePieceDeletion (structural choice) full)
      Identity.equivFin (fun _ => Identity.equivFin) hd positive tau
      (actualInput choice (epsilon := epsilon) tau fA boundary)
      (assembleMoleculeConfiguration Identity.equivFin (fullSourceLiteralRootChart choice root, nonroot)))
  have reindex := preserving.lintegral_comp_emb coordinates.measurableEmbedding integrand
  have prefactor : (∏ piece : PositiveCumulantLayerIndex ell.1,
      ENNReal.ofReal (associatedIntegralEpsilonFactor d ((source choice).pieces piece).1.data epsilon)) =
      ENNReal.ofReal (associatedIntegralEpsilonFactor d (whole choice) epsilon) := by
    rw [factor, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (associatedIntegralEpsilonFactor_pos positive).le)]
    exact Finset.prod_congr rfl (fun _ _ => rfl)
  change _ * (∫⁻ z, integrand (coordinates z)) ≤ _
  rw [reindex, prefactor]
  exact good fA (initialGainSourceBoundary choice boundary)

/-- The corrected original PAPER source is bounded by its same decorated
whole geometric Q. Input L1 supplies the real history section; no output L1,
geometric integrability, or majorant premise is introduced. -/
theorem ae_fullSourcePaperHistory_whole_majorant
    (small : epsilon ≤ 1)
    (capPositive : ∀ piece : PositiveCumulantLayerIndex ell.1, 1 ≤ parameters.Lambda piece.1)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (initialL1 : Integrable (fA 0))
    (factorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 → Integrable (fA ((n : ℝ≥0) * tau.1))) :
    let read := Equation588TerminalAnchoredCanonicalWeight.terminalConfiguration (source choice) (d := d)
    ∀ᵐ root : LabelConfiguration d H ∂volume,
      Integrable (fun history : History choice full positiveH hd positive tau fA boundary =>
        paperHistoryKernel choice full positiveH hd positive tau fA boundary ell.1 le_rfl (read root, history)) ∧
      ENNReal.ofReal (paperNestedWeight choice full positiveH hd positive tau fA boundary ell.1 le_rfl (read root)) ≤
        fullSourceWholeGeometricMajorant choice full hd positive tau fA boundary root := by
  have paper := ae_fullSourcePaperHistory_geometric_integral_majorant choice full positiveH hd positive tau fA boundary
    small capPositive f0 finite initialL1 factorL1
  have geometric := ae_geometricHistory_whole_majorant choice full positiveH hd positive tau fA boundary
  filter_upwards [paper, geometric] with root paperBound geometricBound
  exact ⟨paperBound.1, paperBound.2.trans geometricBound⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourceGeometricHistoryIntegral
