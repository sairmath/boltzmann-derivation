module

public import Boltzmann.HardSphere.Section5ActualSectorInputL1
public import Boltzmann.HardSphere.AlexanderModifiedNullImages

/-!
# Original actual retained outputs respect AE input density equality

Reuse the already proved forward-null image laws for the SAME complete
raw fibers. The geometric chronological multiplier and frozen-complement
operator remain unchanged. This permits a symmetric representative of the
actual density without a pointwise symmetry assumption on selected dynamics.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal
noncomputable section

private theorem raw_density_congr {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (mu : Measure X) (nu : Measure Y) (flow : X → Y)
    (nullImage : ∀ bad : Set X, mu bad = 0 → nu (flow '' bad) = 0)
    (first second : X → ℝ) (same : first =ᵐ[mu] second) :
    phaseFiberSumReal flow first =ᵐ[nu] phaseFiberSumReal flow second := by
  have badNull : mu {initial | first initial ≠ second initial} = 0 := ae_iff.mp same
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nullImage _ badNull)] with output outside
  apply tsum_congr
  intro initial
  by_contra different
  exact outside ⟨initial.1, different, initial.2⟩

/-- The original full actual T term respects original-input AE equality. -/
theorem ae_actualTruncatedTerm_congr {d N : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (query : ℝ≥0)
    (first second : Definition51FullConfiguration d N → ℝ) (same : first =ᵐ[volume] second) :
    actualTruncatedTerm hd positive Lambda Gamma query first =ᵐ[volume]
      actualTruncatedTerm hd positive Lambda Gamma query second := by
  let chart := definition51FullConfigurationMeasurableEquiv d N
  have inverse (initial : Configuration d N) :
      chart.symm initial = (definition51FullConfigurationEquiv d N).symm initial := by
    apply (definition51FullConfigurationEquiv d N).injective
    exact chart.apply_symm_apply initial
  have input := ((measurePreserving_definition51FullConfigurationEquiv d N).symm chart).quasiMeasurePreserving.ae same
  have inputRead :
      (fun initial : Configuration d N => first ((definition51FullConfigurationEquiv d N).symm initial)) =ᵐ[volume]
      (fun initial : Configuration d N => second ((definition51FullConfigurationEquiv d N).symm initial)) := by
    filter_upwards [input] with initial equal
    simpa only [inverse] using equal
  have output := alexanderModifiedFlowOperatorReal_ae_congr hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) query inputRead
  exact (measurePreserving_definition51FullConfigurationEquiv d N).quasiMeasurePreserving.ae output

private theorem subset_density_congr {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) (query : ℝ≥0)
    (first second : Definition51FullConfiguration d N → ℝ) (same : first =ᵐ[volume] second) :
    phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query) first =ᵐ[volume]
      phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query) second :=
  raw_density_congr volume volume _
    (actualSubsetExtendedFlow_null_image_of_subset lambda hd positive Lambda Gamma query) first second same

/-- The complete regular retained term, including its complementary actual
T operator and full Penrose multiplier, respects AE input density equality. -/
theorem ae_fullRegularRetainedComplementTerm_congr
    {d N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (first second : Definition51FullConfiguration d N → ℝ) (same : first =ᵐ[volume] second) :
    fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau retained first =ᵐ[volume]
      fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau retained second := by
  let image := fullRegularRetainedToActualImage (s_le_N := fits) two retained
  let pair := actualRetainedImageRepresentative two image
  let split := actualRealizedPairSplit two pair
  by_cases active : actualRealizedPairIsRegular two pair
  · have complement := subset_density_congr (discardedCanonicalCMolecule split).particleSet
      hd positive parameters.Lambda parameters.Gamma tau.1 first second same
    have weightedSame :
        (fun initial => retainedActualPenroseWeight hd positive tau split active initial *
          phaseFiberSumReal (actualSubsetExtendedFlow (discardedCanonicalCMolecule split).particleSet hd positive parameters.Lambda parameters.Gamma tau.1) first initial) =ᵐ[volume]
        (fun initial => retainedActualPenroseWeight hd positive tau split active initial *
          phaseFiberSumReal (actualSubsetExtendedFlow (discardedCanonicalCMolecule split).particleSet hd positive parameters.Lambda parameters.Gamma tau.1) second initial) := by
      filter_upwards [complement] with initial equal
      rw [equal]
    have compared := raw_density_congr volume volume _
      (canonicalGeometricUpdate_null_image (retainedCanonicalOneLayer split) (retainedCanonicalDeletion split)
        (retainedCanonical_labelBounds split) hd positive tau tau.1) _ _ weightedSame
    filter_upwards [compared] with output equal
    change (if regular : actualRealizedPairIsRegular two pair then _ else 0) =
      (if regular : actualRealizedPairIsRegular two pair then _ else 0)
    simpa only [dite_eq_left active, retainedActualPenroseOperator] using equal
  · filter_upwards [] with output
    change (if regular : actualRealizedPairIsRegular two pair then _ else 0) =
      (if regular : actualRealizedPairIsRegular two pair then _ else 0)
    simp only [dite_eq_right active]

/-- The full error majorant respects AE input equality, retaining both
its absolute input and its own unsigned chronological operator. -/
theorem ae_fullErrorRetainedComplementMajorant_congr
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (first second : Definition51FullConfiguration d N → ℝ) (same : first =ᵐ[volume] second) :
    fullErrorRetainedComplementMajorant retained hd positive tau first =ᵐ[volume]
      fullErrorRetainedComplementMajorant retained hd positive tau second := by
  have absolute : (fun initial => |first initial|) =ᵐ[volume] (fun initial => |second initial|) :=
    same.fun_comp abs
  have complement := subset_density_congr (fullErrorComplementParticles retained)
    hd positive parameters.Lambda parameters.Gamma tau.1 _ _ absolute
  unfold fullErrorRetainedComplementMajorant fullErrorRetainedUnsignedOperator
  apply raw_density_congr volume volume _
    (canonicalGeometricUpdate_null_image (fullErrorRetainedOneLayer retained) (fullErrorRetainedDeletion retained)
      (fullErrorRetained_labelBounds retained) hd positive tau tau.1)
  filter_upwards [complement] with initial equal
  exact congrArg (fun value => paperWeight (fullErrorRetainedOneLayer retained) (fullErrorRetainedBoundary retained)
    hd positive parameters.Lambda parameters.Gamma tau.1 initial (fullErrorRetainedIndex retained) * value) equal

/-- The SAME original actual error sum respects AE density equality,
by its proved full expansion and the unchanged complete regular terms. -/
theorem ae_actualFullErrorSum_congr
    {d N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (ellPositive : 1 ≤ ell)
    (first second : Definition51FullConfiguration d N → ℝ) (same : first =ᵐ[volume] second) :
    actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau first =ᵐ[volume]
      actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau second := by
  letI := fullRegularRetainedClass_finite (N := N) (ell := ell) (s_le_N := fits) two
  have regular := ae_all_iff.mpr (fun retained : FullRegularRetainedClass
      (N := N) (ell := ell) (s := s) (parameters := parameters) =>
    ae_fullRegularRetainedComplementTerm_congr (fits := fits) two hd positive tau retained first second same)
  filter_upwards [ae_actualTruncatedOperator_full_retained_expansion
    (ell := ell) (s_le_N := fits) hd positive two tau ellPositive,
    ae_actualTruncatedTerm_congr hd positive parameters.Lambda parameters.Gamma tau.1 first second same,
    regular] with output expansion truncated retained
  have sumEqual :
      (∑' item, fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau item first output) =
      ∑' item, fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau item second output :=
    tsum_congr retained
  have firstEquation := (expansion first).1
  have secondEquation := (expansion second).1
  change actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma tau.1 first output =
    (∑' item, fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau item first output) +
      actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau first output at firstEquation
  change actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma tau.1 second output =
    (∑' item, fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau item second output) +
      actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau second output at secondEquation
  rw [truncated, sumEqual, secondEquation] at firstEquation
  exact (add_left_cancel firstEquation).symm

/-- AE equality on original full volume descends to equality of the
original tail marginals on original root volume. -/
theorem ae_actualTailIntegral_congr {d s n : ℕ}
    (first second : Definition51FullConfiguration d (s + n) → ℝ) (same : first =ᵐ[volume] second) :
    (fun head : Configuration d s => ∫ tail : Configuration d n, first (actualTailAppend head tail)) =ᵐ[volume]
      (fun head : Configuration d s => ∫ tail : Configuration d n, second (actualTailAppend head tail)) := by
  haveI : SigmaFinite (volume : Measure (Configuration d n)) := Measure.pi.sigmaFinite _
  have joint := actualTailCoordinates_measurePreserving.quasiMeasurePreserving.ae same
  have sections := Measure.ae_ae_of_ae_prod joint
  filter_upwards [sections] with head equal
  apply integral_congr_ae
  filter_upwards [equal] with tail equal
  simpa only [actualTailCoordinates_apply] using equal

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
