module

public import Boltzmann.HardSphere.Section5ActualTruncatedMarginal
public import Boltzmann.HardSphere.Section5FullRetainedExpansion
public import Boltzmann.HardSphere.Section5FullRetainedTailReindexing

/-!
# Legitimate integration of the actual complete retained expansion

For a fixed original L1 density and integrable complete regular terms,
the unchanged total actual error is L1 by the proved expansion and the
actual truncated L1 theorem. It is not assumed measurable separately.
On the explicit domain where the full error majorants are L1, AE slicing
and finite sums give the original marginal equality and absolute error
bound, then the exact Definition-5.11 subset sums. The remaining producer
of retained-term L1 and the infinite particle-number interchange are not
asserted by this finite-sector consumer.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

private theorem finite_tsum_integrable {Index X : Type*} [Finite Index]
    [MeasurableSpace X] {measure : Measure X} (term : Index → X → ℝ)
    (integrable : ∀ index, Integrable (term index) measure) :
    Integrable (fun point => ∑' index, term index point) measure := by
  letI := Fintype.ofFinite Index
  simp only [tsum_fintype]
  exact integrable_finsetSum Finset.univ (fun index _ => integrable index)

private theorem integral_finite_tsum {Index X : Type*} [Finite Index]
    [MeasurableSpace X] {measure : Measure X} (term : Index → X → ℝ)
    (integrable : ∀ index, Integrable (term index) measure) :
    (∫ point, ∑' index, term index point ∂measure) =
      ∑' index, ∫ point, term index point ∂measure := by
  letI := Fintype.ofFinite Index
  simp only [tsum_fintype]
  exact integral_finsetSum Finset.univ (fun index _ => integrable index)

variable {d N ell s n : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth)

/-- Keep the original error sum over the actual full realized pairs. -/
def actualFullErrorSum (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  ∑' pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two,
    actualErrorPairTerm hd positive two tau pair density output

/-- The unchanged actual error is L1 from the actual truncated L1 law and
the complete regular terms. No error measurability premise is added. -/
theorem integrable_actualFullErrorSum (ellPositive : 1 ≤ ell)
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume)
    (regularL1 : ∀ retained : FullRegularRetainedClass
      (N := N) (ell := ell) (s := s) (parameters := parameters),
      Integrable (fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau
        retained density) volume) :
    Integrable (actualFullErrorSum (ell := ell) (s_le_N := s_le_N) two hd positive tau density) volume := by
  letI := fullRegularRetainedClass_finite (N := N) (ell := ell) (s_le_N := s_le_N) two
  have truncated := integrable_actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma
    (by omega) tau.1 density inputL1
  have difference := truncated.sub (finite_tsum_integrable _ regularL1)
  apply difference.congr
  filter_upwards [ae_actualTruncatedOperator_full_retained_expansion
    (ell := ell) (s_le_N := s_le_N) hd positive two tau ellPositive] with output expansion
  change actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma tau.1 density output -
    (∑' retained, fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density output) = _
  have equal := (expansion density).1
  change actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma tau.1 density output =
    (∑' retained, fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density output) +
      actualFullErrorSum (ell := ell) (s_le_N := s_le_N) two hd positive tau density output at equal
  exact sub_eq_iff_eq_add.mpr (equal.trans (add_comm _ _))

/-- At almost every original root, integrate the true full expansion and
bound its unchanged error by the complete full error marginals. All finite
sum/integral exchanges use their actual L1 sections. The density is fixed
before choosing this root conull set. -/
theorem ae_actualRetained_marginal_expansion {fits : s ≤ s + n} (ellPositive : 1 ≤ ell)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume)
    (regularL1 : ∀ retained : FullRegularRetainedClass
      (N := s + n) (ell := ell) (s := s) (parameters := parameters),
      Integrable (fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau
        retained density) volume)
    (errorL1 : ∀ retained : FullErrorRetainedClass
      (N := s + n) (ell := ell) (s := s) (parameters := parameters),
      Integrable (fullErrorRetainedComplementMajorant retained hd positive tau density) volume) :
    ∀ᵐ head : Configuration d s ∂volume,
      (∫ tail : Configuration d n, actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma
        tau.1 density (actualTailAppend head tail)) =
        (∑' cls : Definition511F parameters ell s,
          ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
            fullRegularSubsetTailIntegral (s_le_N := fits) two hd positive tau subset density head) +
        (∫ tail : Configuration d n,
          actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density
            (actualTailAppend head tail)) ∧
      |∫ tail : Configuration d n,
        actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density
          (actualTailAppend head tail)| ≤
        ∑' cls : Definition511FError parameters ell s,
          ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset n cls,
            fullErrorSubsetTailIntegral hd positive tau subset density head := by
  haveI : SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d n)) := Measure.pi.sigmaFinite _
  letI := fullRegularRetainedClass_finite (N := s + n) (ell := ell) (s_le_N := fits) two
  letI := fullErrorRetainedClass_finite (ell := ell) (parameters := parameters) fits
  have original := ae_actualTruncatedOperator_full_retained_expansion
    (ell := ell) (s_le_N := fits) hd positive two tau ellPositive
  have sections := Measure.ae_ae_of_ae_prod (actualTailCoordinates_measurePreserving.quasiMeasurePreserving.ae original)
  have errorIntegrable := integrable_actualFullErrorSum (s_le_N := fits) two hd positive tau
    ellPositive density inputL1 regularL1
  filter_upwards [sections,
    ae_all_iff.mpr (fun retained => (integrable_actualTailAppend _ (regularL1 retained)).1),
    ae_all_iff.mpr (fun retained => (integrable_actualTailAppend _ (errorL1 retained)).1),
    (integrable_actualTailAppend _ errorIntegrable).1] with head slice regularSlices errorSlices actualErrorSlice
  have sliced : ∀ᵐ tail : Configuration d n ∂volume,
      actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma tau.1 density
        (actualTailAppend head tail) =
        (∑' retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters), fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau
          retained density (actualTailAppend head tail)) +
        actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density
          (actualTailAppend head tail) ∧
      |actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density
        (actualTailAppend head tail)| ≤
        ∑' retained : FullErrorRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters), fullErrorRetainedComplementMajorant retained hd positive tau density
          (actualTailAppend head tail) := by
    filter_upwards [slice] with tail read
    simpa only [actualTailCoordinates_apply, actualTruncatedTerm, actualFullErrorSum] using read density
  constructor
  · calc
      _ = ∫ tail : Configuration d n,
          (∑' retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters), fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau
            retained density (actualTailAppend head tail)) +
          actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density
            (actualTailAppend head tail) := integral_congr_ae (sliced.mono fun _ read => read.1)
      _ = (∑' retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters), ∫ tail : Configuration d n,
          fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau
            retained density (actualTailAppend head tail)) +
          (∫ tail : Configuration d n,
            actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density
              (actualTailAppend head tail)) := by
        rw [integral_add (finite_tsum_integrable _ regularSlices) actualErrorSlice,
          integral_finite_tsum _ regularSlices]
      _ = _ := congrArg (fun value => value + _)
        (fullRegular_marginalSum_eq_subsetSum two hd positive tau density head)
  · have normBound := norm_integral_le_integral_norm (μ := volume) (fun tail : Configuration d n =>
      actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density (actualTailAppend head tail))
    rw [Real.norm_eq_abs] at normBound
    have majorized := integral_mono_ae actualErrorSlice.norm
      (finite_tsum_integrable _ errorSlices) (sliced.mono fun _ read => by
        simpa only [Real.norm_eq_abs] using read.2)
    apply (normBound.trans majorized).trans_eq
    rw [integral_finite_tsum _ errorSlices]
    exact fullError_marginalSum_eq_subsetSum hd positive tau density head

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
