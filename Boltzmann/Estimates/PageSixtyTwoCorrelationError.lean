module

public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Statistical.CorrelationError

/-!
# Connecting the page-62 estimate to equation (1.18)

The estimates assembled on page 62 first compare the real-valued correlation
with the unrestricted tensor product of the Boltzmann solution.  Equation
(1.18), however, is the extended-nonnegative `L1` distance from that tensor
product after multiplication by the indicator of `D_s^epsilon`.

This module proves the exact missing inequality.  Under the already explicit
finite realization of the correlation and almost-everywhere finiteness of the
product density, the equation-(1.18) error is at most

* the paper-label real `L1` gap from the unrestricted tensor, plus
* the product density's mass outside `D_s^epsilon`.

The second term is precisely the excluded-overlap quantity bounded elsewhere.
No estimate is imposed here, and no pointwise finiteness of the solution is
required.  The theorem preserves `CorrelationError.absoluteDifference`'s
convention at infinity by using finiteness only on the almost-everywhere set
where the comparison with a real absolute value is made.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal NNReal BigOperators

noncomputable section

variable {d : ℕ}

private theorem correlationErrorBridge_absoluteDifference_indicator_le
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (indicator : ℝ≥0∞)
    (hindicator : indicator = 0 ∨ indicator = 1) :
    Boltzmann.Statistical.absoluteDifference a (b * indicator) ≤
      ENNReal.ofReal |a.toReal - b.toReal| + b * (1 - indicator) := by
  rcases hindicator with rfl | rfl
  · simp only [mul_zero, tsub_zero, mul_one]
    rw [show Boltzmann.Statistical.absoluteDifference a 0 = a by
      simp [Boltzmann.Statistical.absoluteDifference]]
    calc
      a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
      _ ≤ ENNReal.ofReal (|a.toReal - b.toReal| + b.toReal) := by
        apply ENNReal.ofReal_le_ofReal
        have habs := le_abs_self (a.toReal - b.toReal)
        linarith
      _ = ENNReal.ofReal |a.toReal - b.toReal| + b := by
        rw [ENNReal.ofReal_add (abs_nonneg _) ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hb]
  · simp only [mul_one, tsub_self, mul_zero, add_zero]
    exact (Boltzmann.Statistical.absoluteDifference_eq_ofReal_abs ha hb).le

private theorem correlationErrorBridge_indicator_zero_or_one
    (d s : ℕ) (ε : ℝ) (z : Boltzmann.Configuration d s) :
    Boltzmann.Statistical.nonoverlapIndicator d s ε z = 0 ∨
      Boltzmann.Statistical.nonoverlapIndicator d s ε z = 1 := by
  by_cases hz : Boltzmann.Nonoverlap ε z
  · exact Or.inr (Boltzmann.Statistical.nonoverlapIndicator_of_nonoverlap hz)
  · exact Or.inl
      (Boltzmann.Statistical.nonoverlapIndicator_of_not_nonoverlap hz)

private theorem correlationErrorBridge_excludedFactor_eq_indicator_compl
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (s : ℕ) (ε : ℝ) :
    (fun z : Boltzmann.Configuration d s ↦
        Boltzmann.Statistical.productDensity f z *
          (1 - Boltzmann.Statistical.nonoverlapIndicator d s ε z)) =
      (Boltzmann.nonoverlapSet d s ε)ᶜ.indicator
        (Boltzmann.Statistical.productDensity f) := by
  funext z
  by_cases hz : Boltzmann.Nonoverlap ε z
  · have hzmem : z ∉ (Boltzmann.nonoverlapSet d s ε)ᶜ := by
      simpa [Boltzmann.nonoverlapSet] using hz
    simp [hzmem,
      Boltzmann.Statistical.nonoverlapIndicator_of_nonoverlap hz]
  · have hzmem : z ∈ (Boltzmann.nonoverlapSet d s ε)ᶜ := by
      simpa [Boltzmann.nonoverlapSet] using hz
    simp [hzmem,
      Boltzmann.Statistical.nonoverlapIndicator_of_not_nonoverlap hz]

/-- The equation-(1.18) error is bounded by the unrestricted paper-label
correlation-to-tensor gap plus the product mass excluded by
`D_s^epsilon`.

The correlation finiteness is supplied by the exact original-flow bridge.
Only almost-everywhere finiteness of the product is needed; this is the natural
consequence of a finite product-density integral and avoids a stronger
pointwise hypothesis. -/
theorem correlationErrorL1_le_paperCorrelationTensorGap_add_excludedOverlap
    {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (hmatch : data.MatchesOriginalFlow initial originalFlow)
    (s : ℕ) (t : ℝ≥0) (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (hf : Measurable f)
    (hproductFinite : ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
      Boltzmann.Statistical.productDensity f z ≠ ⊤) :
    Boltzmann.Statistical.correlationErrorL1 parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          parameters.epsilon_positive initial.oneParticleDensity)
        s t f ≤
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        data.correlation s t z -
          oneParticleTensorComplement (fun w ↦ (f w).toReal) ∅ z) +
        ∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
          Boltzmann.Statistical.productDensity f z ∂volume := by
  let W := Boltzmann.Statistical.originalGrandCanonicalEvolution
    originalFlow.regularity originalFlow.dimension_at_least_two
    parameters.epsilon_positive initial.oneParticleDensity
  let gap : Boltzmann.Configuration d s → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal
      |(Boltzmann.Statistical.rescaledCorrelation parameters.epsilon W s t z).toReal -
        (Boltzmann.Statistical.productDensity f z).toReal|
  let excluded : Boltzmann.Configuration d s → ℝ≥0∞ := fun z ↦
    Boltzmann.Statistical.productDensity f z *
      (1 - Boltzmann.Statistical.nonoverlapIndicator d s parameters.epsilon z)
  have hexcluded : Measurable excluded := by
    exact (Boltzmann.Statistical.measurable_productDensity hf).mul
      (measurable_const.sub
        (Boltzmann.Statistical.measurable_nonoverlapIndicator
          d s parameters.epsilon))
  have hpoint : ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
      Boltzmann.Statistical.absoluteDifference
          (Boltzmann.Statistical.rescaledCorrelation parameters.epsilon W s t z)
          (Boltzmann.Statistical.boltzmannProductComparison
            parameters.epsilon s f z) ≤
        gap z + excluded z := by
    filter_upwards [hproductFinite] with z hzfinite
    apply correlationErrorBridge_absoluteDifference_indicator_le
    · exact hmatch.rescaledCorrelation_ne_top s t z
    · exact hzfinite
    · exact correlationErrorBridge_indicator_zero_or_one
        d s parameters.epsilon z
  have hgap : (∫⁻ z : Boltzmann.Configuration d s, gap z ∂volume) =
      paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        data.correlation s t z -
          oneParticleTensorComplement (fun w ↦ (f w).toReal) ∅ z) := by
    rw [paperConfigurationL1Norm_sub_emptyTensor_eq_configuration]
    apply lintegral_congr
    intro z
    rw [hmatch.correlation_symm_apply]
    simp only [gap, W, Boltzmann.Statistical.productDensity,
      ENNReal.toReal_prod]
  have hexcludedIntegral :
      (∫⁻ z : Boltzmann.Configuration d s, excluded z ∂volume) =
        ∫⁻ z in (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ,
          Boltzmann.Statistical.productDensity f z ∂volume := by
    rw [show excluded =
        (Boltzmann.nonoverlapSet d s parameters.epsilon)ᶜ.indicator
          (Boltzmann.Statistical.productDensity f) by
      exact correlationErrorBridge_excludedFactor_eq_indicator_compl
        f s parameters.epsilon]
    exact lintegral_indicator
      (Boltzmann.measurableSet_nonoverlapSet d s parameters.epsilon).compl _
  unfold Boltzmann.Statistical.correlationErrorL1
  change (∫⁻ z : Boltzmann.Configuration d s,
      Boltzmann.Statistical.absoluteDifference
        (Boltzmann.Statistical.rescaledCorrelation parameters.epsilon W s t z)
        (Boltzmann.Statistical.boltzmannProductComparison
          parameters.epsilon s f z) ∂volume) ≤ _
  calc
    (∫⁻ z : Boltzmann.Configuration d s,
        Boltzmann.Statistical.absoluteDifference
          (Boltzmann.Statistical.rescaledCorrelation parameters.epsilon W s t z)
          (Boltzmann.Statistical.boltzmannProductComparison
            parameters.epsilon s f z) ∂volume)
        ≤ ∫⁻ z : Boltzmann.Configuration d s, gap z + excluded z ∂volume :=
      lintegral_mono_ae hpoint
    _ = (∫⁻ z : Boltzmann.Configuration d s, gap z ∂volume) +
        ∫⁻ z : Boltzmann.Configuration d s, excluded z ∂volume :=
      lintegral_add_right' _ hexcluded.aemeasurable
    _ = _ := by rw [hgap, hexcludedIntegral]

end

end Boltzmann.Estimates
