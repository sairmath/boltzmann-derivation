module

public import Boltzmann.Main.TheoremOneMassNormalization

/-!
# Actual Theorem-1 error integrability before a convergence estimate

Source: the literal product comparison and error (1.18), locked paper
pages 5--7, and the normalization used on page 62. The repaired classical
inputs now prove that the comparison has total integral at most one.
Together with the already proved finite integrated original-flow
correlation, this gives genuine real error integrability independently of
any desired small-error estimate.

The original hard-sphere ensemble, non-overlap indicator, time slice,
ambient configuration measure and exact source weight 2 * beta are retained.
The final equivalence discharges integrability from the earlier bridge; it
does not prove the remaining numerical inequality, choose a uniform
diameter threshold, construct the external flow input, or identify a more
general paper solution class.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Boltzmann.Kinetic Boltzmann.Statistical Boltzmann.HardSphere MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {T beta A : ℝ} {f : TimeDependentDensity d}

/-- The actual excluded-overlap comparison is a subprobability density,
with normalization derived from the repaired target's own hypotheses. -/
theorem theoremOneClassical_lintegral_comparison_le_one
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hbeta : 0 < beta) (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (ε : ℝ) (s : ℕ) :
    (∫⁻ z : Boltzmann.Configuration d s,
      boltzmannProductComparison ε s (f t) z ∂volume) ≤ 1 := by
  calc
    _ ≤ ∫⁻ z : Boltzmann.Configuration d s, productDensity (f t) z ∂volume := by
      apply lintegral_mono
      intro z
      classical
      by_cases hz : Boltzmann.Nonoverlap ε z <;>
        simp [boltzmannProductComparison, nonoverlapIndicator, hz]
    _ = 1 := theoremOneClassical_lintegral_productDensity_eq_one
      f₀ solution hbeta bound ht s

/-- The literal real product comparison is integrable before assuming any
correlation convergence bound. -/
theorem theoremOneClassical_integrable_toReal_comparison
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hbeta : 0 < beta) (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (ε : ℝ) (s : ℕ) :
    Integrable (fun z : Boltzmann.Configuration d s ↦
      (boltzmannProductComparison ε s (f t) z).toReal) volume :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_boltzmannProductComparison ε s (f t)
      (solution.measurable_on_interval t ht)).aemeasurable
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      (theoremOneClassical_lintegral_comparison_le_one
        f₀ solution hbeta bound ht ε s))

/-- For the actual original-flow ensemble the real density difference is
integrable from the repaired inputs alone, not from a desired error bound. -/
theorem theoremOneClassical_integrable_realCorrelationDifference
    (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (R : OriginalHardSphereRegularityInput)
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hbeta : 0 < beta) (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (s : ℕ) :
    Integrable (realCorrelationDifference ε
      (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal (f t)) volume :=
  (integrable_toReal_rescaledCorrelation_originalGrandCanonicalEvolution
    R hd hε f₀ s t.toNNReal).sub
    (theoremOneClassical_integrable_toReal_comparison f₀ solution hbeta bound ht ε s)

/-- The literal extended equation-(1.18) error is finite before a rate is
proved. The AE finite-density bridge is used before any real conversion. -/
theorem theoremOneClassical_correlationErrorL1_ne_top
    (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (R : OriginalHardSphereRegularityInput)
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hbeta : 0 < beta) (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (s : ℕ) :
    correlationErrorL1 ε
      (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal (f t) ≠ ⊤ := by
  rw [correlationErrorL1_eq_realCorrelationErrorL1 ε _ s t.toNNReal (f t)
    (ae_rescaledCorrelation_originalGrandCanonicalEvolution_ne_top
      R hd hε f₀ s t.toNNReal)
    (Filter.Eventually.of_forall
      (boltzmannProductComparison_ne_top_of_finite ε s (f t)
        (solution.finite_on_interval t ht)))]
  have hfinite := (theoremOneClassical_integrable_realCorrelationDifference
    hd hε R f₀ solution hbeta bound ht s).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hfinite
  exact (show realCorrelationErrorL1 ε
    (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal (f t) < ⊤ by
      simpa only [realCorrelationErrorL1, realCorrelationDifference,
        Real.norm_eq_abs] using hfinite).ne

/-- The repaired guarded target is exactly the ordinary absolute-integral
inequality; integrability is now a proved consequence, not an extra premise.
The nonnegative numerical bound remains wholly unproved here. -/
theorem finiteCorrelationErrorBound_original_iff_integral_abs_le_of_essSup
    (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (R : OriginalHardSphereRegularityInput)
    (f₀ : OneParticleProbabilityDensity d)
    (solution : FiniteIntervalClassicalBoltzmannSolution T f₀ f)
    (hbeta : 0 < beta) (bound : maxwellianEssSupBound beta A f T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (s : ℕ)
    (errorBound : ℝ) (herrorBound : 0 ≤ errorBound) :
    FiniteCorrelationErrorBound ε
        (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal (f t) errorBound ↔
      (∫ z : Boltzmann.Configuration d s,
        |realCorrelationDifference ε
          (originalGrandCanonicalEvolution R hd hε f₀) s t.toNNReal (f t) z|
            ∂volume) ≤ errorBound := by
  rw [finiteCorrelationErrorBound_original_iff_integrable_integral_abs_le
    hd hε R f₀ f solution s t ht errorBound herrorBound]
  exact and_iff_right
    (theoremOneClassical_integrable_realCorrelationDifference
      hd hε R f₀ solution hbeta bound ht s)

end

end Boltzmann.Main
