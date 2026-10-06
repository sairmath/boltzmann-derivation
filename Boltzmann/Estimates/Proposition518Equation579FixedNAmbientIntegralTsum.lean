module

public import Boltzmann.Estimates.Proposition518Equation579FixedNAmbientMeasurability
public import Boltzmann.Estimates.Proposition518Equation579FixedNRealCoefficientSummability

/-!
# Ambient integration of the fixed-`n` equation-(5.79) coefficient series

On page 55, equations (5.74)--(5.79) regard the initial configuration
`z_s` as fixed while integrating only the tail variables.  The existing fixed-`n`
coefficient modules prove pointwise particle-number summability and ambient
measurability.  This module records the separate analytic boundary for a
subsequent integral over the full paper-configuration space and proves the
corresponding sum--integral interchange.

The generic pair of theorems assumes exactly that the finite initial-density
tensor on the independent literal carrier `H` is integrable.  The full-carrier
pair discharges this premise when `H.1 = paperParticleLabelSet s`, using the
measure-preserving one-based-label reindexing and probability normalization.

The tensor carrier `H` and retained carrier `H1` remain independent.  In
particular, the full-carrier hypothesis is explicit: it does not identify the
unsubscripted `H` printed in (5.79) with `H0`, `H1`, or `[s]`.  For a proper
`H`, the available majorant has no density decay in the complementary velocity
coordinates, so this module makes no unconditional full-volume integrability
claim.

This checkpoint does not resolve the printed `H` carrier, construct `H0` or a
forest, restore the signed Penrose/cumulant sum or all of (5.79), prove (5.81)
or (5.82), or close Proposition 5.18.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem equation579PaperExternalIndicator_toReal_le_one
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) :
    (equation579PaperExternalIndicator H1 z epsilon).toReal ≤ 1 := by
  have hle : equation579PaperExternalIndicator H1 z epsilon ≤ 1 := by
    classical
    unfold equation579PaperExternalIndicator
    unfold retainedPairwiseNonoverlapIndicator
    unfold equation579PaperRetainedComplementNonoverlapIndicator
    split_ifs <;> simp
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

private noncomputable def equation579FixedNAmbientMajorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H : PaperLabelSubset s) (n : ℕ)
    (z : PaperConfiguration d s) : ℝ :=
  ((∏ label : {label : ℕ // label ∈ H.1},
      (data.initialOneParticleDensity
        (restrictPaperConfiguration H z label)).toReal) *
    (grandCanonicalPartitionFunction d parameters.epsilon
      data.initialOneParticleDensity).toReal⁻¹) *
    ((boltzmannGradActivity d parameters.epsilon).toReal ^ n /
      (n.factorial : ℝ))

private theorem norm_equation579FixedNRealCoefficient_le_majorant
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s) (n : ℕ) (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    ‖equation579FixedNRealCoefficient data H n H1 z‖ ≤
      equation579FixedNAmbientMajorant data H n z := by
  rw [Real.norm_eq_abs, abs_of_nonneg
    (equation579FixedNRealCoefficient_nonnegative h316 H n H1 z)]
  calc
    equation579FixedNRealCoefficient data H n H1 z ≤
        (((∏ label : {label : ℕ // label ∈ H.1},
            (data.initialOneParticleDensity
              (restrictPaperConfiguration H z label)).toReal) *
          (grandCanonicalPartitionFunction d parameters.epsilon
            data.initialOneParticleDensity).toReal⁻¹ *
          (equation579PaperExternalIndicator
            H1 z parameters.epsilon).toReal) *
        ((boltzmannGradActivity d parameters.epsilon).toReal ^ n /
          (n.factorial : ℝ))) :=
      equation579FixedNRealCoefficient_le_factorialMajorant
        h316 H H1 z n
    _ ≤ (((∏ label : {label : ℕ // label ∈ H.1},
            (data.initialOneParticleDensity
              (restrictPaperConfiguration H z label)).toReal) *
          (grandCanonicalPartitionFunction d parameters.epsilon
            data.initialOneParticleDensity).toReal⁻¹ * 1) *
        ((boltzmannGradActivity d parameters.epsilon).toReal ^ n /
          (n.factorial : ℝ))) := by
      gcongr
      exact equation579PaperExternalIndicator_toReal_le_one
        H1 z parameters.epsilon
    _ = equation579FixedNAmbientMajorant data H n z := by
      unfold equation579FixedNAmbientMajorant
      ring

private theorem integrable_equation579FixedNRealCoefficient
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H : PaperLabelSubset s) (H1 : PaperLabelSubset s)
    (htensor : Integrable (fun z : PaperConfiguration d s ↦
      ∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal))
    (n : ℕ) :
    Integrable (fun z : PaperConfiguration d s ↦
      equation579FixedNRealCoefficient data H n H1 z) := by
  let constant : ℝ :=
    (grandCanonicalPartitionFunction d parameters.epsilon
      data.initialOneParticleDensity).toReal⁻¹ *
      ((boltzmannGradActivity d parameters.epsilon).toReal ^ n /
        (n.factorial : ℝ))
  have hmajorant : Integrable (fun z : PaperConfiguration d s ↦
      (∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal) * constant) :=
    htensor.mul_const constant
  apply hmajorant.mono_nonneg
    (measurable_equation579FixedNRealCoefficient
      h316 H n H1).aestronglyMeasurable
  · filter_upwards with z
    exact equation579FixedNRealCoefficient_nonnegative h316 H n H1 z
  · filter_upwards with z
    have hnonnegative :=
      equation579FixedNRealCoefficient_nonnegative h316 H n H1 z
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonnegative, constant,
      equation579FixedNAmbientMajorant, mul_assoc] using
      norm_equation579FixedNRealCoefficient_le_majorant
        h316 H n H1 z

private def fullPaperLabelSubset (s : ℕ) : PaperLabelSubset s :=
  ⟨paperParticleLabelSet s, Finset.mem_powerset.mpr (by simp)⟩

private theorem integrable_full_initialDensityTensor
    {d s : ℕ} (f0 : OneParticleProbabilityDensity d) :
    Integrable (fun z : PaperConfiguration d s ↦
      ∏ label : {label : ℕ //
          label ∈ (fullPaperLabelSubset s).1},
        (f0 (restrictPaperConfiguration
          (fullPaperLabelSubset s) z label)).toReal) := by
  have hconfiguration : Integrable
      (fun z : Boltzmann.Configuration d s ↦
        (productDensity (fun w ↦ f0 w) z).toReal) := by
    apply integrable_toReal_of_lintegral_ne_top
    · exact (measurable_productDensity f0.measurable_toFun).aemeasurable
    · rw [lintegral_productDensity_eq_one f0]
      exact ENNReal.one_ne_top
  have hpulled :=
    (measurePreserving_paperConfigurationToConfiguration d s)
      |>.integrable_comp_of_integrable hconfiguration
  apply hpulled.congr
  filter_upwards with z
  unfold Function.comp productDensity fullPaperLabelSubset
  simp only [ENNReal.toReal_prod, paperConfigurationToConfiguration_apply]
  simpa [restrictPaperConfiguration, paperParticleLabelEquivFin] using
    (Equiv.prod_comp (paperParticleLabelEquivFin s).symm
      (fun label : PaperParticleLabel s ↦ (f0 (z label)).toReal))

/-- An integrable full-ambient initial-density tensor is enough to make the
pointwise particle-number coefficient sum integrable. -/
theorem integrable_tsum_equation579FixedNRealCoefficient_of_tensor
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H1 : PaperLabelSubset s)
    (htensor : Integrable (fun z : PaperConfiguration d s ↦
      ∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal)) :
    Integrable (fun z : PaperConfiguration d s ↦
      ∑' n : ℕ, equation579FixedNRealCoefficient data H n H1 z) := by
  let constant : ℝ :=
    (grandCanonicalPartitionFunction d parameters.epsilon
      data.initialOneParticleDensity).toReal⁻¹ *
      Real.exp (boltzmannGradActivity d parameters.epsilon).toReal
  have hmajorant : Integrable (fun z : PaperConfiguration d s ↦
      (∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal) * constant) :=
    htensor.mul_const constant
  apply hmajorant.mono_nonneg
    (measurable_tsum_equation579FixedNRealCoefficient
      h316 H H1).aestronglyMeasurable
  · filter_upwards with z
    exact tsum_nonneg fun n ↦
      equation579FixedNRealCoefficient_nonnegative h316 H n H1 z
  · filter_upwards with z
    calc
      (∑' n : ℕ,
          equation579FixedNRealCoefficient data H n H1 z) ≤
          (((∏ label : {label : ℕ // label ∈ H.1},
              (data.initialOneParticleDensity
                (restrictPaperConfiguration H z label)).toReal) *
            (grandCanonicalPartitionFunction d parameters.epsilon
              data.initialOneParticleDensity).toReal⁻¹ *
            (equation579PaperExternalIndicator
              H1 z parameters.epsilon).toReal) *
          Real.exp
            (boltzmannGradActivity d parameters.epsilon).toReal) :=
        tsum_equation579FixedNRealCoefficient_le_expMajorant
          h316 H H1 z
      _ ≤ (((∏ label : {label : ℕ // label ∈ H.1},
              (data.initialOneParticleDensity
                (restrictPaperConfiguration H z label)).toReal) *
            (grandCanonicalPartitionFunction d parameters.epsilon
              data.initialOneParticleDensity).toReal⁻¹ * 1) *
          Real.exp
            (boltzmannGradActivity d parameters.epsilon).toReal) := by
        gcongr
        exact equation579PaperExternalIndicator_toReal_le_one
          H1 z parameters.epsilon
      _ = (∏ label : {label : ℕ // label ∈ H.1},
              (data.initialOneParticleDensity
                (restrictPaperConfiguration H z label)).toReal) *
            constant := by
        unfold constant
        ring

/-- Under the same exact tensor-integrability premise, the ambient integral
commutes with the particle-number series. -/
theorem hasSum_integral_equation579FixedNRealCoefficient_of_tensor
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H1 : PaperLabelSubset s)
    (htensor : Integrable (fun z : PaperConfiguration d s ↦
      ∏ label : {label : ℕ // label ∈ H.1},
        (data.initialOneParticleDensity
          (restrictPaperConfiguration H z label)).toReal)) :
    HasSum (fun n : ℕ ↦
      ∫ z : PaperConfiguration d s,
        equation579FixedNRealCoefficient data H n H1 z ∂volume)
      (∫ z : PaperConfiguration d s,
        ∑' n : ℕ,
          equation579FixedNRealCoefficient data H n H1 z ∂volume) := by
  let bound : ℕ → PaperConfiguration d s → ℝ := fun n z ↦
    equation579FixedNAmbientMajorant data H n z
  have hbound : ∀ n, ∀ᵐ z : PaperConfiguration d s ∂volume,
      ‖equation579FixedNRealCoefficient data H n H1 z‖ ≤ bound n z := by
    intro n
    exact Filter.Eventually.of_forall fun z ↦
      norm_equation579FixedNRealCoefficient_le_majorant
        h316 H n H1 z
  have hboundSummable : ∀ᵐ z : PaperConfiguration d s ∂volume,
      Summable fun n ↦ bound n z := by
    exact Filter.Eventually.of_forall fun z ↦ by
      unfold bound equation579FixedNAmbientMajorant
      exact (Real.summable_pow_div_factorial
        (boltzmannGradActivity d parameters.epsilon).toReal).mul_left
          ((∏ label : {label : ℕ // label ∈ H.1},
              (data.initialOneParticleDensity
                (restrictPaperConfiguration H z label)).toReal) *
            (grandCanonicalPartitionFunction d parameters.epsilon
              data.initialOneParticleDensity).toReal⁻¹)
  have hboundTsum : (fun z : PaperConfiguration d s ↦
      ∑' n : ℕ, bound n z) =
      fun z ↦
        (∏ label : {label : ℕ // label ∈ H.1},
          (data.initialOneParticleDensity
            (restrictPaperConfiguration H z label)).toReal) *
        ((grandCanonicalPartitionFunction d parameters.epsilon
          data.initialOneParticleDensity).toReal⁻¹ *
          Real.exp
            (boltzmannGradActivity d parameters.epsilon).toReal) := by
    funext z
    unfold bound equation579FixedNAmbientMajorant
    calc
      (∑' n : ℕ,
          (((∏ label : {label : ℕ // label ∈ H.1},
              (data.initialOneParticleDensity
                (restrictPaperConfiguration H z label)).toReal) *
            (grandCanonicalPartitionFunction d parameters.epsilon
              data.initialOneParticleDensity).toReal⁻¹) *
            ((boltzmannGradActivity d parameters.epsilon).toReal ^ n /
              (n.factorial : ℝ)))) =
          ((∏ label : {label : ℕ // label ∈ H.1},
              (data.initialOneParticleDensity
                (restrictPaperConfiguration H z label)).toReal) *
            (grandCanonicalPartitionFunction d parameters.epsilon
              data.initialOneParticleDensity).toReal⁻¹) *
            (∑' n : ℕ,
              (boltzmannGradActivity d parameters.epsilon).toReal ^ n /
                (n.factorial : ℝ)) := tsum_mul_left
      _ = _ := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        ring
  have hboundIntegrable : Integrable (fun z : PaperConfiguration d s ↦
      ∑' n : ℕ, bound n z) := by
    rw [hboundTsum]
    exact htensor.mul_const
      ((grandCanonicalPartitionFunction d parameters.epsilon
        data.initialOneParticleDensity).toReal⁻¹ *
        Real.exp (boltzmannGradActivity d parameters.epsilon).toReal)
  apply hasSum_integral_of_dominated_convergence bound
  · intro n
    exact (measurable_equation579FixedNRealCoefficient
      h316 H n H1).aestronglyMeasurable
  · exact hbound
  · exact hboundSummable
  · exact hboundIntegrable
  · exact Filter.Eventually.of_forall fun z ↦
      (summable_equation579FixedNRealCoefficient h316 H H1 z).hasSum

/-- When the literal tensor carrier is all of `[s]`, probability normalization
supplies the ambient integrability premise automatically. -/
theorem integrable_tsum_equation579FixedNRealCoefficient_of_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H1 : PaperLabelSubset s)
    (hHfull : H.1 = paperParticleLabelSet s) :
    Integrable (fun z : PaperConfiguration d s ↦
      ∑' n : ℕ, equation579FixedNRealCoefficient data H n H1 z) := by
  have hH : H = fullPaperLabelSubset s := by
    apply Subtype.ext
    exact hHfull
  subst H
  exact integrable_tsum_equation579FixedNRealCoefficient_of_tensor
    h316 (fullPaperLabelSubset s) H1
      (integrable_full_initialDensityTensor
        data.initialOneParticleDensity)

/-- Full-carrier specialization of the ambient sum--integral interchange. -/
theorem hasSum_integral_equation579FixedNRealCoefficient_of_full
    {d s : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (h316 : Proposition325Equation316 data classes integrals)
    (H H1 : PaperLabelSubset s)
    (hHfull : H.1 = paperParticleLabelSet s) :
    HasSum (fun n : ℕ ↦
      ∫ z : PaperConfiguration d s,
        equation579FixedNRealCoefficient data H n H1 z ∂volume)
      (∫ z : PaperConfiguration d s,
        ∑' n : ℕ,
          equation579FixedNRealCoefficient data H n H1 z ∂volume) := by
  have hH : H = fullPaperLabelSubset s := by
    apply Subtype.ext
    exact hHfull
  subst H
  exact hasSum_integral_equation579FixedNRealCoefficient_of_tensor
    h316 (fullPaperLabelSubset s) H1
      (integrable_full_initialDensityTensor
        data.initialOneParticleDensity)

end

end Boltzmann.Estimates
