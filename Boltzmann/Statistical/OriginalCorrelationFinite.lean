module

public import Boltzmann.Statistical.HardSphereEvolution
public import Boltzmann.HardSphere.Proposition512Equation538ConfigurationHeadTailFubini

/-!
# Finite factorial moments of the original grand-canonical evolution

The exact definitions in paper equations (1.7)--(1.11), printed page 5,
give finite integrated correlations at every nonnegative time. The proof
uses sector mass conservation from Proposition 1.2, the normalized initial
product law, and the exponential activity series. Total ensemble mass one
alone would not suffice to control factorial moments.

All estimates retain the literal factorials and correlation rescaling. The
conclusion is almost-everywhere finiteness, not pointwise finiteness of the
chosen marginal representatives. No Theorem 1 rate estimate is asserted.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private instance configuration_sigmaFinite (d N : ℕ) :
    SigmaFinite (volume : Measure (Boltzmann.Configuration d N)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin N ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin N ↦ (volume : Measure (Boltzmann.PhasePoint d)))

/-- Every tail marginal of a measurable sector density is measurable. -/
theorem measurable_correlationTailIntegral {d s : ℕ}
    (W : SectorDensityEvolution d) (t : ℝ≥0) (n : ℕ)
    (hW : Measurable (W (s + n) t)) :
    Measurable (fun z : Boltzmann.Configuration d s ↦
      correlationTailIntegral W t z n) := by
  unfold correlationTailIntegral
  have happend : Measurable (fun parts : Boltzmann.Configuration d s ×
      Boltzmann.Configuration d n ↦ appendConfiguration parts.1 parts.2) := by
    have heq : ((HardSphere.definition538ConfigurationHeadTailMeasurableEquiv
        d s n).symm : Boltzmann.Configuration d s × Boltzmann.Configuration d n →
          Boltzmann.Configuration d (s + n)) =
        (fun parts ↦ appendConfiguration parts.1 parts.2) := by
      funext parts
      exact (HardSphere.definition538ConfigurationHeadTailMeasurableEquiv_symm_apply
        parts).trans rfl
    rw [← heq]
    exact (HardSphere.definition538ConfigurationHeadTailMeasurableEquiv d s n).symm.measurable
  have hmeas : Measurable (fun parts : Boltzmann.Configuration d s ×
      Boltzmann.Configuration d n ↦
      W (s + n) t (appendConfiguration parts.1 parts.2)) :=
    hW.comp happend
  exact hmeas.lintegral_prod_right'

/-- Equation (1.11) preserves measurability under its countable sum. -/
theorem measurable_rescaledCorrelation {d : ℕ}
    (ε : ℝ) (W : SectorDensityEvolution d) (s : ℕ) (t : ℝ≥0)
    (hW : ∀ N, Measurable (W N t)) :
    Measurable (rescaledCorrelation ε W s t) := by
  unfold rescaledCorrelation
  apply measurable_const.mul
  apply Measurable.tsum
  intro n
  exact measurable_const.mul
    (measurable_correlationTailIntegral W t n (hW (s + n)))

/-- Tonelli for the literal ordered head-tail split in equation (1.11). -/
theorem lintegral_correlationTailIntegral {d s : ℕ}
    (W : SectorDensityEvolution d) (t : ℝ≥0) (n : ℕ)
    (hW : Measurable (W (s + n) t)) :
    (∫⁻ z : Boltzmann.Configuration d s,
      correlationTailIntegral W t z n ∂volume) =
        ∫⁻ z : Boltzmann.Configuration d (s + n), W (s + n) t z ∂volume := by
  let split :=
    HardSphere.definition538ConfigurationHeadTailMeasurableEquiv d s n
  have hsplit :=
    (HardSphere.measurePreserving_definition538ConfigurationHeadTailMeasurableEquiv
      d s n).symm
  have hmeas : Measurable (fun parts : Boltzmann.Configuration d s ×
      Boltzmann.Configuration d n ↦ W (s + n) t (split.symm parts)) :=
    hW.comp split.symm.measurable
  calc
    (∫⁻ z : Boltzmann.Configuration d s,
        correlationTailIntegral W t z n ∂volume) =
        ∫⁻ head : Boltzmann.Configuration d s,
          ∫⁻ tail : Boltzmann.Configuration d n,
            W (s + n) t (split.symm (head, tail)) ∂volume ∂volume := by
      simp only [split,
        HardSphere.definition538ConfigurationHeadTailMeasurableEquiv_symm_apply,
        configurationAppendEquiv_apply, correlationTailIntegral]
    _ = ∫⁻ parts : Boltzmann.Configuration d s × Boltzmann.Configuration d n,
        W (s + n) t (split.symm parts)
          ∂((volume : Measure (Boltzmann.Configuration d s)).prod
            (volume : Measure (Boltzmann.Configuration d n))) :=
      (lintegral_prod _ hmeas.aemeasurable).symm
    _ = ∫⁻ z : Boltzmann.Configuration d (s + n),
        W (s + n) t z ∂volume := hsplit.lintegral_comp hW

/-- The unweighted sector density integral is bounded by the corresponding
activity power. The nonzero finite factorial coefficient is cancelled from
the proved sector mass conservation identity. -/
theorem lintegral_originalGrandCanonicalEvolution_le_activity_pow
    {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (N : ℕ) (t : ℝ≥0) :
    (∫⁻ z : Boltzmann.Configuration d N,
      originalGrandCanonicalEvolution R hd hε f₀ N t z ∂volume) ≤
        boltzmannGradActivity d ε ^ N := by
  have hfactor0 : inverseFactorial N ≠ 0 := by
    simp [inverseFactorial]
  have hfactorTop : inverseFactorial N ≠ ⊤ := by
    simp [inverseFactorial, Nat.factorial_ne_zero]
  apply (ENNReal.mul_le_mul_iff_right hfactor0 hfactorTop).mp
  have hmass := originalGrandCanonicalSectorMeasure_univ R hd hε f₀ N t
  rw [originalGrandCanonicalSectorMeasure,
    sectorMeasure_apply _ MeasurableSet.univ, setLIntegral_univ,
    initialSectorMeasure_univ] at hmass
  rw [hmass]
  calc
    (grandCanonicalPartitionFunction d ε f₀)⁻¹ *
        partitionSectorTerm d ε f₀ N ≤
        1 * (inverseFactorial N * boltzmannGradActivity d ε ^ N) :=
      mul_le_mul'
        (ENNReal.inv_le_one.mpr (one_le_grandCanonicalPartitionFunction d ε f₀))
        (partitionSectorTerm_le d ε f₀ N)
    _ = inverseFactorial N * boltzmannGradActivity d ε ^ N := one_mul _

/-- Integrated equation (1.11) is bounded by a finite exponential activity
series, with its exact rescaling retained. This holds for every particle
number and nonnegative time, without a Boltzmann-solution hypothesis. -/
theorem lintegral_rescaledCorrelation_originalGrandCanonicalEvolution_le_activitySeries
    {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (s : ℕ) (t : ℝ≥0) :
    (∫⁻ z : Boltzmann.Configuration d s,
      rescaledCorrelation ε (originalGrandCanonicalEvolution R hd hε f₀)
        s t z ∂volume) ≤
      correlationRescaling d ε s * boltzmannGradActivity d ε ^ s *
        ∑' n : ℕ, inverseFactorial n * boltzmannGradActivity d ε ^ n := by
  let W := originalGrandCanonicalEvolution R hd hε f₀
  have hW : ∀ N, Measurable (W N t) :=
    fun N ↦ measurable_originalGrandCanonicalEvolution R hd hε f₀ N t
  have hterm : ∀ n, Measurable (fun z : Boltzmann.Configuration d s ↦
      correlationSummand W t z n) := fun n ↦
    measurable_const.mul (measurable_correlationTailIntegral W t n (hW (s + n)))
  change (∫⁻ z : Boltzmann.Configuration d s,
    correlationRescaling d ε s * ∑' n, correlationSummand W t z n ∂volume) ≤ _
  rw [lintegral_const_mul'' _ (Measurable.tsum hterm).aemeasurable,
    lintegral_tsum (fun n ↦ (hterm n).aemeasurable)]
  calc
    correlationRescaling d ε s *
        ∑' n : ℕ, ∫⁻ z : Boltzmann.Configuration d s,
          correlationSummand W t z n ∂volume ≤
        correlationRescaling d ε s *
          ∑' n : ℕ, inverseFactorial n * boltzmannGradActivity d ε ^ (s + n) := by
      apply mul_le_mul_right
      apply ENNReal.tsum_le_tsum
      intro n
      unfold correlationSummand
      rw [lintegral_const_mul'' _
        (measurable_correlationTailIntegral W t n (hW (s + n))).aemeasurable,
        lintegral_correlationTailIntegral W t n (hW (s + n))]
      exact mul_le_mul_right
        (lintegral_originalGrandCanonicalEvolution_le_activity_pow
          R hd hε f₀ (s + n) t) _
    _ = correlationRescaling d ε s * boltzmannGradActivity d ε ^ s *
        ∑' n : ℕ, inverseFactorial n * boltzmannGradActivity d ε ^ n := by
      simp_rw [pow_add]
      have hseries :
          (∑' n : ℕ, inverseFactorial n *
            (boltzmannGradActivity d ε ^ s * boltzmannGradActivity d ε ^ n)) =
          boltzmannGradActivity d ε ^ s *
            ∑' n : ℕ, inverseFactorial n * boltzmannGradActivity d ε ^ n := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro n
        ac_rfl
      rw [hseries, mul_assoc]

/-- The integrated original-flow correlation is finite. -/
theorem lintegral_rescaledCorrelation_originalGrandCanonicalEvolution_ne_top
    {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (s : ℕ) (t : ℝ≥0) :
    (∫⁻ z : Boltzmann.Configuration d s,
      rescaledCorrelation ε (originalGrandCanonicalEvolution R hd hε f₀)
        s t z ∂volume) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _
    (lintegral_rescaledCorrelation_originalGrandCanonicalEvolution_le_activitySeries
      R hd hε f₀ s t)
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.pow_ne_top (boltzmannGradActivity_ne_top d hε)))
    (tsum_inverseFactorial_mul_pow_ne_top (boltzmannGradActivity_ne_top d hε))

/-- The literal original-flow correlation is finite almost everywhere, with
no choice of a new representative and no pointwise upgrade. -/
theorem ae_rescaledCorrelation_originalGrandCanonicalEvolution_ne_top
    {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (s : ℕ) (t : ℝ≥0) :
    ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
      rescaledCorrelation ε (originalGrandCanonicalEvolution R hd hε f₀)
        s t z ≠ ⊤ := by
  exact (ae_lt_top
    (measurable_rescaledCorrelation ε _ s t
      (fun N ↦ measurable_originalGrandCanonicalEvolution R hd hε f₀ N t))
    (lintegral_rescaledCorrelation_originalGrandCanonicalEvolution_ne_top
      R hd hε f₀ s t)).mono (fun _ hz ↦ hz.ne)

/-- Passing the literal correlation to real values gives an integrable
function because its extended integral was proved finite first. -/
theorem integrable_toReal_rescaledCorrelation_originalGrandCanonicalEvolution
    {d : ℕ} {ε : ℝ}
    (R : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (s : ℕ) (t : ℝ≥0) :
    Integrable (fun z : Boltzmann.Configuration d s ↦
      (rescaledCorrelation ε (originalGrandCanonicalEvolution R hd hε f₀)
        s t z).toReal) :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_rescaledCorrelation ε _ s t
      (fun N ↦ measurable_originalGrandCanonicalEvolution R hd hε f₀ N t)).aemeasurable
    (lintegral_rescaledCorrelation_originalGrandCanonicalEvolution_ne_top R hd hε f₀ s t)

end

end Boltzmann.Statistical
