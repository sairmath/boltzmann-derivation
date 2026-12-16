module

public import Boltzmann.Statistical.HardSphereEvolution
public import Boltzmann.Statistical.CorrelationError
public import Boltzmann.HardSphere.Proposition512Equation538ConfigurationHeadTailFubini

/-!
# Zero-time correlation representation by the initial sector series

Equation (1.7) supplies the initial grand-canonical sector densities.  At
time zero, the generated original hard-sphere evolution agrees with those
densities almost everywhere.  This module transports that equality through
the factorial correlation series in equation (1.11) and then through the
`L1` correlation error in equation (1.18).

The series displayed here is the literal, unsimplified initial series.  The
correlation identity is almost everywhere, not pointwise.  The error identity
is an equality in `ENNReal`; it permits `infinity = infinity` and retains the
existing `absoluteDifference` convention at infinite values.  These bridges
do not prove Proposition 5.18, a `B0` bound, a cumulant estimate, a decay
rate, or `ZeroTimeCorrelationBound`.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

set_option autoImplicit false

private theorem originalGrandCanonicalEvolution_zero_ae_core
    {d : ℕ} {epsilon : ℝ}
    (regularity : Boltzmann.HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (f₀ : OneParticleProbabilityDensity d) (N : ℕ) :
    originalGrandCanonicalEvolution regularity hd hepsilon f₀ N 0 =ᵐ[volume]
      initialSectorDensity epsilon f₀ := by
  exact originalEvolvedSectorDensity_zero_ae
    (regularity.sectorCertificate d N epsilon hd hepsilon)
    (supportedOnNonoverlap_initialSectorDensity epsilon f₀)

private theorem originalGrandCanonicalEvolution_zero_tailIntegral_ae_core
    {d : ℕ} {epsilon : ℝ}
    (regularity : Boltzmann.HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (f₀ : OneParticleProbabilityDensity d) (s n : ℕ) :
    (fun z : Boltzmann.Configuration d s ↦
      correlationTailIntegral
        (originalGrandCanonicalEvolution regularity hd hepsilon f₀)
        0 z n) =ᵐ[volume]
    (fun z : Boltzmann.Configuration d s ↦
      ∫⁻ zTail : Boltzmann.Configuration d n,
        initialSectorDensity epsilon f₀
          (appendConfiguration z zTail) ∂volume) := by
  have hpairs :
      (fun parts : Boltzmann.Configuration d s ×
          Boltzmann.Configuration d n ↦
        originalGrandCanonicalEvolution regularity hd hepsilon f₀
          (s + n) 0 (appendConfiguration parts.1 parts.2)) =ᵐ[
            (volume : Measure (Boltzmann.Configuration d s)).prod
              (volume : Measure (Boltzmann.Configuration d n))]
      (fun parts : Boltzmann.Configuration d s ×
          Boltzmann.Configuration d n ↦
        initialSectorDensity epsilon f₀
          (appendConfiguration parts.1 parts.2)) := by
    have hcomp :=
      (Boltzmann.HardSphere.measurePreserving_definition538ConfigurationHeadTailMeasurableEquiv
          d s n).symm.quasiMeasurePreserving.ae_eq_comp
            (originalGrandCanonicalEvolution_zero_ae_core
              regularity hd hepsilon f₀ (s + n))
    filter_upwards [hcomp] with parts hparts
    simpa only [Function.comp_apply,
      Boltzmann.HardSphere.definition538ConfigurationHeadTailMeasurableEquiv_symm_apply,
      configurationAppendEquiv_apply] using hparts
  letI : SigmaFinite
      (volume : Measure (Boltzmann.Configuration d s)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Fin s ↦ (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Fin s ↦ (volume : Measure (Boltzmann.PhasePoint d)))
  letI : SigmaFinite
      (volume : Measure (Boltzmann.Configuration d n)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d)))
  have hslices := Measure.ae_ae_eq_curry_of_prod hpairs
  filter_upwards [hslices] with z hz
  unfold correlationTailIntegral
  exact lintegral_congr_ae hz

/-- At time zero, the generated rescaled correlation is almost everywhere
the literal equation-(1.11) factorial series formed from the initial
equation-(1.7) sector densities. -/
theorem rescaledCorrelation_originalGrandCanonicalEvolution_zero_ae_eq_initialSeries
    {d : ℕ} {epsilon : ℝ}
    (regularity : Boltzmann.HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (f₀ : OneParticleProbabilityDensity d) (s : ℕ) :
    rescaledCorrelation epsilon
        (originalGrandCanonicalEvolution regularity hd hepsilon f₀) s 0
      =ᵐ[volume]
    fun z : Boltzmann.Configuration d s ↦
      correlationRescaling d epsilon s *
        ∑' n : ℕ, inverseFactorial n *
          ∫⁻ zTail : Boltzmann.Configuration d n,
            initialSectorDensity epsilon f₀
              (appendConfiguration z zTail) ∂volume := by
  have htail : ∀ n : ℕ,
      (fun z : Boltzmann.Configuration d s ↦
        correlationTailIntegral
          (originalGrandCanonicalEvolution regularity hd hepsilon f₀)
          0 z n) =ᵐ[volume]
      (fun z : Boltzmann.Configuration d s ↦
        ∫⁻ zTail : Boltzmann.Configuration d n,
          initialSectorDensity epsilon f₀
            (appendConfiguration z zTail) ∂volume) := by
    intro n
    exact originalGrandCanonicalEvolution_zero_tailIntegral_ae_core
      regularity hd hepsilon f₀ s n
  have hall : ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
      ∀ n : ℕ,
        correlationTailIntegral
            (originalGrandCanonicalEvolution regularity hd hepsilon f₀)
            0 z n =
          ∫⁻ zTail : Boltzmann.Configuration d n,
            initialSectorDensity epsilon f₀
              (appendConfiguration z zTail) ∂volume :=
    ae_all_iff.mpr htail
  filter_upwards [hall] with z hz
  unfold rescaledCorrelation correlationSummand
  congr 1
  apply tsum_congr
  intro n
  rw [hz n]

/-- The equation-(1.18) `L1` error at zero equals the integral formed from
the literal initial factorial series.  This identity supplies no upper bound
for the common value. -/
theorem correlationErrorL1_originalGrandCanonicalEvolution_zero_eq_initialSeries
    {d : ℕ} {epsilon : ℝ}
    (regularity : Boltzmann.HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (f₀ : OneParticleProbabilityDensity d) (s : ℕ)
    (comparison : Boltzmann.PhasePoint d → ℝ≥0∞) :
    correlationErrorL1 epsilon
        (originalGrandCanonicalEvolution regularity hd hepsilon f₀)
        s 0 comparison =
      ∫⁻ z : Boltzmann.Configuration d s,
        absoluteDifference
          (correlationRescaling d epsilon s *
            ∑' n : ℕ, inverseFactorial n *
              ∫⁻ zTail : Boltzmann.Configuration d n,
                initialSectorDensity epsilon f₀
                  (appendConfiguration z zTail) ∂volume)
          (boltzmannProductComparison epsilon s comparison z) ∂volume := by
  unfold correlationErrorL1
  apply lintegral_congr_ae
  filter_upwards [
    rescaledCorrelation_originalGrandCanonicalEvolution_zero_ae_eq_initialSeries
      regularity hd hepsilon f₀ s] with z hz
  rw [hz]

end

end Boltzmann.Statistical
