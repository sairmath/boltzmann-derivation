module

public import Boltzmann.HardSphere.Section4ActualPositiveCorrelation
public import Boltzmann.HardSphere.AlexanderOriginalRegularityInput
public import Boltzmann.Statistical.CorrelationCertificateIndependence

/-!
# The original grand-canonical evolution and the actual Section 4 source

This is the flow/correlation readback needed by the actual-object I4 consumer.
The original initial law, backward flow, nonoverlap carrier, epsilon power,
factorial tail sum and retained roots are unchanged.

Certificate independence first compares two ORIGINAL certificate-based
densities. The separate readback of the explicit constructed certificate
then uses its actual negative-time inverse on the regular subtype. Thus
certificate independence is not used as an identity with an unrelated flow.
Only the certificate's proved null exceptional set is discarded. Outside
nonoverlap both source densities are zero. No matching, integrability,
pointwise finiteness, extra flow law, or positive-particle premise is added;
the same proof includes the vacuum N=0.

The correlation theorem reuses the proved AE tail-integral transport. It
does not provide any numerical correlation estimate or uniform-time rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section4OriginalEvolutionActualCorrelationReadback

open Classical MeasureTheory Boltzmann.Statistical Section4ActualAE
open scoped ENNReal NNReal

noncomputable section

private theorem explicitOriginalCertificate_ae_backwardDensity
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (query : ℝ≥0) (W : ConfigurationDensity d N) :
    originalEvolvedSectorDensity
        (alexanderOriginalHardSphereFlowCertificate d N epsilon hd positive) query W =ᵐ[volume]
      (Boltzmann.nonoverlapSet d N epsilon).indicator
        (fun output => W (alexanderOriginalRealTimeFlow positive (-(query : ℝ)) output)) := by
  let certificate := alexanderOriginalHardSphereFlowCertificate d N epsilon hd positive
  have outsideExceptional : ∀ᵐ output : Boltzmann.Configuration d N ∂volume,
      output ∉ certificate.exceptional :=
    measure_eq_zero_iff_ae_notMem.mp certificate.exceptional_null
  filter_upwards [outsideExceptional] with output outside
  by_cases physical : output ∈ Boltzmann.nonoverlapSet d N epsilon
  · rw [Set.indicator_of_mem physical]
    let regular : OriginalRegularConfiguration d N epsilon certificate.exceptional :=
      ⟨output, physical, outside⟩
    have read := originalEvolvedSectorDensity_apply_regular certificate query W regular
    exact read.trans rfl
  · rw [supportedOnNonoverlap_originalEvolvedSectorDensity certificate query W output physical,
      Set.indicator_of_notMem physical]

/-- SAME initial ensemble, diameter and time: the actual original sector
is AE the certificate-based evolution used by Theorem 1, for every N
including the literal zero-particle sector. -/
theorem ae_originalGrandCanonicalEvolution_eq_actualOriginalPositiveSector
    {d : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (R : OriginalHardSphereRegularityInput) (tau : ℝ≥0) (L : ℕ)
    (f0 : OneParticleProbabilityDensity d) (N : ℕ) :
    originalGrandCanonicalEvolution R hd positive f0 N ((L : ℝ≥0) * tau) =ᵐ[volume]
      actualOriginalPositiveSector positive tau L f0 N := by
  have certificates := originalEvolvedSectorDensity_certificate_independent
    (R.sectorCertificate d N epsilon hd positive)
    (alexanderOriginalHardSphereFlowCertificate d N epsilon hd positive)
    ((L : ℝ≥0) * tau) (initialSectorDensity epsilon f0)
  exact certificates.trans (explicitOriginalCertificate_ae_backwardDensity hd positive
    ((L : ℝ≥0) * tau) (initialSectorDensity epsilon f0))

/-- The original epsilon rescaling, 1/n! tail sum and retained-root
correlation are transported through the SAME sector AE laws. No finiteness
or summability premise, certificate identity or timewise common conull set
is used. This directly supplies the I4 original-correlation readback. -/
theorem ae_rescaledCorrelation_eq_actualOriginalPositiveCorrelation
    {d : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (R : OriginalHardSphereRegularityInput) (tau : ℝ≥0) (L : ℕ)
    (f0 : OneParticleProbabilityDensity d) (s : ℕ) :
    rescaledCorrelation epsilon (originalGrandCanonicalEvolution R hd positive f0)
        s ((L : ℝ≥0) * tau) =ᵐ[volume]
      actualOriginalPositiveCorrelation positive tau L f0 s := by
  let sameSector : SectorDensityEvolution d :=
    fun N _ => actualOriginalPositiveSector positive tau L f0 N
  have read := rescaledCorrelation_congr_ae epsilon
    (W₁ := originalGrandCanonicalEvolution R hd positive f0) (W₂ := sameSector)
    s ((L : ℝ≥0) * tau)
    (fun N => ae_originalGrandCanonicalEvolution_eq_actualOriginalPositiveSector
      hd positive R tau L f0 N)
  exact read

end
end Boltzmann.HardSphere.Section4OriginalEvolutionActualCorrelationReadback
