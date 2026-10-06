module

public import Boltzmann.Statistical.OriginalCorrelationFinite
public import Boltzmann.Statistical.FiniteCorrelationError

/-!
# Original-flow correlation certificate independence

Source: Proposition 1.2 and Definition 1.3, locked paper 2408.07818v3,
pages 4--7. The paper discards the exceptional null set before defining the
grand-canonical correlations in equation (1.11). Different regular-flow
certificates therefore must not alter those correlations or their equation
(1.18) error except on null sets.

The proof starts from sector-level almost-everywhere equality. It pulls this
equality back through the exact measure-preserving ordered head/tail split,
uses almost-everywhere tail sections, and intersects the countably many
resulting summand equalities. It does not infer termwise identities from an
aggregate integral or replace a null-set equality by a pointwise one.

The error identities hold as extended-value equalities even for arbitrary
comparison densities. The guarded finite-error predicate is transported as
an iff, with its finiteness conditions retained. No rate estimate, Boltzmann
solution assumption, or new original-flow existence assertion is used.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private instance certificateIndependence_configurationSigmaFinite (d N : ℕ) :
    SigmaFinite (volume : Measure (Boltzmann.Configuration d N)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin N ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin N ↦ (volume : Measure (Boltzmann.PhasePoint d)))

/-- Sector-level almost-everywhere equality yields almost-everywhere equality
of the literal tail marginal, not equality for every fixed head. -/
theorem correlationTailIntegral_congr_ae {d s n : ℕ}
    {W₁ W₂ : SectorDensityEvolution d} (t : ℝ≥0)
    (hsector : W₁ (s + n) t =ᵐ[volume] W₂ (s + n) t) :
    (fun z : Boltzmann.Configuration d s ↦ correlationTailIntegral W₁ t z n)
      =ᵐ[volume]
    (fun z : Boltzmann.Configuration d s ↦ correlationTailIntegral W₂ t z n) := by
  have hpairs :
      (fun parts : Boltzmann.Configuration d s × Boltzmann.Configuration d n ↦
        W₁ (s + n) t (appendConfiguration parts.1 parts.2)) =ᵐ[
          (volume : Measure (Boltzmann.Configuration d s)).prod
            (volume : Measure (Boltzmann.Configuration d n))]
      (fun parts : Boltzmann.Configuration d s × Boltzmann.Configuration d n ↦
        W₂ (s + n) t (appendConfiguration parts.1 parts.2)) := by
    have hcomp :=
      (HardSphere.measurePreserving_definition538ConfigurationHeadTailMeasurableEquiv
        d s n).symm.quasiMeasurePreserving.ae_eq_comp hsector
    filter_upwards [hcomp] with parts hparts
    simpa only [Function.comp_apply,
      HardSphere.definition538ConfigurationHeadTailMeasurableEquiv_symm_apply,
      configurationAppendEquiv_apply] using hparts
  have hslices := Measure.ae_ae_eq_curry_of_prod hpairs
  filter_upwards [hslices] with z hz
  exact lintegral_congr_ae hz

/-- The exact factorial correlation series respects sectorwise
almost-everywhere equality at the selected time. The rescaling and every
factorial coefficient remain unchanged. -/
theorem rescaledCorrelation_congr_ae {d : ℕ}
    (ε : ℝ) {W₁ W₂ : SectorDensityEvolution d} (s : ℕ) (t : ℝ≥0)
    (hsector : ∀ N, W₁ N t =ᵐ[volume] W₂ N t) :
    rescaledCorrelation ε W₁ s t =ᵐ[volume] rescaledCorrelation ε W₂ s t := by
  have htail : ∀ n : ℕ,
      (fun z : Boltzmann.Configuration d s ↦ correlationTailIntegral W₁ t z n)
        =ᵐ[volume]
      (fun z : Boltzmann.Configuration d s ↦ correlationTailIntegral W₂ t z n) :=
    fun n ↦ correlationTailIntegral_congr_ae t (hsector (s + n))
  have hall : ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
      ∀ n : ℕ, correlationTailIntegral W₁ t z n = correlationTailIntegral W₂ t z n :=
    ae_all_iff.mpr htail
  filter_upwards [hall] with z hz
  unfold rescaledCorrelation correlationSummand
  congr 1
  apply tsum_congr
  intro n
  rw [hz n]

/-- Equality of actual correlation representatives almost everywhere gives
an exact equality of the extended equation-(1.18) error. No finiteness of the
comparison is required for this representation identity. -/
theorem correlationErrorL1_congr_rescaledCorrelation_ae {d : ℕ}
    (ε : ℝ) {W₁ W₂ : SectorDensityEvolution d} (s : ℕ) (t : ℝ≥0)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (hcorrelation : rescaledCorrelation ε W₁ s t =ᵐ[volume]
      rescaledCorrelation ε W₂ s t) :
    correlationErrorL1 ε W₁ s t f = correlationErrorL1 ε W₂ s t f := by
  apply lintegral_congr_ae
  filter_upwards [hcorrelation] with z hz
  rw [hz]

/-- The guarded finite-error assertion is independent of an
almost-everywhere change of the correlation representative. Both its
finiteness requirements and the numerical bound are transported. -/
theorem finiteCorrelationErrorBound_congr_rescaledCorrelation_ae {d : ℕ}
    (ε : ℝ) {W₁ W₂ : SectorDensityEvolution d} (s : ℕ) (t : ℝ≥0)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (bound : ℝ)
    (hcorrelation : rescaledCorrelation ε W₁ s t =ᵐ[volume]
      rescaledCorrelation ε W₂ s t) :
    FiniteCorrelationErrorBound ε W₁ s t f bound ↔
      FiniteCorrelationErrorBound ε W₂ s t f bound := by
  have herror := correlationErrorL1_congr_rescaledCorrelation_ae ε s t f hcorrelation
  constructor
  · rintro ⟨hfinite, hcomparison, hbound⟩
    refine ⟨?_, hcomparison, ?_⟩
    · filter_upwards [hfinite, hcorrelation] with z hz heq
      rwa [← heq]
    · rw [← herror]
      exact hbound
  · rintro ⟨hfinite, hcomparison, hbound⟩
    refine ⟨?_, hcomparison, ?_⟩
    · filter_upwards [hfinite, hcorrelation] with z hz heq
      rwa [heq]
    · rw [herror]
      exact hbound

/-- Equation (1.11) for the actual generated grand-canonical evolution is
independent almost everywhere of the original-flow regularity certificate,
for every particle number and every nonnegative time. -/
theorem rescaledCorrelation_originalGrandCanonicalEvolution_certificate_independent
    {d : ℕ} {ε : ℝ}
    (R₁ R₂ : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (s : ℕ) (t : ℝ≥0) :
    rescaledCorrelation ε (originalGrandCanonicalEvolution R₁ hd hε f₀) s t
      =ᵐ[volume]
    rescaledCorrelation ε (originalGrandCanonicalEvolution R₂ hd hε f₀) s t :=
  rescaledCorrelation_congr_ae ε s t fun N ↦
    originalGrandCanonicalEvolution_certificate_independent R₁ R₂ hd hε f₀ N t

/-- The actual equation-(1.18) extended error is exactly independent of the
selected original-flow regularity certificate. -/
theorem correlationErrorL1_originalGrandCanonicalEvolution_certificate_independent
    {d : ℕ} {ε : ℝ}
    (R₁ R₂ : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (s : ℕ) (t : ℝ≥0)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) :
    correlationErrorL1 ε (originalGrandCanonicalEvolution R₁ hd hε f₀) s t f =
      correlationErrorL1 ε (originalGrandCanonicalEvolution R₂ hd hε f₀) s t f :=
  correlationErrorL1_congr_rescaledCorrelation_ae ε s t f
    (rescaledCorrelation_originalGrandCanonicalEvolution_certificate_independent
      R₁ R₂ hd hε f₀ s t)

/-- The finite-error conclusion of the repaired Theorem 1 interface has no
dependence on the original-flow certificate, even for an arbitrary common
comparison density. This proves an iff, not an assumed uniformity premise. -/
theorem finiteCorrelationErrorBound_originalGrandCanonicalEvolution_certificate_independent
    {d : ℕ} {ε : ℝ}
    (R₁ R₂ : HardSphere.OriginalHardSphereRegularityInput)
    (hd : 2 ≤ d) (hε : 0 < ε)
    (f₀ : OneParticleProbabilityDensity d) (s : ℕ) (t : ℝ≥0)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (bound : ℝ) :
    FiniteCorrelationErrorBound ε (originalGrandCanonicalEvolution R₁ hd hε f₀)
        s t f bound ↔
      FiniteCorrelationErrorBound ε (originalGrandCanonicalEvolution R₂ hd hε f₀)
        s t f bound :=
  finiteCorrelationErrorBound_congr_rescaledCorrelation_ae ε s t f bound
    (rescaledCorrelation_originalGrandCanonicalEvolution_certificate_independent
      R₁ R₂ hd hε f₀ s t)

end

end Boltzmann.Statistical
