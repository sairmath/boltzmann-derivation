module

public import Boltzmann.HardSphere.AlexanderOriginalVolumeTransport
public import Boltzmann.HardSphere.AlexanderOriginalInvariantCarrier

/-!
# Volume of the explicit reversed endpoint

Velocity reversal preserves the exact physical restricted volume. The
proved original forward-volume theorem therefore gives the same statement
for the explicit reversed endpoint. Its inverse interpretation is only
almost everywhere here; actual inverse maps on the invariant carrier are
constructed separately by injectivity and arbitrarily long actual past.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- The explicit reversed endpoint is AE measurable and preserves actual
nonoverlap volume. This is composition of proved volume identities, not an
assumption that formal time reversal is pointwise correct at contact states. -/
theorem aemeasurable_map_alexanderOriginalReverseCandidate
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    AEMeasurable (alexanderOriginalReverseCandidate (d := d) (N := N) ε T)
        (volume.restrict (Boltzmann.nonoverlapSet d N ε)) ∧
      Measure.map (alexanderOriginalReverseCandidate ε T)
        (volume.restrict (Boltzmann.nonoverlapSet d N ε)) =
        volume.restrict (Boltzmann.nonoverlapSet d N ε) := by
  let μ := volume.restrict (Boltzmann.nonoverlapSet d N ε)
  let R := reverseConfigurationVelocities (d := d) (N := N)
  let F := alexanderOriginalFlow (d := d) (N := N) ε T
  have reversal : MeasurePreserving R μ μ :=
    measurePreserving_reverseConfigurationVelocities_nonoverlap d N ε
  obtain ⟨forwardMeasurable, forwardVolume⟩ := aemeasurable_map_alexanderOriginalFlow (N := N) hd hε T
  have forwardMeasurable' : AEMeasurable F (Measure.map R μ) := by
    rw [reversal.map_eq]
    exact forwardMeasurable
  have firstMeasurable : AEMeasurable (F ∘ R) μ :=
    forwardMeasurable'.comp_aemeasurable reversal.measurable.aemeasurable
  have firstVolume : Measure.map (F ∘ R) μ = μ := by
    rw [← AEMeasurable.map_map_of_aemeasurable forwardMeasurable' reversal.measurable.aemeasurable,
      reversal.map_eq]
    exact forwardVolume
  have reversedMeasurable : AEMeasurable R (Measure.map (F ∘ R) μ) := by
    rw [firstVolume]
    exact reversal.measurable.aemeasurable
  refine ⟨reversedMeasurable.comp_aemeasurable firstMeasurable, ?_⟩
  change Measure.map (R ∘ (F ∘ R)) μ = μ
  rw [← AEMeasurable.map_map_of_aemeasurable reversedMeasurable firstMeasurable,
    firstVolume, reversal.map_eq]

/-- Almost every reversed endpoint belongs to the genuine past-complete
carrier, as a consequence of its proved volume law and the carrier's
conullness. No backwards trajectory is supplied as a hypothesis. -/
theorem alexanderOriginalReverseCandidate_mem_invariantCarrier_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    ∀ᵐ Y : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      alexanderOriginalReverseCandidate ε T Y ∈ alexanderOriginalInvariantCarrier d N ε := by
  obtain ⟨measurable, preserves⟩ := aemeasurable_map_alexanderOriginalReverseCandidate (N := N) hd hε T
  apply ae_of_ae_map measurable
  rw [preserves]
  exact ae_mem_alexanderOriginalInvariantCarrier hd hε

end Boltzmann.HardSphere
