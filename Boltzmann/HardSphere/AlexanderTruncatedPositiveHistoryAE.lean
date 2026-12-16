module

public import Boltzmann.HardSphere.AlexanderTruncatedPositiveHistory
public import Boltzmann.HardSphere.AlexanderWellDefinedness

/-!
# Almost-everywhere actual truncated dynamics with source history bounds

An ACTUAL truncated certificate is constructed before every positive-band
observation. Each such original incoming history has ONE genuine existing
source view with the exact particle-line/recollision bound and all queried
source gates. The same regular-domain construction is used; no singular
certified fallback, semantic oracle or physical count bound is postulated.
The first-band and printed atom-count discrepancies remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.HardSphere

open Set MeasureTheory Boltzmann.Molecule

/-- On the unchanged conull physical domain, an actual truncated
certificate has genuine source reductions satisfying the EXISTING positive
cluster-bound consumer at ALL positive-band incoming observations. Each
view also realizes every queried particle-count gate at that same terminal. -/
theorem alexanderTruncated_positiveHistoryBounds_ae
    {d N Λ Γ : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (hΛ : 1 ≤ Λ) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      ∃ certificate : ModifiedDynamicsCertificate ε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z,
        ∀ (ell : ℕ) (_positive : 1 ≤ ell) (tau T : ℝ≥0) (_duration : 0 < tau),
          InPrescribedLayerBand ell tau T →
          ∃ view : Definition43PositiveCMoleculePrefixView N,
            Nonempty (Definition43HistoryReductionWitness (tau := tau) (certificate.history T)
              (.positiveLayers view)) ∧
            Definition43PositiveViewParticleLineClusterBounds Λ Γ view ∧
            ∀ (Lambda Gamma : ℕ) (pair : DistinctParticlePair N),
              Definition43ClusterGate .particleLineCount Lambda Gamma (.positiveLayers view) pair ↔
                alexanderTruncatedHistoryGoverningProperty Lambda Gamma T (certificate.history T) pair = true := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderDynamicalExceptionalSet (d := d) (N := N) hε)] with Z regular
  obtain ⟨certificate, _unique⟩ := modifiedDynamicsWellDefinedAt_of_notMem_dynamicalExceptionalSet
    hd hε (alexanderTruncatedHistoryGoverningProperty Λ Γ) Z regular
  exact ⟨certificate, fun ell positive tau T duration band =>
    certificate.truncatedHistory_exists_positiveHistoryBounds hΛ ell positive tau T duration band⟩

end Boltzmann.HardSphere
