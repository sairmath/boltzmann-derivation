module

public import Boltzmann.HardSphere.AlexanderFiniteIncomingReduction
public import Boltzmann.HardSphere.AlexanderWellDefinedness

/-!
# Actual positive-history C-reduction witnesses almost everywhere

The already proved single dynamical exceptional set supplies the BFK bound
for every actual certificate at a regular initial state. Hence incoming
finiteness is derived, not assumed. The finite-history construction then
fills the EXISTING source consumer for every positive band, with the same
physical duration and the whole incoming history.

The almost-everywhere theorem constructs an actual certificate BEFORE
quantifying over observations and bands. It does not fabricate a total
certified flow on singular initial states or validate the first-band oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.HardSphere

open Set MeasureTheory Boltzmann.Molecule

/-- The proved regular-domain BFK theorem discharges incoming finiteness
for an arbitrary actual governing certificate. Every other reduction input
is constructed from its physical word; the original exceptional set remains
explicit and is not enlarged in a history-dependent way. -/
theorem ModifiedDynamicsCertificate.regular_exists_positiveHistoryWitness
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate ε Pro Z)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε)
    (ell : ℕ) (positive : 1 ≤ ell) (tau T : ℝ≥0) (duration : 0 < tau)
    (band : InPrescribedLayerBand ell tau T) :
    ∃ view : Definition43PositiveCMoleculePrefixView N,
      Nonempty (Definition43HistoryReductionWitness (tau := tau) (certificate.history T)
        (.positiveLayers view)) :=
  certificate.finiteIncoming_exists_positiveHistoryWitness
    ((certificate.satisfiesBFKCollisionBound_of_notMem_exceptional regular).collisionTimesFinite.inter_of_left
      (Iio T)) ell positive tau duration band

/-- A single almost-everywhere set supplies an ACTUAL modified certificate
and genuine source history witnesses at EVERY positive-band observation.
Dimension at least two and positive diameter remain explicit. No source
molecule, reduction oracle, parse, finite-count or physical-realization
certificate is an external premise. The first-band zero-layer case is not
included or silently reindexed. -/
theorem modifiedDynamics_positiveHistoryRealization_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      ∃ certificate : ModifiedDynamicsCertificate ε Pro Z,
        ∀ (ell : ℕ) (_positive : 1 ≤ ell) (tau T : ℝ≥0) (_duration : 0 < tau),
          InPrescribedLayerBand ell tau T →
          ∃ view : Definition43PositiveCMoleculePrefixView N,
            Nonempty (Definition43HistoryReductionWitness (tau := tau) (certificate.history T)
              (.positiveLayers view)) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderDynamicalExceptionalSet (d := d) (N := N) hε)] with Z regular
  obtain ⟨certificate, _unique⟩ :=
    modifiedDynamicsWellDefinedAt_of_notMem_dynamicalExceptionalSet hd hε Pro Z regular
  exact ⟨certificate, fun ell positive tau T duration band =>
    certificate.regular_exists_positiveHistoryWitness regular ell positive tau T duration band⟩

end Boltzmann.HardSphere
