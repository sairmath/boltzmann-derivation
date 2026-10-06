module

public import Boltzmann.HardSphere.AlexanderIncomingHistoryGate
public import Boltzmann.HardSphere.AlexanderWellDefinedness

/-!
# Almost-everywhere physical certificates with exact source history gates

The SAME proved regular domain constructs actual governing certificates
whose every positive-band observation has a genuine existing reduction
witness and the original source particle-count gate at that SAME incoming
terminal. No source molecule, reduction oracle, parse, finite-count or gate
soundness certificate is postulated. Singular-state certified existence,
the zero-layer first band and printed atom-count identification remain
outside this theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped NNReal

namespace Boltzmann.HardSphere

open Set MeasureTheory Boltzmann.Molecule

/-- On the existing single regular domain, BFK supplies incoming finiteness
and the constructed source view gives ALL queried source gates. The view
is chosen before the thresholds and pairs, on the original closed history. -/
theorem ModifiedDynamicsCertificate.regular_exists_positiveHistoryGate
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate ε Pro Z)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε)
    (ell : ℕ) (positive : 1 ≤ ell) (tau T : ℝ≥0) (duration : 0 < tau)
    (band : InPrescribedLayerBand ell tau T) :
    ∃ view : Definition43PositiveCMoleculePrefixView N,
      Nonempty (Definition43HistoryReductionWitness (tau := tau) (certificate.history T)
        (.positiveLayers view)) ∧
      ∀ (Lambda Gamma : ℕ) (pair : DistinctParticlePair N),
        Definition43ClusterGate .particleLineCount Lambda Gamma (.positiveLayers view) pair ↔
          alexanderTruncatedHistoryGoverningProperty Lambda Gamma T (certificate.history T) pair = true :=
  certificate.finiteIncoming_exists_positiveHistoryGate
    ((certificate.satisfiesBFKCollisionBound_of_notMem_exceptional regular).collisionTimesFinite.inter_of_left
      (Iio T)) ell positive tau duration band

/-- One ACTUAL certificate is constructed almost everywhere, before ALL
positive observations. Its genuine source reductions realize the same
incoming history and particle-count gates. The dimension and diameter
conditions remain explicit, and the exceptional set is not enlarged. -/
theorem modifiedDynamics_positiveHistoryGate_ae
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (Pro : ModifiedGoverningProperty d N ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume,
      ∃ certificate : ModifiedDynamicsCertificate ε Pro Z,
        ∀ (ell : ℕ) (_positive : 1 ≤ ell) (tau T : ℝ≥0) (_duration : 0 < tau),
          InPrescribedLayerBand ell tau T →
          ∃ view : Definition43PositiveCMoleculePrefixView N,
            Nonempty (Definition43HistoryReductionWitness (tau := tau) (certificate.history T)
              (.positiveLayers view)) ∧
            ∀ (Lambda Gamma : ℕ) (pair : DistinctParticlePair N),
              Definition43ClusterGate .particleLineCount Lambda Gamma (.positiveLayers view) pair ↔
                alexanderTruncatedHistoryGoverningProperty Lambda Gamma T (certificate.history T) pair = true := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_alexanderDynamicalExceptionalSet (d := d) (N := N) hε)] with Z regular
  obtain ⟨certificate, _unique⟩ :=
    modifiedDynamicsWellDefinedAt_of_notMem_dynamicalExceptionalSet hd hε Pro Z regular
  exact ⟨certificate, fun ell positive tau T duration band =>
    certificate.regular_exists_positiveHistoryGate regular ell positive tau T duration band⟩

end Boltzmann.HardSphere
