module

public import Boltzmann.HardSphere.Section4ActualPositiveIteration
public import Boltzmann.HardSphere.Section4OriginalInitialL1
public import Boltzmann.HardSphere.AlexanderExtendedOriginalSignedAgreement

/-!
# Actual grand-canonical tails and the Chapter 4 decomposition

Original initial law (1.7), actual ordered particle-cap dynamics, and the
literal propagated error of (4.16) determine all sector functions. Their
factorial L1 series are finite by the initial activity majorant and actual
transport contraction. Fubini and Tonelli give tail integrability and
absolute series convergence on the correct retained-configuration conull
set. No convergence premise or legacy semantic sector record is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section4ActualAE
open Classical MeasureTheory Statistical
open scoped NNReal ENNReal
noncomputable section

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (caps : ℕ → ℕ) (Gamma : ℕ) (tau : ℝ≥0) (timePositive : 0 < tau) (L : ℕ)
  (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)

/-- Original (4.14)--(4.15) on the genuine initial law (1.7). -/
def actualTruncatedInitialSector (N : ℕ) : Configuration d N → ℝ :=
  actualTruncatedIteration hd positive caps Gamma tau L
    (fun point => (initialSectorDensity epsilon f0 point).toReal)

/-- Original (4.16) on the SAME initial law and actual ordered T factors. -/
def actualErrorInitialSector (N : ℕ) : Configuration d N → ℝ :=
  actualIteratedErrorSector hd positive caps Gamma tau timePositive L
    (fun point => (initialSectorDensity epsilon f0 point).toReal)

include capPositive in
private theorem truncated_integrable (N : ℕ) :
    Integrable (actualTruncatedInitialSector hd positive caps Gamma tau L f0 N) :=
  (integrable_integral_actualTruncatedIteration hd positive caps Gamma tau L capPositive _
    (section4_integrable_initialSectorDensity_toReal positive f0)).1

include capPositive in
private theorem error_integrable (N : ℕ) :
    Integrable (actualErrorInitialSector hd positive caps Gamma tau timePositive L f0 N) :=
  (integrable_integral_actualIteratedErrorSector hd positive caps Gamma tau timePositive L capPositive _
    (section4_integrable_initialSectorDensity_toReal positive f0)).1

include capPositive finite in
/-- The genuine truncated factorial L1 tail is finite for every s. -/
theorem actualTruncatedGrandCanonicalL1_ne_top (s : ℕ) :
    (∑' n : ℕ, inverseFactorial n * ∫⁻ point : Configuration d (s + n),
      ‖actualTruncatedInitialSector hd positive caps Gamma tau L f0 (s + n) point‖ₑ) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (section4_initialGrandCanonicalL1_ne_top positive f0 finite s)
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  rw [← ofReal_integral_norm_eq_lintegral_enorm
      (truncated_integrable hd positive caps Gamma tau L capPositive f0 (s + n)),
    ← ofReal_integral_norm_eq_lintegral_enorm
      (section4_integrable_initialSectorDensity_toReal (N := s + n) positive f0)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.norm_eq_abs, actualTruncatedInitialSector] using integral_abs_actualTruncatedIteration_le
    hd positive caps Gamma tau L capPositive
    (fun point : Configuration d (s + n) => (initialSectorDensity epsilon f0 point).toReal)
    (section4_integrable_initialSectorDensity_toReal positive f0)

include capPositive finite in
/-- The genuine error factorial L1 tail is finite, with a bound independent
of the number of layers. This is derived from the original initial law. -/
theorem actualErrorGrandCanonicalL1_ne_top (s : ℕ) :
    (∑' n : ℕ, inverseFactorial n * ∫⁻ point : Configuration d (s + n),
      ‖actualErrorInitialSector hd positive caps Gamma tau timePositive L f0 (s + n) point‖ₑ) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (b := (2 : ℝ≥0∞) *
    ∑' n : ℕ, inverseFactorial n * ∫⁻ point : Configuration d (s + n),
      ‖(initialSectorDensity epsilon f0 point).toReal‖ₑ)
  · exact ENNReal.mul_ne_top (by norm_num)
      (section4_initialGrandCanonicalL1_ne_top positive f0 finite s)
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    have bound : (∫⁻ point : Configuration d (s + n),
        ‖actualErrorInitialSector hd positive caps Gamma tau timePositive L f0 (s + n) point‖ₑ) ≤
        2 * ∫⁻ point : Configuration d (s + n), ‖(initialSectorDensity epsilon f0 point).toReal‖ₑ := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm
          (error_integrable hd positive caps Gamma tau timePositive L capPositive f0 (s + n)),
        ← ofReal_integral_norm_eq_lintegral_enorm
          (section4_integrable_initialSectorDensity_toReal (N := s + n) positive f0)]
      rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (∫ x : Configuration d (s + n),
        ‖(initialSectorDensity epsilon f0 x).toReal‖) =
        ENNReal.ofReal (2 * ∫ x : Configuration d (s + n),
          ‖(initialSectorDensity epsilon f0 x).toReal‖) by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
      apply ENNReal.ofReal_le_ofReal
      simpa only [Real.norm_eq_abs, actualErrorInitialSector] using integral_abs_actualIteratedErrorSector_le
        hd positive caps Gamma tau timePositive L capPositive
        (fun point : Configuration d (s + n) => (initialSectorDensity epsilon f0 point).toReal)
        (section4_integrable_initialSectorDensity_toReal positive f0)
    calc
      _ ≤ inverseFactorial n * (2 * ∫⁻ point : Configuration d (s + n),
          ‖(initialSectorDensity epsilon f0 point).toReal‖ₑ) := mul_le_mul_right bound _
      _ = _ := by ac_rfl

private theorem inverseFactorial_finite (n : ℕ) : inverseFactorial n ≠ ⊤ := by
  simp [inverseFactorial, Nat.factorial_ne_zero]

include capPositive finite in
/-- Actual signed tail series converge absolutely at almost every retained
configuration, for both the truncated and original propagated error terms. -/
theorem ae_actualCorrelationSeries_summable (s : ℕ) :
    ∀ᵐ head : Configuration d s ∂volume,
      (Summable fun n : ℕ => (inverseFactorial n).toReal *
        ∫ tail : Configuration d n,
          actualTruncatedInitialSector hd positive caps Gamma tau L f0 (s + n)
            (appendConfiguration head tail)) ∧
      Summable fun n : ℕ => (inverseFactorial n).toReal *
        ∫ tail : Configuration d n,
          actualErrorInitialSector hd positive caps Gamma tau timePositive L f0 (s + n)
            (appendConfiguration head tail) := by
  exact (ae_summable_tail_integral_of_tsum_ne_top
    (fun n => actualTruncatedInitialSector hd positive caps Gamma tau L f0 (s + n))
    (fun n => truncated_integrable hd positive caps Gamma tau L capPositive f0 (s + n))
    inverseFactorial inverseFactorial_finite
    (actualTruncatedGrandCanonicalL1_ne_top hd positive caps Gamma tau L capPositive f0 finite s)).and
      (ae_summable_tail_integral_of_tsum_ne_top
        (fun n => actualErrorInitialSector hd positive caps Gamma tau timePositive L f0 (s + n))
        (fun n => error_integrable hd positive caps Gamma tau timePositive L capPositive f0 (s + n))
        inverseFactorial inverseFactorial_finite
        (actualErrorGrandCanonicalL1_ne_top hd positive caps Gamma tau timePositive L capPositive f0 finite s))

/-- The original physical evolution on its nonoverlap carrier, extended
by zero as in (1.10), applied to the original real initial density. -/
def actualOriginalInitialSector (N : ℕ) : Configuration d N → ℝ :=
  alexanderOriginalAmbientFlowOperatorReal positive ((L : ℝ≥0) * tau)
    (fun point => (initialSectorDensity epsilon f0 point).toReal)

/-- The literal signed correlation series with the original epsilon
power, 1/n! weight and exact retained/tail split. -/
def actualSignedCorrelation (epsilon : ℝ) (sector : ∀ N, Configuration d N → ℝ)
    (s : ℕ) (head : Configuration d s) : ℝ :=
  epsilon ^ (s * (d - 1)) * ∑' n : ℕ, (inverseFactorial n).toReal *
    ∫ tail : Configuration d n, sector (s + n) (appendConfiguration head tail)

private theorem originalSector_ae_decomposes (N : ℕ) :
    actualOriginalInitialSector positive tau L f0 N =ᵐ[volume]
      fun output => actualTruncatedInitialSector hd positive caps Gamma tau L f0 N output +
        actualErrorInitialSector hd positive caps Gamma tau timePositive L f0 N output := by
  have original := alexanderExtendedOriginalFlowOperatorReal_ae_eq hd positive ((L : ℝ≥0) * tau)
    (fun point : Configuration d N => (initialSectorDensity epsilon f0 point).toReal) (by
      intro point outside
      rw [supportedOnNonoverlap_initialSectorDensity epsilon f0 point outside, ENNReal.toReal_zero])
  exact original.symm.trans (ae_actual_equation413 hd positive caps Gamma tau timePositive L _)

include capPositive in
/-- Fubini transports the ACTUAL sector decomposition to every tail
integral on one retained-volume conull set. No claim is made at every root. -/
theorem ae_actualOriginalCorrelationTail_eq (s : ℕ) :
    ∀ᵐ head : Configuration d s ∂volume, ∀ n : ℕ,
      (∫ tail : Configuration d n,
        actualOriginalInitialSector positive tau L f0 (s + n) (appendConfiguration head tail)) =
      (∫ tail : Configuration d n,
        actualTruncatedInitialSector hd positive caps Gamma tau L f0 (s + n) (appendConfiguration head tail)) +
      ∫ tail : Configuration d n,
        actualErrorInitialSector hd positive caps Gamma tau timePositive L f0 (s + n)
          (appendConfiguration head tail) := by
  rw [ae_all_iff]
  intro n
  haveI : SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Configuration d n)) := Measure.pi.sigmaFinite _
  have pulled := (measurePreserving_configurationAppendMeasurableEquiv d s n).quasiMeasurePreserving.ae
    (originalSector_ae_decomposes hd positive caps Gamma tau timePositive L f0 (s + n))
  have tails := Measure.ae_ae_of_ae_prod pulled
  filter_upwards [tails,
    Statistical.Integrable.ae_integrable_tail_of_append
      (truncated_integrable hd positive caps Gamma tau L capPositive f0 (s + n)),
    Statistical.Integrable.ae_integrable_tail_of_append
      (error_integrable hd positive caps Gamma tau timePositive L capPositive f0 (s + n))]
      with head same truncIntegrable errorIntegrable
  calc
    _ = ∫ tail : Configuration d n,
        actualTruncatedInitialSector hd positive caps Gamma tau L f0 (s + n) (appendConfiguration head tail) +
        actualErrorInitialSector hd positive caps Gamma tau timePositive L f0 (s + n)
          (appendConfiguration head tail) := by
      apply integral_congr_ae
      filter_upwards [same] with tail equality
      simpa only [configurationAppendMeasurableEquiv_apply] using equality
    _ = _ := integral_add truncIntegrable errorIntegrable

include capPositive finite in
/-- Original (3.14), from the actual Chapter 4 construction and initial
law: the original correlation equals the truncated plus error series AE.
Both series converge by proved factorial L1 bounds, not a supplied premise. -/
theorem ae_actual_equation314 (s : ℕ) :
    actualSignedCorrelation epsilon (actualOriginalInitialSector positive tau L f0) s =ᵐ[volume]
      fun head => actualSignedCorrelation epsilon
        (actualTruncatedInitialSector hd positive caps Gamma tau L f0) s head +
        actualSignedCorrelation epsilon
          (actualErrorInitialSector hd positive caps Gamma tau timePositive L f0) s head := by
  filter_upwards [ae_actualOriginalCorrelationTail_eq hd positive caps Gamma tau timePositive L capPositive f0 s,
    ae_actualCorrelationSeries_summable hd positive caps Gamma tau timePositive L capPositive f0 finite s]
      with head equality converges
  unfold actualSignedCorrelation
  rw [← mul_add, ← converges.1.tsum_add converges.2]
  congr 1
  apply tsum_congr
  intro n
  rw [equality n, mul_add]

end
end Boltzmann.HardSphere.Section4ActualAE
