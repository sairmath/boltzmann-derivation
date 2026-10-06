module

public import Boltzmann.HardSphere.Section4ActualGrandCanonical

/-!
# The original positive correlations for the actual Chapter 4 construction

The sector densities are the literal ordered positive T transport of (1.7)
and the literal backward original flow, with its nonoverlap indicator.
Their correlations retain the epsilon power, 1/n! coefficients and tail
integrals of (1.11) and (4.17). The proved actual L1 bounds give finiteness
and identify their real values with the signed series on a retained-volume
conull set. In particular, the actual decomposition (3.14) uses these
positive correlations and the original signed error (4.18).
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

/-- The positive sector (4.14), starting from exactly (1.7). -/
def actualTruncatedPositiveSector (N : ℕ) : Configuration d N → ℝ≥0∞ :=
  actualTruncatedPositiveIteration hd positive caps Gamma tau L
    (initialSectorDensity epsilon f0)

/-- The positive original sector (1.10), using the actual backward flow
and the original nonoverlap indicator. -/
def actualOriginalPositiveSector (N : ℕ) : Configuration d N → ℝ≥0∞ :=
  (Boltzmann.nonoverlapSet d N epsilon).indicator (fun output =>
    initialSectorDensity epsilon f0
      (alexanderOriginalRealTimeFlow positive (-(((L : ℝ≥0) * tau : ℝ≥0) : ℝ)) output))

include finite in
/-- The same finite fibers identify the positive and real truncated
sectors pointwise, including the actual exceptional fallback. -/
theorem actualTruncatedPositiveSector_eq_ofReal (N : ℕ) :
    actualTruncatedPositiveSector hd positive caps Gamma tau L f0 N =
      fun output => ENNReal.ofReal
        (actualTruncatedInitialSector hd positive caps Gamma tau L f0 N output) := by
  have initial : initialSectorDensity epsilon f0 =
      fun point : Configuration d N => ENNReal.ofReal
        (initialSectorDensity epsilon f0 point).toReal := by
    funext point
    exact (ENNReal.ofReal_toReal
      (section4_initialSectorDensity_ne_top positive f0 finite point)).symm
  unfold actualTruncatedPositiveSector
  rw [initial]
  exact actualTruncatedPositiveIteration_eq_ofReal hd positive caps Gamma tau L _
    (fun _ => ENNReal.toReal_nonneg)

include finite in
/-- Original positive and real sectors use the same backward flow and
the same output carrier, so agree pointwise after `ofReal`. -/
theorem actualOriginalPositiveSector_eq_ofReal (N : ℕ) :
    actualOriginalPositiveSector positive tau L f0 N =
      fun output => ENNReal.ofReal (actualOriginalInitialSector positive tau L f0 N output) := by
  funext output
  by_cases allowed : output ∈ Boltzmann.nonoverlapSet d N epsilon
  · simp only [actualOriginalPositiveSector, actualOriginalInitialSector,
      alexanderOriginalAmbientFlowOperatorReal, Set.indicator_of_mem allowed]
    exact (ENNReal.ofReal_toReal
      (section4_initialSectorDensity_ne_top positive f0 finite _)).symm
  · simp only [actualOriginalPositiveSector, actualOriginalInitialSector,
      alexanderOriginalAmbientFlowOperatorReal, Set.indicator_of_notMem allowed,
      ENNReal.ofReal_zero]

/-- The literal positive correlation (4.17), with its original factorial
tail sum. The density is evaluated at total time L times tau. -/
def actualTruncatedPositiveCorrelation (s : ℕ) (head : Configuration d s) : ℝ≥0∞ :=
  correlationRescaling d epsilon s * ∑' n : ℕ, inverseFactorial n *
    ∫⁻ tail : Configuration d n,
      actualTruncatedPositiveSector hd positive caps Gamma tau L f0 (s + n)
        (appendConfiguration head tail)

/-- The literal original positive correlation (1.11), at total time
L times tau and with the original sector law (1.10). -/
def actualOriginalPositiveCorrelation (s : ℕ) (head : Configuration d s) : ℝ≥0∞ :=
  correlationRescaling d epsilon s * ∑' n : ℕ, inverseFactorial n *
    ∫⁻ tail : Configuration d n,
      actualOriginalPositiveSector positive tau L f0 (s + n)
        (appendConfiguration head tail)

private theorem positiveCorrelation_eq_ofReal {epsilon : ℝ} (positive : 0 < epsilon)
    (sector : ∀ N, Configuration d N → ℝ)
    (nonnegative : ∀ N point, 0 ≤ sector N point)
    (integrable : ∀ N, Integrable (sector N)) (s : ℕ)
    (converges : ∀ᵐ head : Configuration d s ∂volume,
      Summable fun n : ℕ => (inverseFactorial n).toReal *
        ∫ tail : Configuration d n, sector (s + n) (appendConfiguration head tail)) :
    (fun head : Configuration d s => correlationRescaling d epsilon s *
      ∑' n : ℕ, inverseFactorial n * ∫⁻ tail : Configuration d n,
        ENNReal.ofReal (sector (s + n) (appendConfiguration head tail))) =ᵐ[volume]
      fun head => ENNReal.ofReal (actualSignedCorrelation epsilon sector s head) := by
  have tails : ∀ᵐ head : Configuration d s ∂volume, ∀ n : ℕ,
      Integrable fun tail : Configuration d n => sector (s + n) (appendConfiguration head tail) := by
    rw [ae_all_iff]
    exact fun n => Statistical.Integrable.ae_integrable_tail_of_append (integrable (s + n))
  filter_upwards [tails, converges] with head tailIntegrable series
  have termNonnegative (n : ℕ) : 0 ≤ (inverseFactorial n).toReal *
      ∫ tail : Configuration d n, sector (s + n) (appendConfiguration head tail) :=
    mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun _ => nonnegative _ _))
  have same (n : ℕ) : inverseFactorial n *
      (∫⁻ tail : Configuration d n, ENNReal.ofReal (sector (s + n) (appendConfiguration head tail))) =
      ENNReal.ofReal ((inverseFactorial n).toReal *
        ∫ tail : Configuration d n, sector (s + n) (appendConfiguration head tail)) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (show inverseFactorial n ≠ ⊤ by
        simp [inverseFactorial, Nat.factorial_ne_zero]),
      ofReal_integral_eq_lintegral_ofReal (tailIntegrable n)
        (Filter.Eventually.of_forall (fun _ => nonnegative _ _))]
  rw [tsum_congr same, ← ENNReal.ofReal_tsum_of_nonneg termNonnegative series]
  unfold actualSignedCorrelation correlationRescaling
  rw [ENNReal.ofReal_mul (pow_nonneg positive.le _), ENNReal.ofReal_pow positive.le,
    Nat.mul_comm s (d - 1)]

private theorem original_nonnegative (N : ℕ) (point : Configuration d N) :
    0 ≤ actualOriginalInitialSector positive tau L f0 N point := by
  unfold actualOriginalInitialSector alexanderOriginalAmbientFlowOperatorReal
  exact Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) point

include hd in
private theorem original_integrable (N : ℕ) :
    Integrable (actualOriginalInitialSector positive tau L f0 N) := by
  have same := alexanderExtendedOriginalFlowOperatorReal_ae_eq hd positive ((L : ℝ≥0) * tau)
    (fun point : Configuration d N => (initialSectorDensity epsilon f0 point).toReal) (by
      intro point outside
      rw [supportedOnNonoverlap_initialSectorDensity epsilon f0 point outside, ENNReal.toReal_zero])
  exact (integrable_integral_alexanderExtendedInvariantFlowOperatorReal hd positive
    ((L : ℝ≥0) * tau) _ (section4_integrable_initialSectorDensity_toReal positive f0)).1.congr same

include timePositive capPositive finite in
/-- The original positive truncated correlation is the real signed
series converted by `ofReal` at almost every retained configuration. -/
theorem ae_actualTruncatedPositiveCorrelation_eq_ofReal (s : ℕ) :
    actualTruncatedPositiveCorrelation hd positive caps Gamma tau L f0 s =ᵐ[volume]
      fun head => ENNReal.ofReal (actualSignedCorrelation epsilon
        (actualTruncatedInitialSector hd positive caps Gamma tau L f0) s head) := by
  have nonnegative := fun N => actualTruncatedIteration_nonneg (N := N)
    hd positive caps Gamma tau L
    (fun point => (initialSectorDensity epsilon f0 point).toReal) (fun _ => ENNReal.toReal_nonneg)
  have integrable := fun N => (integrable_integral_actualTruncatedIteration (N := N)
    hd positive caps Gamma tau L capPositive _ (section4_integrable_initialSectorDensity_toReal positive f0)).1
  have converges := (ae_actualCorrelationSeries_summable hd positive caps Gamma tau timePositive L
    capPositive f0 finite s).mono (fun _ h => h.1)
  have same := positiveCorrelation_eq_ofReal positive
    (actualTruncatedInitialSector hd positive caps Gamma tau L f0) nonnegative integrable s converges
  filter_upwards [same] with head equality
  unfold actualTruncatedPositiveCorrelation
  simp_rw [actualTruncatedPositiveSector_eq_ofReal hd positive caps Gamma tau L f0 finite]
  exact equality

include hd caps Gamma timePositive capPositive finite in
/-- The literal original positive correlation is the real original
series converted by `ofReal` on the same kind of retained-volume conull set. -/
theorem ae_actualOriginalPositiveCorrelation_eq_ofReal (s : ℕ) :
    actualOriginalPositiveCorrelation positive tau L f0 s =ᵐ[volume]
      fun head => ENNReal.ofReal (actualSignedCorrelation epsilon
        (actualOriginalInitialSector positive tau L f0) s head) := by
  have converges : ∀ᵐ head : Configuration d s ∂volume,
      Summable fun n : ℕ => (inverseFactorial n).toReal *
        ∫ tail : Configuration d n,
          actualOriginalInitialSector positive tau L f0 (s + n) (appendConfiguration head tail) := by
    filter_upwards [ae_actualCorrelationSeries_summable hd positive caps Gamma tau timePositive L
      capPositive f0 finite s,
      ae_actualOriginalCorrelationTail_eq hd positive caps Gamma tau timePositive L capPositive f0 s]
        with head series equality
    apply (series.1.add series.2).congr
    intro n
    rw [equality n, mul_add]
  have same := positiveCorrelation_eq_ofReal positive
    (actualOriginalInitialSector positive tau L f0)
    (original_nonnegative positive tau L f0) (original_integrable hd positive tau L f0) s converges
  filter_upwards [same] with head equality
  unfold actualOriginalPositiveCorrelation
  simp_rw [actualOriginalPositiveSector_eq_ofReal positive tau L f0 finite]
  exact equality

include timePositive capPositive finite in
/-- The actual positive truncated correlation is finite almost everywhere;
its real value is exactly the proved absolutely convergent signed series. -/
theorem ae_actualTruncatedPositiveCorrelation_finite_toReal (s : ℕ) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualTruncatedPositiveCorrelation hd positive caps Gamma tau L f0 s head ≠ ⊤ ∧
      (actualTruncatedPositiveCorrelation hd positive caps Gamma tau L f0 s head).toReal =
        actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps Gamma tau L f0) s head := by
  filter_upwards [ae_actualTruncatedPositiveCorrelation_eq_ofReal hd positive caps Gamma tau
    timePositive L capPositive f0 finite s] with head same
  rw [same]
  refine ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ?_⟩
  exact mul_nonneg (pow_nonneg positive.le _) (tsum_nonneg (fun n =>
    mul_nonneg ENNReal.toReal_nonneg (integral_nonneg (fun _ =>
      actualTruncatedIteration_nonneg hd positive caps Gamma tau L _
        (fun _ => ENNReal.toReal_nonneg) _))))

include hd caps Gamma timePositive capPositive finite in
/-- The original positive correlation is finite almost everywhere and
has the real value of the actual original signed correlation. -/
theorem ae_actualOriginalPositiveCorrelation_finite_toReal (s : ℕ) :
    ∀ᵐ head : Configuration d s ∂volume,
      actualOriginalPositiveCorrelation positive tau L f0 s head ≠ ⊤ ∧
      (actualOriginalPositiveCorrelation positive tau L f0 s head).toReal =
        actualSignedCorrelation epsilon (actualOriginalInitialSector positive tau L f0) s head := by
  filter_upwards [ae_actualOriginalPositiveCorrelation_eq_ofReal hd positive caps Gamma tau
    timePositive L capPositive f0 finite s] with head same
  rw [same]
  refine ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ?_⟩
  exact mul_nonneg (pow_nonneg positive.le _) (tsum_nonneg (fun n =>
    mul_nonneg ENNReal.toReal_nonneg
      (integral_nonneg (fun _ => original_nonnegative positive tau L f0 (s + n) _))))

include capPositive finite in
/-- Original (3.14) with the literal positive correlations (1.11), (4.17)
and the signed error (4.18), all supplied by the actual Chapter 4 dynamics. -/
theorem ae_actual_positive_equation314 (s : ℕ) :
    (fun head => (actualOriginalPositiveCorrelation positive tau L f0 s head).toReal) =ᵐ[volume]
      fun head => (actualTruncatedPositiveCorrelation hd positive caps Gamma tau L f0 s head).toReal +
        actualSignedCorrelation epsilon
          (actualErrorInitialSector hd positive caps Gamma tau timePositive L f0) s head := by
  filter_upwards [ae_actualOriginalPositiveCorrelation_finite_toReal hd positive caps Gamma tau
    timePositive L capPositive f0 finite s,
    ae_actualTruncatedPositiveCorrelation_finite_toReal hd positive caps Gamma tau
      timePositive L capPositive f0 finite s,
    ae_actual_equation314 hd positive caps Gamma tau timePositive L capPositive f0 finite s]
    with head original truncated equality
  rw [original.2, truncated.2]
  exact equality

end
end Boltzmann.HardSphere.Section4ActualAE
