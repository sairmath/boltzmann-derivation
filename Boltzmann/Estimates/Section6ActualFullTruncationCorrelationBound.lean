module

public import Boltzmann.Estimates.Section6ActualFullTruncationBadMass
public import Boltzmann.Statistical.ConfigurationAppendTonelli
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The original actual truncation correlation controlled by physical bad mass

Keep the literal signed correlation, epsilon^(s*(d-1)), every inverse tail
factorial, and every positive error layer. The unconditional extended-norm
triangle inequality and the existing append Tonelli law transport the
proved actual sector bound to the original correlation L1 norm. Original
sector integrability is proved from the same initial law and dynamics.
No summability of the bad masses or numerical molecular rate is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFullTruncationCorrelationBound
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.HardSphere.Section15 Section6ActualFullTruncationBadMass
open scoped NNReal ENNReal BigOperators
noncomputable section

private theorem inverseFactorial_finite (n : ℕ) : inverseFactorial n ≠ ⊤ := by
  simp [inverseFactorial, Nat.factorial_ne_zero]

private theorem signedCorrelation_lintegral_le_sectorNorms
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (sector : ∀ N, Configuration d N → ℝ)
    (integrable : ∀ N, Integrable (sector N)) (s : ℕ) :
    (∫⁻ head : Configuration d s,
      ENNReal.ofReal |actualSignedCorrelation epsilon sector s head|) ≤
      ENNReal.ofReal (epsilon ^ (s * (d - 1))) *
        ∑' n : ℕ, inverseFactorial n * ∫⁻ whole : Configuration d (s + n), ‖sector (s + n) whole‖ₑ := by
  haveI : SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _
  haveI : ∀ n, SigmaFinite (volume : Measure (Configuration d n)) :=
    fun n => Measure.pi.sigmaFinite _
  let tailNorm (n : ℕ) (head : Configuration d s) : ℝ≥0∞ :=
    ∫⁻ tail : Configuration d n, ‖sector (s + n) (appendConfiguration head tail)‖ₑ
  have tailMeasurable (n : ℕ) : AEMeasurable (tailNorm n) volume := by
    let chart := configurationAppendMeasurableEquiv d s n
    have pulled : AEMeasurable
        (fun point : Configuration d s × Configuration d n => ‖sector (s + n) (chart point)‖ₑ)
        ((volume : Measure (Configuration d s)).prod volume) :=
      (integrable (s + n)).aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
        (measurePreserving_configurationAppendMeasurableEquiv d s n).quasiMeasurePreserving
    apply pulled.lintegral_prod_right'.congr
    filter_upwards [] with head
    exact lintegral_congr (fun tail => by
      change ‖sector (s + n) (configurationAppendMeasurableEquiv d s n (head, tail))‖ₑ =
        ‖sector (s + n) (appendConfiguration head tail)‖ₑ
      rw [configurationAppendMeasurableEquiv_apply])
  have pointwise (head : Configuration d s) :
      ENNReal.ofReal |actualSignedCorrelation epsilon sector s head| ≤
        ENNReal.ofReal (epsilon ^ (s * (d - 1))) *
          ∑' n : ℕ, inverseFactorial n * tailNorm n head := by
    rw [actualSignedCorrelation, ← Real.enorm_eq_ofReal_abs, enorm_mul,
      Real.enorm_eq_ofReal (pow_nonneg positive.le _)]
    apply mul_le_mul' le_rfl
    apply enorm_tsum_le_tsum_enorm.trans
    apply ENNReal.tsum_le_tsum
    intro n
    rw [enorm_mul, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (inverseFactorial_finite n)]
    exact mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm _)
  calc
    _ ≤ ∫⁻ head : Configuration d s,
        ENNReal.ofReal (epsilon ^ (s * (d - 1))) *
          ∑' n : ℕ, inverseFactorial n * tailNorm n head := lintegral_mono pointwise
    _ = ENNReal.ofReal (epsilon ^ (s * (d - 1))) *
        ∑' n : ℕ, inverseFactorial n * ∫⁻ head : Configuration d s, tailNorm n head := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_tsum (fun n => (tailMeasurable n).const_mul (inverseFactorial n))]
      congr 1
      apply tsum_congr
      intro n
      exact lintegral_const_mul' _ _ (inverseFactorial_finite n)
    _ = _ := by
      congr 1
      apply tsum_congr
      intro n
      change inverseFactorial n *
        (∫⁻ head : Configuration d s, ∫⁻ tail : Configuration d n,
          ‖sector (s + n) (appendConfiguration head tail)‖ₑ) =
        inverseFactorial n * ∫⁻ whole : Configuration d (s + n), ‖sector (s + n) whole‖ₑ
      rw [← lintegral_enorm_eq_lintegral_tail (integrable (s + n)).aestronglyMeasurable]

/-- The SAME original actual signed truncation correlation is controlled
by the physical bad-history masses of its actual prior ordered densities.
The original epsilon scale, factorial weights, and all positive layers
are retained; bad-mass summability and a small rate are not premises. -/
theorem actualErrorCorrelation_lintegral_le_physicalBadMass
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ layer, 1 ≤ layer → layer ≤ parameters.L → 2 ≤ parameters.Lambda layer)
    (f0 : OneParticleProbabilityDensity d) (s : ℕ) :
    (∫⁻ head : Configuration d s,
      ENNReal.ofReal |actualSignedCorrelation parameters.epsilon
        (actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
          parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0) s head|) ≤
      2 * ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        ∑' n : ℕ, inverseFactorial n *
          ∑ i : Fin parameters.L,
            ∫⁻ initial : Configuration d (s + n) in
              section15PhysicalBadWordSource parameters.epsilon_positive
                (section15PhysicalSectorLabels (s + n)) (parameters.Lambda (i.1 + 1))
                parameters.Gamma (parameters.tau.1 : ℝ),
              ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive
                parameters.Lambda parameters.Gamma parameters.tau.1 i.1 f0 (s + n) initial| := by
  let sector := actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
    parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0
  let previous (N : ℕ) (i : Fin parameters.L) :=
    actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
      parameters.Gamma parameters.tau.1 i.1 f0 N
  let bad (N : ℕ) (i : Fin parameters.L) : Set (Configuration d N) :=
    section15PhysicalBadWordSource parameters.epsilon_positive (section15PhysicalSectorLabels N)
      (parameters.Lambda (i.1 + 1)) parameters.Gamma (parameters.tau.1 : ℝ)
  let row (N : ℕ) : ℝ≥0∞ :=
    ∑ i : Fin parameters.L, ∫⁻ initial : Configuration d N in bad N i,
      ENNReal.ofReal |previous N i initial|
  have capPositive : ∀ layer, 1 ≤ layer → layer ≤ parameters.L →
      1 ≤ parameters.Lambda layer := by
    intro layer lower upper
    exact (by omega : 1 ≤ 2).trans (two layer lower upper)
  have initialL1 (N : ℕ) :
      Integrable (fun point : Configuration d N => (initialSectorDensity parameters.epsilon f0 point).toReal) :=
    section4_integrable_initialSectorDensity_toReal parameters.epsilon_positive f0
  have sectorL1 (N : ℕ) : Integrable (sector N) :=
    (integrable_integral_actualIteratedErrorSector hd parameters.epsilon_positive parameters.Lambda
      parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L capPositive
      (fun point : Configuration d N => (initialSectorDensity parameters.epsilon f0 point).toReal)
      (initialL1 N)).1
  have previousL1 (N : ℕ) (i : Fin parameters.L) : Integrable (previous N i) :=
    (integrable_integral_actualTruncatedIteration hd parameters.epsilon_positive parameters.Lambda
      parameters.Gamma parameters.tau.1 i.1
      (fun layer lower upper => capPositive layer lower (upper.trans i.isLt.le))
      (fun point : Configuration d N => (initialSectorDensity parameters.epsilon f0 point).toReal)
      (initialL1 N)).1
  have sectorBound (N : ℕ) : (∫⁻ output : Configuration d N, ‖sector N output‖ₑ) ≤ 2 * row N := by
    calc
      _ = ENNReal.ofReal (∫ output : Configuration d N, |sector N output|) := by
        simpa only [Real.norm_eq_abs] using
          (ofReal_integral_norm_eq_lintegral_enorm (sectorL1 N)).symm
      _ ≤ ENNReal.ofReal (2 * ∑ i : Fin parameters.L,
          ∫ initial in bad N i, |previous N i initial|) :=
        ENNReal.ofReal_le_ofReal
          (actualErrorInitialSector_integral_abs_le_physicalBadMass parameters hd two f0 N)
      _ = 2 * row N := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (fun _ => abs_nonneg _))]
        norm_num only [ENNReal.ofReal_ofNat]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact ofReal_integral_eq_lintegral_ofReal (previousL1 N i).abs.integrableOn
          (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
  have correlation := signedCorrelation_lintegral_le_sectorNorms
    parameters.epsilon_positive sector sectorL1 s
  apply correlation.trans
  calc
    _ ≤ ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        ∑' n : ℕ, inverseFactorial n * (2 * row (s + n)) := by
      apply mul_le_mul' le_rfl
      exact ENNReal.tsum_le_tsum (fun n => mul_le_mul' le_rfl (sectorBound (s + n)))
    _ = ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        ∑' n : ℕ, 2 * (inverseFactorial n * row (s + n)) := by
      congr 1
      exact tsum_congr (fun _ => by ac_rfl)
    _ = _ := by
      rw [ENNReal.tsum_mul_left]
      change ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        (2 * ∑' n : ℕ, inverseFactorial n * row (s + n)) =
        2 * ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
          ∑' n : ℕ, inverseFactorial n * row (s + n)
      ac_rfl

end
end Boltzmann.Estimates.Section6ActualFullTruncationCorrelationBound
