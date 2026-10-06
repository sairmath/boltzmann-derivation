module

public import Boltzmann.Estimates.BlueprintClassIntegralRateContract
public import Boltzmann.Estimates.Section6ActualCumulantIntegralSum
public import Boltzmann.Estimates.Section6ActualFirstErrorIntegralSum
public import Boltzmann.Estimates.Section6ActualFirstLayerErrorIntegralSum
public import Boltzmann.Estimates.Section6RegularDoubleSum
public import Boltzmann.Estimates.Section6ErrorDoubleSum
public import Boltzmann.Estimates.BlueprintUniformClassRateSums

/-!
# The actual Proposition 6.2 consumer of I1

The class multiplicities below are the already proved corrected counts.
Only the three actual I1 rates are open analytic premises. Their finite
profile suprema are bounded term by term on the SAME image, so the original
atom and logarithmic counting costs enter the constants before scalar
summation. No whole Q is identified across arbitrary quotient classes.
The uniform scalar adapter is the remaining prerequisite for a threshold
independent of the selected positive time.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BlueprintProposition62FromClassRates
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open Section6InitialGainCountingBounds BlueprintClassIntegralRateContract
open scoped ENNReal BigOperators
noncomputable section

/-- The existing counting exponent evaluated before epsilon is chosen,
using only the fixed dimension and layer count. -/
def fixedCountingLogExponent (d L : ℕ) : ℕ :=
  let rootLogPower := ((10 * d) ^ 2) ^ L
  let e := L + rootLogPower * (1 + 20 * d) + 2
  let b := e + L + 3
  (e + 1) * L + (b + 1) * (2 * L + 1) + (8 * e + rootLogPower + 6)

private theorem countingLogExponent_fixed (parameters : Proposition325Parameters)
    (d L : ℕ) (dimension : parameters.DimensionCompatible d) (sameL : parameters.L = L) :
    countingExponent parameters parameters.maximalLayerExponent =
      fixedCountingLogExponent d L := by
  change parameters.scaleDimension = d at dimension
  simp only [countingExponent, Proposition325Parameters.proposition104SizeExponent,
    Proposition325Parameters.layerSizeExponent, Proposition325Parameters.maximalLayerExponent]
  rw [dimension, sameL]
  rfl

/-- Both counting costs depend only on the fixed dimension/layer choices
and the analytic constants; the root-log exponent is a cap bound, not `s`. -/
def countedConstants (constants : ClassIntegralRateConstants)
    (parameters : Proposition325Parameters) : ClassIntegralRateConstants where
  C := (3125 * 2 ^ 33 : ℝ) * constants.C
  C_positive := mul_pos (by norm_num) constants.C_positive
  K := constants.K + (countingExponent parameters parameters.maximalLayerExponent : ℝ)
  K_nonnegative := add_nonneg constants.K_nonnegative (Nat.cast_nonneg _)
  C13 := constants.C13
  C13_positive := constants.C13_positive
  D := constants.D
  D_nonnegative := constants.D_nonnegative

private theorem regularClassRate_nonnegative
    (constants : ClassIntegralRateConstants) (d : ℕ) (epsilon tau : ℝ)
    (epsilonNonnegative : 0 ≤ epsilon) (tauNonnegative : 0 ≤ tau) (m rho : ℕ) :
    0 ≤ regularClassRate constants d epsilon tau m rho :=
  mul_nonneg
    (mul_nonneg (Real.rpow_nonneg epsilonNonnegative _)
      (pow_nonneg (mul_nonneg constants.C_positive.le (Real.rpow_nonneg tauNonnegative _)) _))
    (pow_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg epsilonNonnegative _)) _)

private theorem multiplicity_mul_regularRate
    (constants : ClassIntegralRateConstants) (parameters : Proposition325Parameters)
    (d : ℕ) (paymentWidth : ℝ) (positiveLog : 0 < |Real.log parameters.epsilon|) (m rho : ℕ) :
    ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ m *
      |Real.log parameters.epsilon| ^
        (countingExponent parameters parameters.maximalLayerExponent * rho)) *
      ENNReal.ofReal (regularClassRate constants d parameters.epsilon
        paymentWidth m rho) =
    ENNReal.ofReal (regularClassRate (countedConstants constants parameters) d
      parameters.epsilon paymentWidth m rho) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [regularClassRate, countedConstants,
    Real.rpow_add positiveLog, Real.rpow_natCast, mul_pow, pow_mul]
  ring

private theorem multiplicity_mul_errorRate
    (constants : ClassIntegralRateConstants) (parameters : Proposition325Parameters)
    (d : ℕ) (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth) (positiveLog : 0 < |Real.log parameters.epsilon|) (m rho s : ℕ) :
    ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ m *
      |Real.log parameters.epsilon| ^
        (countingExponent parameters parameters.maximalLayerExponent * rho)) *
      ENNReal.ofReal (errorClassRate constants d parameters.epsilon
        paymentWidth m rho s) =
    ENNReal.ofReal (errorClassRate (countedConstants constants parameters) d
      parameters.epsilon paymentWidth m rho s) := by
  simp only [errorClassRate]
  rw [ENNReal.ofReal_mul (regularClassRate_nonnegative constants d parameters.epsilon
    paymentWidth parameters.epsilon_positive.le widthNonnegative m rho),
    ← mul_assoc, multiplicity_mul_regularRate constants parameters d paymentWidth positiveLog,
    ← ENNReal.ofReal_mul (regularClassRate_nonnegative (countedConstants constants parameters)
      d parameters.epsilon paymentWidth parameters.epsilon_positive.le
      widthNonnegative m rho)]
  rfl

private theorem rootCard_logBound (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ)
    (cap : H.card ≤ parameters.A ell.1) :
    (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ parameters.maximalLayerExponent :=
  (Nat.cast_le.mpr (cap.trans (parameters.A_le_terminal_pow_maximalLayerExponent
    dimension (Finset.mem_Icc.mp ell.2).2))).trans
      (parameters.A_terminal_pow_cast_le_log_pow _)

section ActualRates
variable {parameters : Proposition325Parameters} {d : ℕ}
  (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (constants : ClassIntegralRateConstants)
  (ell : PositiveCumulantLayerIndex parameters.L)
  (convention : InitialLinkBoundaryConvention)
  (dimension : 1 ≤ parameters.scaleDimension)
  (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)

include dimension small

/-- The actual regular class-image integral sum, with both proved counting
costs absorbed into fixed constants and each true physical profile retained. -/
theorem regular_imageIntegralSum_le_countedClassRates
    (paymentWidth : ℝ)
    (rates : RegularImageClassIntegralRates hd two f0 finite constants ell convention paymentWidth)
    (H : Finset ℕ) (nonempty : H.Nonempty) (positiveH : ∀ label ∈ H, 1 ≤ label)
    (cap : H.card ≤ parameters.A ell.1) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    (∑ target : ↥(fullSourceTargetImage cap),
      ∫⁻ root : LabelConfiguration d H,
        fullSourceImageWholeGeometricMajorant cap hd parameters.epsilon_positive
          parameters.tau fA (fun _ _ _ => convention) target root) ≤
      ∑ profile ∈ Finset.univ.image (regularImageProfile cap),
        ENNReal.ofReal (regularClassRate (countedConstants constants parameters)
          d parameters.epsilon paymentWidth profile.1 profile.2) := by
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  have counted := regular_integralSum_le_counted_fiberSup cap hd fA
    (fun _ _ _ => convention) dimension small nonempty parameters.maximalLayerExponent
      (rootCard_logBound parameters dimension ell H cap)
  have positiveLog : 0 < |Real.log parameters.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  apply counted.trans
  apply Finset.sum_le_sum
  intro profile _
  have analytic : regularFiberIntegralSup cap hd fA (fun _ _ _ => convention) profile ≤
      ENNReal.ofReal (regularClassRate constants d parameters.epsilon
        paymentWidth profile.1 profile.2) := by
    apply Finset.sup_le
    intro target member
    have same := (Finset.mem_filter.mp member).2
    have rate := rates H nonempty positiveH cap target
    simpa only [same] using rate
  exact (mul_le_mul_right analytic _).trans_eq
    (multiplicity_mul_regularRate constants parameters d paymentWidth positiveLog profile.1 profile.2)

/-- The actual later exceptional image: the original `s` loss and attained
profile survive, without an extra gain count or a replacement regular Q. -/
theorem laterError_imageIntegralSum_le_countedClassRates
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (rates : LaterErrorImageClassIntegralRates hd two f0 finite constants ell convention paymentWidth)
    (later : 2 ≤ ell.1) (compatible : parameters.DimensionCompatible d)
    (s : ℕ) (positiveS : 1 ≤ s) (cap : s ≤ parameters.A ell.1) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    (∑ target : ↥(identitySourceTargetImage later hd compatible cap),
      ∫⁻ head : Configuration d s,
        errorSourceImageWholeGeometricMajorant later hd compatible cap
          parameters.epsilon_positive parameters.tau fA
            (fun _ _ _ => convention) target head) ≤
      ∑ profile ∈ Finset.univ.image (errorImageProfile later hd compatible cap),
        ENNReal.ofReal (errorClassRate (countedConstants constants parameters)
          d parameters.epsilon paymentWidth profile.1 profile.2 s) := by
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  have nonempty : (Finset.Icc 1 s).Nonempty := Finset.nonempty_Icc.mpr positiveS
  have card : (Finset.Icc 1 s).card = s := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
  have rootCap : (Finset.Icc 1 s).card ≤ parameters.A ell.1 := by rw [card]; exact cap
  have counted := error_integralSum_le_counted_fiberSup later hd compatible cap fA
    (fun _ _ _ => convention) dimension small nonempty parameters.maximalLayerExponent
      (rootCard_logBound parameters dimension ell (Finset.Icc 1 s) rootCap)
  have positiveLog : 0 < |Real.log parameters.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  apply counted.trans
  apply Finset.sum_le_sum
  intro profile _
  have analytic : errorFiberIntegralSup later hd compatible cap fA
      (fun _ _ _ => convention) profile ≤
      ENNReal.ofReal (errorClassRate constants d parameters.epsilon
        paymentWidth profile.1 profile.2 s) := by
    apply Finset.sup_le
    intro target member
    have same := (Finset.mem_filter.mp member).2
    have rate := rates later compatible s positiveS cap target
    simpa only [same] using rate
  exact (mul_le_mul_right analytic _).trans_eq
    (multiplicity_mul_errorRate constants parameters d paymentWidth widthNonnegative positiveLog profile.1 profile.2 s)

/-- The unchanged first-error target is counted only through the attained
full image, using its already proved empty-gain profile injection. -/
theorem firstError_imageIntegralSum_le_countedClassRates
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (rates : FirstErrorImageClassIntegralRates hd two f0 finite constants ell paymentWidth)
    (first : ell.1 = 1) (s : ℕ) (positiveS : 1 ≤ s) (cap : s ≤ parameters.A ell.1) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    (∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
      ∫⁻ head : Configuration d s,
        firstErrorTargetWholeMajorant first hd parameters.epsilon_positive
          parameters.tau fA cap target head) ≤
      ∑ profile ∈ Finset.univ.image (firstErrorAttainedProfile first cap),
        ENNReal.ofReal (errorClassRate (countedConstants constants parameters)
          d parameters.epsilon paymentWidth profile.1 profile.2 s) := by
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  have nonempty : (Finset.Icc 1 s).Nonempty := Finset.nonempty_Icc.mpr positiveS
  have card : (Finset.Icc 1 s).card = s := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
  have rootCap : (Finset.Icc 1 s).card ≤ parameters.A ell.1 := by rw [card]; exact cap
  have counted := firstError_integralSum_le_counted_attainedFiberSup first cap hd fA
    dimension small nonempty parameters.maximalLayerExponent
      (rootCard_logBound parameters dimension ell (Finset.Icc 1 s) rootCap)
  have positiveLog : 0 < |Real.log parameters.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  apply counted.trans
  apply Finset.sum_le_sum
  intro profile _
  have analytic : firstErrorAttainedFiberIntegralSup first cap hd fA profile ≤
      ENNReal.ofReal (errorClassRate constants d parameters.epsilon
        paymentWidth profile.1 profile.2 s) := by
    apply Finset.sup_le
    intro target member
    change (∫⁻ head : Configuration d s,
      firstErrorTargetWholeMajorant first hd parameters.epsilon_positive
        parameters.tau fA cap target.1 head) ≤
      ENNReal.ofReal (errorClassRate constants d parameters.epsilon
        paymentWidth profile.1 profile.2 s)
    have same := (Finset.mem_filter.mp member).2
    have rate := rates first s positiveS cap target
    simpa only [same] using rate
  exact (mul_le_mul_right analytic _).trans_eq
    (multiplicity_mul_errorRate constants parameters d paymentWidth widthNonnegative positiveLog profile.1 profile.2 s)

end ActualRates

/-- Conditional equation (6.3) on the actual admissible positive root
carriers. The original source producer and scalar sums choose their common
threshold before parameters, data, diameter and layer width. This does not
assert the all-label CommonProposition62 package. -/
theorem exists_pos_actualClassRates_imply_equation63_atPaymentWidth_fixedScales
    (d L : ℕ) (spatialBound : ℝ≥0∞) (hd : 2 ≤ d)
    (spatialFinite : spatialBound ≠ ⊤)
    (constants : ClassIntegralRateConstants) (tauMax C14 : ℝ)
    (tauMaxPositive : 0 < tauMax) (c14Positive : 0 < C14)
    (atomSmall : ((3125 * 2 ^ 33 : ℝ) * constants.C) * tauMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (hierarchy : 1 / C14 < 1 / (5 * constants.C13)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        (parameters.tau.1 : ℝ) ≤ tauMax →
        ∀ (paymentWidth : ℝ), 0 < paymentWidth → paymentWidth ≤ tauMax →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) spatialBound →
          ∀ (convention : InitialLinkBoundaryConvention)
            (ell : PositiveCumulantLayerIndex parameters.L),
            RegularImageClassIntegralRates hd two f0 finite constants ell convention paymentWidth →
            ∀ (H : Finset ℕ), H.Nonempty → (∀ label ∈ H, 1 ≤ label) →
              H.card ≤ parameters.A ell.1 →
              let actual := Section5ActualResidualFamilyIteration.actualConstructedLayerState
                parameters hd two (fun point => (f0 point).toReal)
                (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) ell.1
              (∫⁻ root : LabelConfiguration d H, ENNReal.ofReal |actual.2.coherent.value H root|) ≤
                ENNReal.ofReal (parameters.epsilon ^
                  (initialLinkUpsilon d / 3 + (H.card : ℝ) / C14)) := by
  obtain ⟨sourceThreshold, sourcePositive, source⟩ :=
    Section6ActualCumulantIntegralSum.exists_pos_actualLayerCoherent_lintegral_le_imageWholeIntegralSum_fixedScales
      d L spatialBound hd spatialFinite
  obtain ⟨sumThreshold, sumPositive, sumBound⟩ :=
    BlueprintUniformClassRateSums.exists_pos_uniform_regular_double_sum_le
      d ((3125 * 2 ^ 33 : ℝ) * constants.C) tauMax
      (constants.K + (fixedCountingLogExponent d L : ℝ)) constants.C13 C14
      (mul_nonneg (by norm_num) constants.C_positive.le)
      tauMaxPositive atomSmall c14Positive hierarchy
  refine ⟨min sourceThreshold sumThreshold, lt_min sourcePositive sumPositive, ?_⟩
  intro parameters compatible sameL small logSmall _physicalWidthBound paymentWidth paymentPositive paymentBound two f0 finite spatial
    convention ell rates H nonempty positiveH cap
  have dimension : 1 ≤ parameters.scaleDimension := by
    change parameters.scaleDimension = d at compatible
    omega
  have paper := source parameters compatible sameL (small.trans (min_le_left _ _))
    two f0 finite spatial convention ell H positiveH cap
  have grouped := regular_imageIntegralSum_le_countedClassRates hd two f0 finite
    constants ell convention dimension logSmall paymentWidth rates H nonempty positiveH cap
  have roots : ∀ profile ∈ Finset.univ.image (regularImageProfile cap), H.card ≤ profile.2 := by
    intro profile member
    obtain ⟨target, _, same⟩ := Finset.mem_image.mp member
    rw [← same]
    exact regularImageProfile_rootCard_le cap target
  have scalar := sumBound parameters.epsilon parameters.epsilon_positive
    (small.trans (min_le_right _ _)) paymentWidth
    paymentPositive paymentBound H.card
    (Finset.univ.image (regularImageProfile cap)) roots
  have sameCount := countingLogExponent_fixed parameters d L compatible sameL
  exact paper.trans (grouped.trans (by
    simpa only [regularClassRate, countedConstants, sameCount] using scalar))


theorem exists_pos_actualClassRates_imply_equation63_fixedScales
    (d L : ℕ) (spatialBound : ℝ≥0∞) (hd : 2 ≤ d)
    (spatialFinite : spatialBound ≠ ⊤)
    (constants : ClassIntegralRateConstants) (tauMax C14 : ℝ)
    (tauMaxPositive : 0 < tauMax) (c14Positive : 0 < C14)
    (atomSmall : ((3125 * 2 ^ 33 : ℝ) * constants.C) * tauMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (hierarchy : 1 / C14 < 1 / (5 * constants.C13)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        (parameters.tau.1 : ℝ) ≤ tauMax →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) spatialBound →
          ∀ (convention : InitialLinkBoundaryConvention)
            (ell : PositiveCumulantLayerIndex parameters.L),
            RegularImageClassIntegralRates hd two f0 finite constants ell convention →
            ∀ (H : Finset ℕ), H.Nonempty → (∀ label ∈ H, 1 ≤ label) →
              H.card ≤ parameters.A ell.1 →
              let actual := Section5ActualResidualFamilyIteration.actualConstructedLayerState
                parameters hd two (fun point => (f0 point).toReal)
                (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) ell.1
              (∫⁻ root : LabelConfiguration d H, ENNReal.ofReal |actual.2.coherent.value H root|) ≤
                ENNReal.ofReal (parameters.epsilon ^
                  (initialLinkUpsilon d / 3 + (H.card : ℝ) / C14)) := by
  obtain ⟨epsilon0, positive, bound⟩ :=
    exists_pos_actualClassRates_imply_equation63_atPaymentWidth_fixedScales
      d L spatialBound hd spatialFinite constants tauMax C14 tauMaxPositive c14Positive
      atomSmall hierarchy
  refine ⟨epsilon0, positive, ?_⟩
  intro parameters compatible sameL small logSmall widthBound
  exact bound parameters compatible sameL small logSmall widthBound
    (parameters.tau.1 : ℝ) (by exact_mod_cast parameters.tau.2) widthBound

/-- Conditional equation (6.4) for the SAME actual first-error family at
every positive layer, with a threshold uniform over all smaller widths.
Both attained source families supply the exact `Lambda <= m + 1` support. -/
theorem exists_pos_actualClassRates_imply_equation64_atPaymentWidth_fixedScales
    (d L : ℕ) (spatialBound : ℝ≥0∞) (hd : 2 ≤ d)
    (spatialFinite : spatialBound ≠ ⊤)
    (constants : ClassIntegralRateConstants) (tauMax : ℝ)
    (tauMaxPositive : 0 < tauMax) (tauMaxSmall : tauMax < 1)
    (atomSmall : ((3125 * 2 ^ 33 : ℝ) * constants.C) * tauMax ^ (1 / 180 : ℝ) ≤ 1 / 2) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        (parameters.tau.1 : ℝ) ≤ tauMax →
        ∀ (paymentWidth : ℝ), 0 < paymentWidth → paymentWidth ≤ tauMax →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) spatialBound →
          ∀ (convention : InitialLinkBoundaryConvention)
            (ell : PositiveCumulantLayerIndex parameters.L),
            LaterErrorImageClassIntegralRates hd two f0 finite constants ell convention paymentWidth →
            FirstErrorImageClassIntegralRates hd two f0 finite constants ell paymentWidth →
            ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A ell.1 →
              (∫⁻ head : Configuration d s,
                ENNReal.ofReal |Section5ActualConstructedErrorFamily.actualConstructedFirstErrorFamily
                  parameters hd two f0 ell.1 s head|) ≤
                ENNReal.ofReal (paymentWidth ^ ((parameters.Lambda ell.1 : ℝ) / 10)) := by
  obtain ⟨sourceThreshold, sourcePositive, source⟩ :=
    Section6ActualFirstErrorIntegralSum.exists_pos_actualConstructedFirstErrorFamily_later_lintegral_le_imageWholeIntegralSum_fixedScales
      d L spatialBound hd spatialFinite
  obtain ⟨sumThreshold, sumPositive, sumBound⟩ :=
    BlueprintUniformClassRateSums.exists_pos_uniform_error_double_sum_le
      d ((3125 * 2 ^ 33 : ℝ) * constants.C) tauMax
      (constants.K + (fixedCountingLogExponent d L : ℝ)) constants.D constants.C13
      (mul_nonneg (by norm_num) constants.C_positive.le)
      tauMaxPositive tauMaxSmall constants.C13_positive atomSmall
  refine ⟨min sourceThreshold sumThreshold, lt_min sourcePositive sumPositive, ?_⟩
  intro parameters compatible sameL small logSmall _physicalWidthBound paymentWidth paymentPositive paymentBound two f0 finite spatial
    convention ell laterRates firstRates s positiveS cap
  have dimension : 1 ≤ parameters.scaleDimension := by
    change parameters.scaleDimension = d at compatible
    omega
  have sameCount := countingLogExponent_fixed parameters d L compatible sameL
  by_cases first : ell.1 = 1
  · have paper := Section6ActualFirstLayerErrorIntegralSum.actualConstructedFirstErrorFamily_first_lintegral_le_originalTargetIntegralSum
      parameters hd two f0 finite ell first s cap
    have grouped := firstError_imageIntegralSum_le_countedClassRates hd two f0 finite
      constants ell dimension logSmall paymentWidth
      paymentPositive.le firstRates first s positiveS cap
    have supported : ∀ profile ∈ Finset.univ.image (firstErrorAttainedProfile first cap),
        parameters.Lambda ell.1 ≤ profile.1 + 1 := by
      intro profile member
      obtain ⟨target, _, same⟩ := Finset.mem_image.mp member
      rw [← same]
      exact firstErrorAttainedProfile_clusterCap_le_atoms_add_one first cap target
    have scalar := sumBound parameters dimension (small.trans (min_le_right _ _))
      paymentWidth paymentPositive paymentBound ell s
      (Finset.univ.image (firstErrorAttainedProfile first cap)) cap supported
    exact paper.trans (grouped.trans (by
      simpa only [errorClassRate, regularClassRate, countedConstants, sameCount] using scalar))
  · have later : 2 ≤ ell.1 := by have := (Finset.mem_Icc.mp ell.2).1; omega
    have paper := source parameters compatible sameL (small.trans (min_le_left _ _))
      two f0 finite spatial convention ell later s cap
    have grouped := laterError_imageIntegralSum_le_countedClassRates hd two f0 finite
      constants ell convention dimension logSmall paymentWidth
      paymentPositive.le laterRates later compatible s positiveS cap
    have supported : ∀ profile ∈ Finset.univ.image (errorImageProfile later hd compatible cap),
        parameters.Lambda ell.1 ≤ profile.1 + 1 := by
      intro profile member
      obtain ⟨target, _, same⟩ := Finset.mem_image.mp member
      rw [← same]
      exact Section6ActualErrorAtomLowerBound.errorImageProfile_clusterCap_le_atoms_add_one
        later hd compatible cap target
    have scalar := sumBound parameters dimension (small.trans (min_le_right _ _))
      paymentWidth paymentPositive paymentBound ell s
      (Finset.univ.image (errorImageProfile later hd compatible cap)) cap supported
    exact paper.trans (grouped.trans (by
      simpa only [errorClassRate, regularClassRate, countedConstants, sameCount] using scalar))

/-- Conditional equation (6.4) for the SAME actual first-error family at
every positive layer, with a threshold uniform over all smaller widths.
Both attained source families supply the exact `Lambda <= m + 1` support. -/
theorem exists_pos_actualClassRates_imply_equation64_fixedScales
    (d L : ℕ) (spatialBound : ℝ≥0∞) (hd : 2 ≤ d)
    (spatialFinite : spatialBound ≠ ⊤)
    (constants : ClassIntegralRateConstants) (tauMax : ℝ)
    (tauMaxPositive : 0 < tauMax) (tauMaxSmall : tauMax < 1)
    (atomSmall : ((3125 * 2 ^ 33 : ℝ) * constants.C) * tauMax ^ (1 / 180 : ℝ) ≤ 1 / 2) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        (parameters.tau.1 : ℝ) ≤ tauMax →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) spatialBound →
          ∀ (convention : InitialLinkBoundaryConvention)
            (ell : PositiveCumulantLayerIndex parameters.L),
            LaterErrorImageClassIntegralRates hd two f0 finite constants ell convention →
            FirstErrorImageClassIntegralRates hd two f0 finite constants ell →
            ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A ell.1 →
              (∫⁻ head : Configuration d s,
                ENNReal.ofReal |Section5ActualConstructedErrorFamily.actualConstructedFirstErrorFamily
                  parameters hd two f0 ell.1 s head|) ≤
                ENNReal.ofReal ((parameters.tau.1 : ℝ) ^ ((parameters.Lambda ell.1 : ℝ) / 10)) := by
  obtain ⟨epsilon0, positive, bound⟩ :=
    exists_pos_actualClassRates_imply_equation64_atPaymentWidth_fixedScales
      d L spatialBound hd spatialFinite constants tauMax tauMaxPositive tauMaxSmall atomSmall
  refine ⟨epsilon0, positive, ?_⟩
  intro parameters compatible sameL small logSmall widthBound
  exact bound parameters compatible sameL small logSmall widthBound
    (parameters.tau.1 : ℝ) (by exact_mod_cast parameters.tau.2) widthBound

end
end Boltzmann.Estimates.BlueprintProposition62FromClassRates
