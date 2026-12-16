module

public import Boltzmann.Estimates.Section92ActualCandidateLeafSum

/-!
# Theorem 1 from the per-candidate (9.81) leaf sum (positive-root rooted rates)

Locked arXiv:2408.07818v3: (9.52)–(9.53) and the proof of Proposition 6.2
(printed pp. 85 and 90), the Theorem 1 assembly of printed p. 62.

The frozen scaled head `UniformActualImageCandidateRateProducerScaled`
quantifies its rooted per-candidate rates over every root set, including
the empty one (`H = ∅`, resp. `s = 0`), where the paper's (9.53) has no
content (`|H| = s_ℓ ≥ 1`, "Since ρ > 0", p. 90).  The class-rate consumers
`RegularImageClassIntegralRates`, `LaterErrorImageClassIntegralRates` and
`FirstErrorImageClassIntegralRates` only read nonempty roots.  This module
shows that the positive-root head
`UniformActualImageCandidateRateProducerScaledPositive` suffices for the
published Theorem 1 assembly:

* the three family glues of `BlueprintActualImageCandidateRootedRates`,
  word for word, with the rooted rate applied only at the nonempty roots
  the class-rate contract introduces;
* the rooted D1 packaging and the covered P6.2 composition at the same
  constants and thresholds;
* the Theorem 1 assembly of `BlueprintActualCoveredTheoremOneFromScaledProducers`
  with the positive-root scaled head in place of the frozen one, the scale
  selection and every other producer unchanged;
* `theoremOneClassicalExplicitRateStatement_of_candidateLeafSumProducers`:
  Theorem 1 from the per-candidate leaf-sum producer of
  `Section92ActualCandidateLeafSum` and the two other named producers.

The original modules are unchanged; this module is additive.  Nonclaims:
none of the three named inputs (the leaf-sum producer, the covered through
producer and the P6.3 producer) is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualCoveredTheoremOneFromCandidateLeafSum

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.Kinetic Boltzmann.Estimates
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Boltzmann.Molecule.Section10
open Prop97ActualSourceFamilyQualification BlueprintClassIntegralRateContract
open BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.BlueprintEarlierLayerClassRateStandingBoundContract
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open Boltzmann.Estimates.BlueprintActualImageCandidateRootedRates
open Boltzmann.Estimates.BlueprintProposition62FromClassRates
open Boltzmann.Estimates.Section92ActualCandidateLeafSum
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromScaledProducers
open scoped ENNReal NNReal BigOperators

noncomputable section

variable {parameters : Proposition325Parameters} {d : ℕ}
  (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (constants : ClassIntegralRateConstants)
  (ell : PositiveCumulantLayerIndex parameters.L)
  (convention : InitialLinkBoundaryConvention)

section PositiveRootScalarAbsorption

-- copy of the private `regularClassRate_nonnegative` in BlueprintActualImageCandidateRootedRates
private theorem regularClassRate_nonnegative
    (constants : ClassIntegralRateConstants) (d : ℕ) {epsilon : ℝ}
    (epsilonNonnegative : 0 ≤ epsilon) (paymentWidth : ℝ)
    (widthNonnegative : 0 ≤ paymentWidth) (m rho : ℕ) :
    0 ≤ regularClassRate constants d epsilon paymentWidth m rho :=
  mul_nonneg
    (mul_nonneg (Real.rpow_nonneg epsilonNonnegative _)
      (pow_nonneg (mul_nonneg constants.C_positive.le
        (Real.rpow_nonneg widthNonnegative _)) _))
    (pow_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg epsilonNonnegative _)) _)

-- copy of the private `errorClassRate_nonnegative` in BlueprintActualImageCandidateRootedRates
private theorem errorClassRate_nonnegative
    (constants : ClassIntegralRateConstants) (d : ℕ) {epsilon : ℝ}
    (epsilonNonnegative : 0 ≤ epsilon) (paymentWidth : ℝ)
    (widthNonnegative : 0 ≤ paymentWidth) (m rho s : ℕ) :
    0 ≤ errorClassRate constants d epsilon paymentWidth m rho s :=
  mul_nonneg
    (regularClassRate_nonnegative constants d epsilonNonnegative paymentWidth
      widthNonnegative m rho)
    (Real.rpow_nonneg epsilonNonnegative _)

-- copy of the private `logCount_mul_regularClassRate` in BlueprintActualImageCandidateRootedRates
private theorem logCount_mul_regularClassRate
    (constants : ClassIntegralRateConstants) (d : ℕ) {epsilon : ℝ}
    (logPositive : 0 < |Real.log epsilon|) (paymentWidth : ℝ)
    (e : ℝ) (eNonnegative : 0 ≤ e) (m rho : ℕ) :
    |Real.log epsilon| ^ (e * (rho : ℝ)) *
        regularClassRate constants d epsilon paymentWidth m rho =
      regularClassRate (candidateCountAbsorbedConstants constants e eNonnegative) d
        epsilon paymentWidth m rho := by
  have logNonnegative : 0 ≤ |Real.log epsilon| := logPositive.le
  have key : |Real.log epsilon| ^ (e * (rho : ℝ)) *
        (|Real.log epsilon| ^ constants.K * epsilon ^ (1 / (5 * constants.C13))) ^ rho =
      (|Real.log epsilon| ^ (constants.K + e) * epsilon ^ (1 / (5 * constants.C13))) ^ rho := by
    rw [mul_pow, mul_pow,
      ← Real.rpow_natCast (|Real.log epsilon| ^ constants.K) rho,
      ← Real.rpow_natCast (|Real.log epsilon| ^ (constants.K + e)) rho,
      ← Real.rpow_mul logNonnegative constants.K (rho : ℝ),
      ← Real.rpow_mul logNonnegative (constants.K + e) (rho : ℝ),
      ← mul_assoc, ← Real.rpow_add logPositive,
      show e * (rho : ℝ) + constants.K * (rho : ℝ) = (constants.K + e) * (rho : ℝ) by ring]
  calc |Real.log epsilon| ^ (e * (rho : ℝ)) *
        regularClassRate constants d epsilon paymentWidth m rho
      = epsilon ^ (2 * initialLinkUpsilon d / 5) *
          (constants.C * paymentWidth ^ (1 / 9 : ℝ)) ^ m *
          (|Real.log epsilon| ^ (e * (rho : ℝ)) *
            (|Real.log epsilon| ^ constants.K * epsilon ^ (1 / (5 * constants.C13))) ^ rho) := by
        unfold regularClassRate
        ring
    _ = epsilon ^ (2 * initialLinkUpsilon d / 5) *
          (constants.C * paymentWidth ^ (1 / 9 : ℝ)) ^ m *
          (|Real.log epsilon| ^ (constants.K + e) * epsilon ^ (1 / (5 * constants.C13))) ^ rho := by
        rw [key]
    _ = regularClassRate (candidateCountAbsorbedConstants constants e eNonnegative) d
          epsilon paymentWidth m rho := by
        rfl

-- copy of the private `logCount_mul_errorClassRate` in BlueprintActualImageCandidateRootedRates
private theorem logCount_mul_errorClassRate
    (constants : ClassIntegralRateConstants) (d : ℕ) {epsilon : ℝ}
    (logPositive : 0 < |Real.log epsilon|) (paymentWidth : ℝ)
    (e : ℝ) (eNonnegative : 0 ≤ e) (m rho s : ℕ) :
    |Real.log epsilon| ^ (e * (rho : ℝ)) *
        errorClassRate constants d epsilon paymentWidth m rho s =
      errorClassRate (candidateCountAbsorbedConstants constants e eNonnegative) d
        epsilon paymentWidth m rho s := by
  show |Real.log epsilon| ^ (e * (rho : ℝ)) * (regularClassRate constants d epsilon paymentWidth
      m rho * epsilon ^ (-constants.D * (s : ℝ))) = _
  rw [← mul_assoc,
    logCount_mul_regularClassRate constants d logPositive paymentWidth e eNonnegative m rho]
  rfl

-- copy of the private `proposition104SizeExponent_fixed` in BlueprintActualImageCandidateRootedRates
private theorem proposition104SizeExponent_fixed (parameters : Proposition325Parameters)
    {d L : ℕ} (compatible : parameters.DimensionCompatible d) (sameL : parameters.L = L) :
    parameters.proposition104SizeExponent = fixedProposition104SizeExponent d L := by
  have sameDimension : parameters.scaleDimension = d := compatible
  unfold Proposition325Parameters.proposition104SizeExponent
    Proposition325Parameters.layerSizeExponent Proposition325Parameters.maximalLayerExponent
    fixedProposition104SizeExponent
  rw [sameDimension, sameL]

end PositiveRootScalarAbsorption

section PositiveRootFamilyAssemblies

/-- The regular I1 assembly from the positive-root rooted per-candidate
rate: `regularImageClassIntegralRates_of_rootedCandidateRate` with the
rooted rate applied at the nonempty root set the contract introduces. -/
theorem regularImageClassIntegralRates_of_rootedPositiveCandidateRate
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (sameScales : parameters.scaleDimension = d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ 1)
    (smallThreshold : parameters.epsilon ≤ actualRegularSupportThreshold d parameters.L)
    (candidateRate : RegularImageCandidateRateRootedPositive hd two f0 finite constants ell
      convention paymentWidth) :
    RegularImageClassIntegralRates hd two f0 finite
      (candidateCountedConstants parameters constants) ell convention paymentWidth := by
  intro H nonempty _positiveH cap target
  have dimension : 1 ≤ parameters.scaleDimension := by
    rw [sameScales]
    omega
  have supportSmall : ∀ (H : Finset ℕ) (cap : H.card ≤ parameters.A ell.1)
      (target : ↥(fullSourceTargetImage cap)),
      InitialLinkSupportSmall d parameters.epsilon
        (initialLinkLabelSet (fullSourceImageRepresentative cap target).1.molecule).card :=
    fun H cap target =>
      initialLinkSupportSmall_of_actualRegularRepresentative sameScales rfl hd logSmall
        smallThreshold ell _ (fullSourceImageRepresentative cap target).2.1
  have logPositive : 0 < |Real.log parameters.epsilon| := by
    have gammaNonnegative := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have rateNonnegative : 0 ≤ regularClassRate constants d parameters.epsilon paymentWidth
      (regularImageProfile cap target).1 (regularImageProfile cap target).2 :=
    regularClassRate_nonnegative constants d parameters.epsilon_positive.le paymentWidth
      widthNonnegative _ _
  have ingress :=
    Prop97ActualRegularImagePlusIngress.actualRegularImageWhole_lintegral_le_fullPLUS
      cap hd two f0 finite convention target
  apply ingress.trans
  rcases actualRegularImage_zero_or_candidatesQualified cap hd two f0 finite convention target
    with zero | qualified
  · rw [zero, mul_zero]
    exact zero_le
  · have normalized :
        actualRegularImageFullPLUS cap hd two f0 finite convention target ≤
          ∑ candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule,
            candidateOriginalPlusIntegral
              (originalSchedule (fullSourceImageRepresentative cap target).1)
              (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
              ((actualRegularImageCandidateInput cap hd two f0 finite convention target
                candidate).originalPlusQ) :=
      Section92QualifiedRegularNormalization.original_plus_gain_lintegral_le_typed_candidate_sum
        parameters ell (fullSourceImageRepresentative cap target).1
        (fullSourceImageRepresentative cap target).2.1 (fun _ => convention)
        (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
        (originalSchedule (fullSourceImageRepresentative cap target).1)
        small (supportSmall H cap target)
    have sumBound :
        ENNReal.ofReal (parameters.epsilon ^ (H.card * (d - 1))) *
          (∑ candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule,
            candidateOriginalPlusIntegral
              (originalSchedule (fullSourceImageRepresentative cap target).1)
              (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
              ((actualRegularImageCandidateInput cap hd two f0 finite convention target
                candidate).originalPlusQ)) ≤
          ENNReal.ofReal (regularClassRate (candidateCountedConstants parameters constants) d
            parameters.epsilon paymentWidth
            (regularImageProfile cap target).1 (regularImageProfile cap target).2) := by
      calc ENNReal.ofReal (parameters.epsilon ^ (H.card * (d - 1))) *
            (∑ candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule,
              candidateOriginalPlusIntegral
                (originalSchedule (fullSourceImageRepresentative cap target).1)
                (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
                ((actualRegularImageCandidateInput cap hd two f0 finite convention target
                  candidate).originalPlusQ))
          = ∑ candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule,
              ENNReal.ofReal (parameters.epsilon ^ (H.card * (d - 1))) *
                candidateOriginalPlusIntegral
                  (originalSchedule (fullSourceImageRepresentative cap target).1)
                  (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
                  ((actualRegularImageCandidateInput cap hd two f0 finite convention target
                    candidate).originalPlusQ) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ _candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule,
              ENNReal.ofReal (regularClassRate constants d parameters.epsilon paymentWidth
                (regularImageProfile cap target).1 (regularImageProfile cap target).2) :=
          Finset.sum_le_sum (fun candidate _ => candidateRate H nonempty cap target candidate
            (qualified candidate))
        _ = (Fintype.card (Candidate (fullSourceImageRepresentative cap target).1.molecule) :
              ℝ≥0∞) *
              ENNReal.ofReal (regularClassRate constants d parameters.epsilon paymentWidth
                (regularImageProfile cap target).1 (regularImageProfile cap target).2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ENNReal.ofReal
              ((Fintype.card (Candidate (fullSourceImageRepresentative cap target).1.molecule) :
                  ℝ) *
                regularClassRate constants d parameters.epsilon paymentWidth
                  (regularImageProfile cap target).1 (regularImageProfile cap target).2) := by
          rw [ENNReal.ofReal_mul' rateNonnegative, ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (|Real.log parameters.epsilon| ^
                (2 * (parameters.proposition104SizeExponent : ℝ) *
                  ((regularImageProfile cap target).2 : ℝ)) *
                regularClassRate constants d parameters.epsilon paymentWidth
                  (regularImageProfile cap target).1 (regularImageProfile cap target).2) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right
            (Section92NormalizedRegularReadback.actual_regular_candidate_card_le_log_correctedRho
              parameters dimension logSmall ell (fullSourceImageRepresentative cap target).1
              (fullSourceImageRepresentative cap target).2.1)
            rateNonnegative
        _ = ENNReal.ofReal (regularClassRate (candidateCountedConstants parameters constants) d
              parameters.epsilon paymentWidth
              (regularImageProfile cap target).1 (regularImageProfile cap target).2) :=
          congrArg ENNReal.ofReal
            (logCount_mul_regularClassRate constants d logPositive paymentWidth _ _ _ _)
    exact (mul_le_mul_right normalized _).trans sumBound

/-- The later-error I1 assembly from the positive-root rooted per-candidate
rate, retaining the original `s` root loss. -/
theorem laterErrorImageClassIntegralRates_of_rootedPositiveCandidateRate
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (sameScales : parameters.scaleDimension = d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ 1)
    (smallThreshold : parameters.epsilon ≤ actualBoundedErrorSupportThreshold d parameters.L)
    (candidateRate : LaterErrorImageCandidateRateRootedPositive hd two f0 finite constants ell
      convention paymentWidth) :
    LaterErrorImageClassIntegralRates hd two f0 finite
      (candidateCountedConstants parameters constants) ell convention paymentWidth := by
  intro later compatible s positiveS rootCap target
  have dimension : 1 ≤ parameters.scaleDimension := by
    rw [sameScales]
    omega
  have supportSmall : ∀ (later : 2 ≤ ell.1) (compatible : parameters.DimensionCompatible d)
      (s : ℕ) (rootCap : s ≤ parameters.A ell.1)
      (target : ↥(identitySourceTargetImage later hd compatible rootCap)),
      InitialLinkSupportSmall d parameters.epsilon
        (initialLinkLabelSet
          (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule).card :=
    fun later _compatible s rootCap target =>
      initialLinkSupportSmall_of_actualBoundedErrorRepresentative sameScales rfl hd logSmall
        smallThreshold ell (errorSourceImageRepresentative later hd _compatible rootCap target).1
        (errorSourceImageRepresentative later hd _compatible rootCap target).2.1
  have logPositive : 0 < |Real.log parameters.epsilon| := by
    have gammaNonnegative := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have rateNonnegative : 0 ≤ errorClassRate constants d parameters.epsilon paymentWidth
      (errorImageProfile later hd compatible rootCap target).1
      (errorImageProfile later hd compatible rootCap target).2 s :=
    errorClassRate_nonnegative constants d parameters.epsilon_positive.le paymentWidth
      widthNonnegative _ _ _
  have ingress := Section6ActualFirstErrorSource.actualFirstError_imageWhole_lintegral_le_fullPLUS
    later hd compatible rootCap
    (actualMeasurableLayerApproximation parameters hd two f0 finite) convention target
  rw [← actualErrorImageOriginalPlusMass_eq_fullPLUS later hd compatible rootCap two f0 finite
    convention target] at ingress
  apply ingress.trans
  rcases actualErrorImage_zero_or_qualifiedMembers later hd compatible rootCap two f0 finite
    convention target with zero | ⟨_sourceQualified, candidateQualified⟩
  · rw [zero, mul_zero]
    exact zero_le
  · have normalized :
        actualErrorImageOriginalPlusMass later hd compatible rootCap two f0 finite convention
          target ≤
          ∑ candidate : Candidate
            (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule,
            candidateOriginalPlusIntegral
              (originalSchedule
                (errorSourceImageRepresentative later hd compatible rootCap target).1)
              (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention
                target)
              ((laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
                target candidate).originalPlusQ) :=
      Section92QualifiedNormalizedErrorSource.original_plus_gain_lintegral_le_typed_candidate_sum
        (errorSourceImageRepresentative later hd compatible rootCap target).1
        (errorSourceImageRepresentative later hd compatible rootCap target).2.1.1.1
        (errorSourceImageRepresentative later hd compatible rootCap target).2.1.1.2.2.2.2.2.2.1.2
        (fun _ => convention)
        (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention
          target)
        (originalSchedule (errorSourceImageRepresentative later hd compatible rootCap target).1)
        parameters.epsilon_positive small (supportSmall later compatible s rootCap target)
    have sumBound :
        ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
          (∑ candidate : Candidate
            (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule,
            candidateOriginalPlusIntegral
              (originalSchedule
                (errorSourceImageRepresentative later hd compatible rootCap target).1)
              (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention
                target)
              ((laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
                target candidate).originalPlusQ)) ≤
          ENNReal.ofReal (errorClassRate (candidateCountedConstants parameters constants) d
            parameters.epsilon paymentWidth
            (errorImageProfile later hd compatible rootCap target).1
            (errorImageProfile later hd compatible rootCap target).2 s) := by
      calc ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
            (∑ candidate : Candidate
              (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule,
              candidateOriginalPlusIntegral
                (originalSchedule
                  (errorSourceImageRepresentative later hd compatible rootCap target).1)
                (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite
                  convention target)
                ((laterErrorImageCandidateInput hd two f0 finite convention later compatible
                  rootCap target candidate).originalPlusQ))
          = ∑ candidate : Candidate
              (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule,
              ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
                candidateOriginalPlusIntegral
                  (originalSchedule
                    (errorSourceImageRepresentative later hd compatible rootCap target).1)
                  (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite
                    convention target)
                  ((laterErrorImageCandidateInput hd two f0 finite convention later compatible
                    rootCap target candidate).originalPlusQ) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ _candidate : Candidate
              (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule,
              ENNReal.ofReal (errorClassRate constants d parameters.epsilon paymentWidth
                (errorImageProfile later hd compatible rootCap target).1
                (errorImageProfile later hd compatible rootCap target).2 s) :=
          Finset.sum_le_sum (fun candidate _ => candidateRate later compatible s positiveS
            rootCap target candidate (candidateQualified candidate))
        _ = (Fintype.card (Candidate
              (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule) :
                ℝ≥0∞) *
              ENNReal.ofReal (errorClassRate constants d parameters.epsilon paymentWidth
                (errorImageProfile later hd compatible rootCap target).1
                (errorImageProfile later hd compatible rootCap target).2 s) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ENNReal.ofReal
              ((Fintype.card (Candidate
                (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule) :
                  ℝ) *
                errorClassRate constants d parameters.epsilon paymentWidth
                  (errorImageProfile later hd compatible rootCap target).1
                  (errorImageProfile later hd compatible rootCap target).2 s) := by
          rw [ENNReal.ofReal_mul' rateNonnegative, ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (|Real.log parameters.epsilon| ^
                (2 * (parameters.proposition104SizeExponent : ℝ) *
                  ((errorImageProfile later hd compatible rootCap target).2 : ℝ)) *
                errorClassRate constants d parameters.epsilon paymentWidth
                  (errorImageProfile later hd compatible rootCap target).1
                  (errorImageProfile later hd compatible rootCap target).2 s) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right
            (actual_boundedError_candidate_card_le_log_correctedRho
              parameters dimension logSmall ell
              (errorSourceImageRepresentative later hd compatible rootCap target).1
              (errorSourceImageRepresentative later hd compatible rootCap target).2.1)
            rateNonnegative
        _ = ENNReal.ofReal (errorClassRate (candidateCountedConstants parameters constants) d
              parameters.epsilon paymentWidth
              (errorImageProfile later hd compatible rootCap target).1
              (errorImageProfile later hd compatible rootCap target).2 s) :=
          congrArg ENNReal.ofReal
            (logCount_mul_errorClassRate constants d logPositive paymentWidth _ _ _ _ _)
    exact (mul_le_mul_right normalized _).trans sumBound

/-- The attained first-error I1 assembly from the positive-root rooted
per-candidate rate, with the original empty gain and `s` root loss. -/
theorem firstErrorImageClassIntegralRates_of_rootedPositiveCandidateRate
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (sameScales : parameters.scaleDimension = d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ 1)
    (smallThreshold : parameters.epsilon ≤ actualBoundedErrorSupportThreshold d parameters.L)
    (candidateRate : FirstErrorImageCandidateRateRootedPositive hd two f0 finite constants ell
      paymentWidth) :
    FirstErrorImageClassIntegralRates hd two f0 finite
      (candidateCountedConstants parameters constants) ell paymentWidth := by
  intro first s positiveS rootCap target
  have dimension : 1 ≤ parameters.scaleDimension := by
    rw [sameScales]
    omega
  have supportSmall : ∀ (first : ell.1 = 1) (s : ℕ) (rootCap : s ≤ parameters.A ell.1)
      (target : ↥(firstErrorAttainedTargetImage first rootCap)),
      InitialLinkSupportSmall d parameters.epsilon
        (initialLinkLabelSet
          (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule).card :=
    fun first s rootCap target =>
      initialLinkSupportSmall_of_actualBoundedErrorRepresentative sameScales rfl hd logSmall
        smallThreshold ell (actualFirstErrorAttainedRepresentative first rootCap target).1
        (actualFirstErrorAttainedRepresentative first rootCap target).2.1
  have logPositive : 0 < |Real.log parameters.epsilon| := by
    have gammaNonnegative := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have rateNonnegative : 0 ≤ errorClassRate constants d parameters.epsilon paymentWidth
      (firstErrorAttainedProfile first rootCap target).1
      (firstErrorAttainedProfile first rootCap target).2 s :=
    errorClassRate_nonnegative constants d parameters.epsilon_positive.le paymentWidth
      widthNonnegative _ _ _
  have ingress :=
    Prop97ActualFirstErrorImagePlusIngress.actualFirstErrorAttainedWhole_lintegral_le_fullPLUS
      first rootCap hd two f0 finite target
  apply ingress.trans
  rcases actualFirstErrorAttained_zero_or_qualifiedMembers first rootCap hd two f0 finite
    InitialLinkBoundaryConvention.near target with zero | ⟨_sourceQualified, candidateQualified⟩
  · rw [zero, mul_zero]
    exact zero_le
  · have normalized :
        actualFirstErrorAttainedOriginalPlusMass first rootCap hd two f0 finite
          InitialLinkBoundaryConvention.near target ≤
          ∑ candidate : Candidate
            (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule,
            candidateOriginalPlusIntegral
              (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
              (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
                InitialLinkBoundaryConvention.near target)
              ((firstErrorImageCandidateInput hd two f0 finite first rootCap target
                candidate).originalPlusQ) :=
      Section92QualifiedNormalizedErrorSource.original_plus_gain_lintegral_le_typed_candidate_sum
        (actualFirstErrorAttainedRepresentative first rootCap target).1
        (actualFirstErrorAttainedRepresentative first rootCap target).2.1.1.1
        (actualFirstErrorAttainedRepresentative first rootCap target).2.1.1.2.2.2.2.2.2.1.2
        (fun _ => InitialLinkBoundaryConvention.near)
        (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
          InitialLinkBoundaryConvention.near target)
        (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
        parameters.epsilon_positive small (supportSmall first s rootCap target)
    have sumBound :
        ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
          (∑ candidate : Candidate
            (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule,
            candidateOriginalPlusIntegral
              (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
              (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
                InitialLinkBoundaryConvention.near target)
              ((firstErrorImageCandidateInput hd two f0 finite first rootCap target
                candidate).originalPlusQ)) ≤
          ENNReal.ofReal (errorClassRate (candidateCountedConstants parameters constants) d
            parameters.epsilon paymentWidth
            (firstErrorAttainedProfile first rootCap target).1
            (firstErrorAttainedProfile first rootCap target).2 s) := by
      calc ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
            (∑ candidate : Candidate
              (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule,
              candidateOriginalPlusIntegral
                (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
                (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
                  InitialLinkBoundaryConvention.near target)
                ((firstErrorImageCandidateInput hd two f0 finite first rootCap target
                  candidate).originalPlusQ))
          = ∑ candidate : Candidate
              (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule,
              ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
                candidateOriginalPlusIntegral
                  (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
                  (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
                    InitialLinkBoundaryConvention.near target)
                  ((firstErrorImageCandidateInput hd two f0 finite first rootCap target
                    candidate).originalPlusQ) := by
            rw [Finset.mul_sum]
        _ ≤ ∑ _candidate : Candidate
              (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule,
              ENNReal.ofReal (errorClassRate constants d parameters.epsilon paymentWidth
                (firstErrorAttainedProfile first rootCap target).1
                (firstErrorAttainedProfile first rootCap target).2 s) :=
          Finset.sum_le_sum (fun candidate _ => candidateRate first s positiveS rootCap target
            candidate (candidateQualified candidate))
        _ = (Fintype.card (Candidate
              (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule) : ℝ≥0∞) *
              ENNReal.ofReal (errorClassRate constants d parameters.epsilon paymentWidth
                (firstErrorAttainedProfile first rootCap target).1
                (firstErrorAttainedProfile first rootCap target).2 s) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ENNReal.ofReal
              ((Fintype.card (Candidate
                (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule) : ℝ) *
                errorClassRate constants d parameters.epsilon paymentWidth
                  (firstErrorAttainedProfile first rootCap target).1
                  (firstErrorAttainedProfile first rootCap target).2 s) := by
          rw [ENNReal.ofReal_mul' rateNonnegative, ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (|Real.log parameters.epsilon| ^
                (2 * (parameters.proposition104SizeExponent : ℝ) *
                  ((firstErrorAttainedProfile first rootCap target).2 : ℝ)) *
                errorClassRate constants d parameters.epsilon paymentWidth
                  (firstErrorAttainedProfile first rootCap target).1
                  (firstErrorAttainedProfile first rootCap target).2 s) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right
            (actual_boundedError_candidate_card_le_log_correctedRho
              parameters dimension logSmall ell
              (actualFirstErrorAttainedRepresentative first rootCap target).1
              (actualFirstErrorAttainedRepresentative first rootCap target).2.1)
            rateNonnegative
        _ = ENNReal.ofReal (errorClassRate (candidateCountedConstants parameters constants) d
              parameters.epsilon paymentWidth
              (firstErrorAttainedProfile first rootCap target).1
              (firstErrorAttainedProfile first rootCap target).2 s) :=
          congrArg ENNReal.ofReal
            (logCount_mul_errorClassRate constants d logPositive paymentWidth _ _ _ _ _)
    exact (mul_le_mul_right normalized _).trans sumBound

/-- The three actual image rates from the three positive-root rooted
per-candidate rates: the I1 contract at the candidate-counted constants. -/
theorem actualImageClassIntegralRates_of_rootedPositiveCandidateRates
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (sameScales : parameters.scaleDimension = d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ 1)
    (regularSmallThreshold : parameters.epsilon ≤ actualRegularSupportThreshold d parameters.L)
    (errorSmallThreshold : parameters.epsilon ≤ actualBoundedErrorSupportThreshold d parameters.L)
    (regularRate : RegularImageCandidateRateRootedPositive hd two f0 finite constants ell
      convention paymentWidth)
    (laterErrorRate : LaterErrorImageCandidateRateRootedPositive hd two f0 finite constants ell
      convention paymentWidth)
    (firstErrorRate : FirstErrorImageCandidateRateRootedPositive hd two f0 finite constants ell
      paymentWidth) :
    ActualImageClassIntegralRates hd two f0 finite
      (candidateCountedConstants parameters constants) ell convention paymentWidth where
  regular := regularImageClassIntegralRates_of_rootedPositiveCandidateRate hd two f0 finite
    constants ell convention paymentWidth widthNonnegative sameScales logSmall small
    regularSmallThreshold regularRate
  laterError := laterErrorImageClassIntegralRates_of_rootedPositiveCandidateRate hd two f0 finite
    constants ell convention paymentWidth widthNonnegative sameScales logSmall small
    errorSmallThreshold laterErrorRate
  firstError := firstErrorImageClassIntegralRates_of_rootedPositiveCandidateRate hd two f0 finite
    constants ell paymentWidth widthNonnegative sameScales logSmall small errorSmallThreshold
    firstErrorRate

end PositiveRootFamilyAssemblies

section PositiveRootUniformPackaging

/-- The positive-root rooted uniform packaging to the D1 producer, at the
same fixed candidate-counted constants and threshold as
`earlierLayerActualCoveredClassRateStandingBoundProducer_of_rootedUniformProducer`. -/
theorem earlierLayerActualCoveredClassRateStandingBoundProducer_of_rootedPositiveUniformProducer
    (d L Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ)
    (constants : ClassIntegralRateConstants)
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (rateEpsilon0 : ℝ)
    (producer : UniformActualImageCandidateRateProducerRootedPositive d L Gamma hd T beta A B0
      constants paymentWidth rateEpsilon0) :
    EarlierLayerActualCoveredClassRateStandingBoundProducer d L Gamma hd T beta A B0
      (fixedCandidateCountedConstants d L constants) paymentWidth
      (min rateEpsilon0 (min 1 (min (actualRegularSupportThreshold d L)
        (actualBoundedErrorSupportThreshold d L)))) := by
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    regularity solution maxwellian standing convention ell coveredBefore
  have sameDimension : parameters.scaleDimension = d := compatible
  have smallOne : parameters.epsilon ≤ 1 :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallRegular : parameters.epsilon ≤ actualRegularSupportThreshold d L :=
    (small.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have smallError : parameters.epsilon ≤ actualBoundedErrorSupportThreshold d L :=
    (small.trans (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have smallRate : parameters.epsilon ≤ rateEpsilon0 := small.trans (min_le_left _ _)
  obtain ⟨regularRate, laterErrorRate, firstErrorRate⟩ :=
    producer parameters compatible sameL sameGamma smallRate logSmall widthBound gridBound
      two f0 finite q regularity solution maxwellian standing convention ell coveredBefore
  unfold fixedCandidateCountedConstants
  simp only [← proposition104SizeExponent_fixed parameters compatible sameL]
  exact actualImageClassIntegralRates_of_rootedPositiveCandidateRates hd two f0 finite constants
    ell convention paymentWidth widthNonnegative sameDimension logSmall smallOne
    (sameL.symm ▸ smallRegular) (sameL.symm ▸ smallError)
    regularRate laterErrorRate firstErrorRate

end PositiveRootUniformPackaging

section Assembly

/-- **The covered P6.2 composition from the positive-root rooted uniform
producer**: identical to
`exists_pos_blueprintActualCoveredProposition62_atPaymentWidth_of_rootedUniformCandidateRateProducer`,
with the positive-root D1 packaging. -/
theorem exists_pos_blueprintActualCoveredProposition62_atPaymentWidth_of_rootedPositiveUniformCandidateRateProducer
    (d L Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ)
    (constants : ClassIntegralRateConstants) (tauMax C14 : ℝ)
    (tauMaxPositive : 0 < tauMax) (tauMaxSmall : tauMax < 1) (c14Positive : 0 < C14)
    (atomSmall63 : ((3125 * 2 ^ 33 : ℝ) * constants.C) * tauMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (atomSmall64 : ((3125 * 2 ^ 33 : ℝ) * constants.C) * tauMax ^ (1 / 180 : ℝ) ≤ 1 / 2)
    (hierarchy : 1 / C14 < 1 / (5 * constants.C13))
    (paymentWidth : ℝ) (paymentPositive : 0 < paymentWidth)
    (paymentBound : paymentWidth ≤ tauMax)
    (rateEpsilon0 : ℝ) (ratePositive : 0 < rateEpsilon0)
    (nonnegativeT : 0 ≤ T)
    (positiveBeta : 0 < beta)
    (producer : UniformActualImageCandidateRateProducerRootedPositive d L Gamma hd T beta A B0
      constants paymentWidth rateEpsilon0) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        (parameters.tau.1 : ℝ) ≤ paymentWidth → nativeGridTime parameters parameters.L ≤ T →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
          (q : TimeDependentDensity d),
          Boltzmann.Statistical.TheoremOneClassicalInitialRegularity beta B0 f0 →
          FiniteIntervalClassicalBoltzmannSolution T f0 q →
          Boltzmann.Main.maxwellianEssSupBound beta A q T →
          (∀ t ∈ paperSolutionTimeInterval T,
            BolNormBounded beta (q t)
              (Boltzmann.Main.theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L),
            ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
            BlueprintActualEquation63 parameters hd two f0 finite C14 ell ∧
              BlueprintActualEquation64 parameters hd two f0 ell
                (⟨⟨paymentWidth, paymentPositive.le⟩, paymentPositive⟩ : PositiveLayerWidth) := by
  obtain ⟨eps63, pos63, bound63⟩ :=
    exists_pos_actualClassRates_imply_equation63_atPaymentWidth_fixedScales
      d L (ENNReal.ofReal A * gaussianMass (2 * beta) d) hd
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (gaussianMass_ne_top (by linarith : 0 < 2 * beta) d))
      (fixedCandidateCountedConstants d L constants) tauMax C14 tauMaxPositive c14Positive
      atomSmall63 hierarchy
  obtain ⟨eps64, pos64, bound64⟩ :=
    exists_pos_actualClassRates_imply_equation64_atPaymentWidth_fixedScales
      d L (ENNReal.ofReal A * gaussianMass (2 * beta) d) hd
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (gaussianMass_ne_top (by linarith : 0 < 2 * beta) d))
      (fixedCandidateCountedConstants d L constants) tauMax tauMaxPositive tauMaxSmall atomSmall64
  have d1 := earlierLayerActualCoveredClassRateStandingBoundProducer_of_rootedPositiveUniformProducer
    d L Gamma hd T beta A B0 constants paymentWidth paymentPositive.le rateEpsilon0 producer
  refine ⟨min (min rateEpsilon0 (min 1 (min (actualRegularSupportThreshold d L)
      (actualBoundedErrorSupportThreshold d L)))) (min eps63 eps64),
    lt_min (lt_min ratePositive (lt_min (by norm_num)
      (lt_min (actualRegularSupportThreshold_pos d L)
        (actualBoundedErrorSupportThreshold_pos d L)))) (lt_min pos63 pos64), ?_⟩
  intro parameters compatible sameL sameGamma small logSmall widthBound gridBound two f0 finite q
    regularity solution maxwellian standing ell coveredBefore
  have smallD1 : parameters.epsilon ≤ min rateEpsilon0 (min 1
      (min (actualRegularSupportThreshold d L) (actualBoundedErrorSupportThreshold d L))) :=
    small.trans (min_le_left _ _)
  have small63 : parameters.epsilon ≤ eps63 :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have small64 : parameters.epsilon ≤ eps64 :=
    (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  have spatial : AESpatialDensityBound (fun point => f0 point)
      (ENNReal.ofReal A * gaussianMass (2 * beta) d) :=
    Boltzmann.Main.aeSpatialDensityBound_initial_of_finiteIntervalClassicalSolution_maxwellianEssSupBound
      nonnegativeT f0 solution maxwellian
  have rates := d1 parameters compatible sameL sameGamma smallD1 logSmall widthBound gridBound
    two f0 finite q regularity solution maxwellian standing InitialLinkBoundaryConvention.near ell
    coveredBefore
  refine ⟨?_, ?_⟩
  · exact bound63 parameters compatible sameL small63 logSmall (widthBound.trans paymentBound)
      paymentWidth paymentPositive paymentBound two f0 finite spatial
      InitialLinkBoundaryConvention.near ell rates.regular
  · exact bound64 parameters compatible sameL small64 logSmall (widthBound.trans paymentBound)
      paymentWidth paymentPositive paymentBound two f0 finite spatial
      InitialLinkBoundaryConvention.near ell
      rates.laterError rates.firstError

/-- **Theorem 1 from the positive-root scaled I1 producer and the two named
producers**: `theoremOneClassicalExplicitRateStatement_of_scaledProducers`
with the positive-root scaled head; the scale selection (constant from the
datum, payment width against it, layer count from the coverage, `C14` from
the class-rate constant) and every other producer are unchanged. -/
theorem theoremOneClassicalExplicitRateStatement_of_positiveScaledProducers
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (scaled : UniformActualImageCandidateRateProducerScaledPositive d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    TheoremOneClassicalExplicitRateStatement d := by
  apply blueprintActualCoveredTheoremOneClassicalExplicitRate_of_contract
  intro _hd T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0
  obtain ⟨C, positiveC, perL⟩ :=
    scaled T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0
  obtain ⟨L0, hL0, epsilon0fn, hposfn, throughProducer⟩ :=
    coveredThrough T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0
  -- The payment width: small against the datum's constant (paper p. 62).
  set M : ℝ := max C 1
  have positiveM : (0 : ℝ) < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC_le_M : C ≤ M := le_max_left _ _
  set widthReal : ℝ := (2 * 3125 * 2 ^ 33 * M) ^ (-(180 : ℝ)) with hwidthEq
  have baseOne : (1 : ℝ) < 2 * 3125 * 2 ^ 33 * M := by
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2 * 3125 * 2 ^ 33 * 1)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  have widthPositive : 0 < widthReal :=
    hwidthEq ▸ Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * 3125 * 2 ^ 33 * M) _
  have widthSmall : widthReal < 1 := by
    have h180 : (1 : ℝ) < (2 * 3125 * 2 ^ 33 * M) ^ (180 : ℝ) :=
      Real.one_lt_rpow baseOne (by norm_num)
    rw [hwidthEq, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * 3125 * 2 ^ 33 * M)]
    exact inv_lt_one_of_one_lt₀ h180
  set L : ℕ := max (⌈T / widthReal⌉₊ + 1) L0 with _hL
  have positiveLayers : 1 ≤ L := le_trans hL0 (le_max_right _ _)
  obtain ⟨classRates, hclassC, perWidth⟩ := perL L positiveLayers
  have key : widthReal ^ (1 / 180 : ℝ) = (2 * 3125 * 2 ^ 33 * M)⁻¹ := by
    rw [hwidthEq, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * 3125 * 2 ^ 33 * M),
      show (-(180 : ℝ)) * (1 / 180 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have atomSmall64 : ((3125 * 2 ^ 33 : ℝ) * classRates.C) * widthReal ^ (1 / 180 : ℝ) ≤
      1 / 2 := by
    rw [hclassC, key]
    have hBpos : (0 : ℝ) < 2 * 3125 * 2 ^ 33 * M := by positivity
    have hCM : (3125 * 2 ^ 33 : ℝ) * C ≤ (3125 * 2 ^ 33 : ℝ) * M :=
      mul_le_mul_of_nonneg_left hC_le_M (by norm_num)
    calc ((3125 * 2 ^ 33 : ℝ) * C) * (2 * 3125 * 2 ^ 33 * M)⁻¹
        = ((3125 * 2 ^ 33 : ℝ) * C) / (2 * 3125 * 2 ^ 33 * M) := by rw [div_eq_mul_inv]
      _ ≤ ((3125 * 2 ^ 33 : ℝ) * M) / (2 * 3125 * 2 ^ 33 * M) :=
          div_le_div_of_nonneg_right hCM hBpos.le
      _ = 1 / 2 := by field_simp
  have atomSmall63 : ((3125 * 2 ^ 33 : ℝ) * classRates.C) * widthReal ^ (1 / 9 : ℝ) ≤
      1 / 2 := by
    have mono : widthReal ^ (1 / 9 : ℝ) ≤ widthReal ^ (1 / 180 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_ge widthPositive widthSmall.le
      norm_num
    calc ((3125 * 2 ^ 33 : ℝ) * classRates.C) * widthReal ^ (1 / 9 : ℝ)
        ≤ ((3125 * 2 ^ 33 : ℝ) * classRates.C) * widthReal ^ (1 / 180 : ℝ) :=
          mul_le_mul_of_nonneg_left mono
            (mul_nonneg (by norm_num) classRates.C_positive.le)
      _ ≤ 1 / 2 := atomSmall64
  set C14 : ℝ := 5 * classRates.C13 + 1 with hC14eq
  have positiveC14 : 0 < C14 := by
    rw [hC14eq]
    linarith [classRates.C13_positive]
  have hierarchy : 1 / C14 < 1 / (5 * classRates.C13) := by
    rw [hC14eq]
    exact one_div_lt_one_div_of_lt (by linarith [classRates.C13_positive])
      (by linarith [classRates.C13_positive])
  let tauMax : PositiveLayerWidth := ⟨⟨widthReal, widthPositive.le⟩, widthPositive⟩
  have tauMaxSmall : (tauMax.1 : ℝ) < 1 := widthSmall
  let scales : BlueprintTheoremOneScales :=
    { L := L, L_positive := positiveLayers
      Gamma := Gamma, Gamma_positive := positiveGamma
      C14 := C14, C14_positive := positiveC14
      tauMax := tauMax, tauMax_lt_one := tauMaxSmall
      classRates := classRates }
  obtain ⟨epsilonZero, positiveZero, zeroRate⟩ :=
    exists_pos_initialSeriesZeroTimeCorrelationBound_of_finiteIntervalClassicalSolution_maxwellianEssSupBound
      d beta A hd positiveBeta
  obtain ⟨epsilonProducers, positiveProducers, producers⟩ :=
    BlueprintActualTerminalProducerConstruction.exists_pos_blueprintActualCoveredTerminalProducers_fixedPaymentWidth
      d L Gamma tauMax beta A C14 hd positiveLayers tauMaxSmall positiveBeta nonnegativeA
      positiveC14
  obtain ⟨epsilonCtx, positiveCtx, ctxOf⟩ :=
    BlueprintActualTerminalContext.exists_pos_ofFixedScales d scales hd
  obtain ⟨rateEpsilon0, ratePositive, d2⟩ := perWidth widthReal widthPositive widthSmall
  obtain ⟨eps62, pos62, p62⟩ :=
    exists_pos_blueprintActualCoveredProposition62_atPaymentWidth_of_rootedPositiveUniformCandidateRateProducer
      d L Gamma hd T beta A B0 classRates widthReal C14 widthPositive widthSmall positiveC14
      atomSmall63 atomSmall64 hierarchy
      widthReal widthPositive le_rfl rateEpsilon0 ratePositive nonnegativeT positiveBeta d2
  obtain ⟨epsilon63, positive63, p63⟩ :=
    proposition63 T beta A B0 nonnegativeT positiveBeta nonnegativeA _nonnegativeB0 L
      positiveLayers
  refine ⟨scales,
    min epsilonZero (min epsilonProducers (min epsilonCtx
      (min (epsilon0fn ⟨L, le_max_right _ _⟩) (min eps62 (min epsilon63 (Real.exp (-(Gamma + 2)))))))),
    lt_min positiveZero (lt_min positiveProducers (lt_min positiveCtx
      (lt_min (hposfn _) (lt_min pos62 (lt_min positive63 (Real.exp_pos _)))))), ?_⟩
  intro f0 f initial solution maxwellian epsilon positive small
  have smallZero : epsilon ≤ epsilonZero := small.trans (min_le_left _ _)
  have smallProducers : epsilon ≤ epsilonProducers :=
    (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallCtx : epsilon ≤ epsilonCtx :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have small61 : epsilon ≤ epsilon0fn ⟨L, le_max_right _ _⟩ :=
    (((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have small62 : epsilon ≤ eps62 :=
    ((((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans (min_le_left _ _)
  have small63 : epsilon ≤ epsilon63 :=
    ((((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_left _ _))
  have smallExpGamma : epsilon ≤ Real.exp (-(Gamma + 2)) :=
    ((((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  have logSmall : (Gamma : ℝ) + 2 ≤ |Real.log epsilon| := by
    have logLe : Real.log epsilon ≤ -(Gamma + 2) := by
      have bound := Real.log_le_log positive smallExpGamma
      rwa [Real.log_exp] at bound
    have logNeg : Real.log epsilon < 0 :=
      Real.log_neg positive (smallExpGamma.trans_lt (Real.exp_lt_one_iff.mpr (by linarith)))
    rw [abs_of_neg logNeg]
    linarith
  obtain ⟨q, hsolution, hmeasurable, hAE, hstanding, through⟩ :=
    throughProducer f0 f initial solution maxwellian
  have qMaxwellian : Boltzmann.Main.maxwellianEssSupBound beta A q T :=
    (Boltzmann.Main.maxwellianEssSupBound_congr_ae (d := d) (beta := beta) (A := A) (T := T)
      (f := f) (g := q) (fun t ht => (hAE t ht).symm)).mp maxwellian
  refine ⟨zeroRate T nonnegativeT f0 initial.finite f solution maxwellian epsilon positive
    smallZero, ?_⟩
  intro time positiveTime timeLeT
  have timeInInterval : time ∈ paperSolutionTimeInterval T := ⟨positiveTime.le, timeLeT⟩
  have coverage : (T.toNNReal : ℝ≥0) ≤ (scales.L : ℝ≥0) * scales.tauMax.1 := by
    have coeW : ((scales.tauMax.1 : ℝ≥0) : ℝ) = widthReal := rfl
    have h1 : (T : ℝ) ≤ ((⌈T / widthReal⌉₊ + 1 : ℕ) : ℝ) * widthReal := by
      have hceil : T / widthReal ≤ (⌈T / widthReal⌉₊ : ℕ) := Nat.le_ceil _
      have hcancel : T / widthReal * widthReal = T := div_mul_cancel₀ T (ne_of_gt widthPositive)
      calc (T : ℝ) = T / widthReal * widthReal := hcancel.symm
        _ ≤ (⌈T / widthReal⌉₊ : ℕ) * widthReal :=
            mul_le_mul_of_nonneg_right hceil widthPositive.le
        _ ≤ (⌈T / widthReal⌉₊ + 1 : ℕ) * widthReal :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ ⌈T / widthReal⌉₊)
              widthPositive.le
    have hnn : (T.toNNReal : ℝ≥0) ≤ ((⌈T / widthReal⌉₊ + 1 : ℕ) : ℝ≥0) *
        scales.tauMax.1 := by
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_mul, Real.coe_toNNReal T nonnegativeT, coeW]
      exact h1
    exact hnn.trans (mul_le_mul_left (by exact_mod_cast le_max_left _ _ :
      ((⌈T / widthReal⌉₊ + 1 : ℕ) : ℝ≥0) ≤ (scales.L : ℝ≥0)) _)
  obtain ⟨ctx, tau_eq, _geom, _conv⟩ := ctxOf epsilon positive smallCtx time positiveTime
    (Real.toNNReal_mono timeLeT |>.trans coverage)
  have terminalIn : (ctx.parameters.finalTime : ℝ) ∈ Set.Icc 0 T := by
    rw [ctx.finalTime_eq, Real.coe_toNNReal time positiveTime.le]
    exact ⟨positiveTime.le, timeLeT⟩
  have gridBound : nativeGridTime ctx.parameters ctx.parameters.L ≤ T := by
    have compute : nativeGridTime ctx.parameters ctx.parameters.L = time := by
      unfold nativeGridTime
      rw [ctx.layerCount_eq, tau_eq]
      show (((scales.L : ℝ≥0) * (time.toNNReal / (scales.L : ℝ≥0)) : ℝ≥0) : ℝ) = time
      rw [div_eq_mul_inv, mul_comm, mul_assoc,
        inv_mul_cancel₀ (by
          have hne : (scales.L : ℝ≥0) ≠ 0 := by
            exact_mod_cast (by omega : max (⌈T / widthReal⌉₊ + 1) L0 ≠ 0)
          exact hne), mul_one]
      exact Real.coe_toNNReal time positiveTime.le
    rw [compute]
    exact timeLeT
  have logSmallCtx : (ctx.parameters.Gamma : ℝ) + 2 ≤ |Real.log ctx.parameters.epsilon| := by
    rw [ctx.Gamma_eq, ctx.epsilon_eq]
    exact logSmall
  have throughL := through ⟨L, le_max_right _ _⟩ ctx.parameters ctx.layerCount_eq
    (ctx.epsilon_eq.symm ▸ small61) ctx.two initial.finite
  have coveredP62 : BlueprintActualCoveredProposition62 ctx.parameters hd ctx.two f0
      initial.finite beta C14 q tauMax :=
    p62 ctx.parameters ctx.compatible ctx.layerCount_eq ctx.Gamma_eq
      (ctx.epsilon_eq.symm ▸ small62) logSmallCtx ctx.width_le gridBound
      ctx.two f0 initial.finite q initial hsolution qMaxwellian hstanding
  refine ⟨ctx, q, hsolution, hmeasurable time timeInInterval, hAE time timeInInterval, ?_⟩
  exact producers ctx.parameters ctx.compatible ctx.layerCount_eq ctx.Gamma_eq
    (ctx.epsilon_eq.symm ▸ smallProducers)
    ctx.two f0 initial.finite T q hsolution qMaxwellian terminalIn ctx.convention
    throughL coveredP62 (p63 ctx.parameters ctx.layerCount_eq (ctx.epsilon_eq.symm ▸ small63) f0
      initial)

/-- **Theorem 1 from the per-candidate (9.81) leaf-sum producer and the two
named producers**: the leaf-sum producer gives the positive-root scaled I1
head (`uniformActualImageCandidateRateProducerScaledPositive_of_leafSum`),
which feeds the scaled assembly. -/
theorem theoremOneClassicalExplicitRateStatement_of_candidateLeafSumProducers
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (leafSum : UniformActualCandidateLeafSumProducer d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_positiveScaledProducers d Gamma hd positiveGamma
    (uniformActualImageCandidateRateProducerScaledPositive_of_leafSum d Gamma hd leafSum)
    coveredThrough proposition63

end Assembly

end

end Boltzmann.Main.BlueprintActualCoveredTheoremOneFromCandidateLeafSum
