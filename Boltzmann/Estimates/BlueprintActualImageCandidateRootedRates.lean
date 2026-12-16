module

public import Boltzmann.Estimates.BlueprintActualImageClassRateAssembly

/-!
# Rooted per-candidate rates: the I1 glue retaining the ingress root factor

Additive repair of the root-factor drop in
`BlueprintActualImageClassRateAssembly` (cc's D2 root-factor decision,
2026-10-05).  There the three family glues ended with
`ofReal_epsilon_pow_mul_ofReal_le`, discarding the P7.5 ingress's root
epsilon factor `epsilon ^ (H.card * (d - 1))` (the later-error and
first-error families: `epsilon ^ (s * (d - 1))`).  That made the three named
per-candidate rates STRONGER than the paper proves: printed (9.52) bounds
the root error by `epsilon ^ (d-1)|H|` times the candidate supremum, and
(9.53) bounds the candidate by `epsilon ^ -(d-1)|H|` times the class rate —
the root loss `epsilon ^ -(d-1)|H|` is cancelled exactly by the ingress
factor.  Without it, each candidate PLUS integral itself would have to be
bounded by the root-loss-free class rate, which the Section 9.2 analysis
cannot give (each leaf carries only `epsilon ^ (upsilon * g - (d-1) * b)`,
and trading `b` for `rho` through (9.51) necessarily produces
`epsilon ^ -(d-1) * h`).

The repair keeps the paper's shape:

* `RegularImageCandidateRateRooted`, `LaterErrorImageCandidateRateRooted`
  and `FirstErrorImageCandidateRateRooted`: the named per-candidate rate
  obligations with the root factor MULTIPLIED INTO the left side —
  `ofReal (epsilon ^ (H.card * (d - 1))) * candidateOriginalPlusIntegral`
  (the error families: `ofReal (epsilon ^ (s * (d - 1))) * ...`) — bounded
  by the same class rate as before;
* the three family glues `..._of_rootedCandidateRate`: identical to the
  published proofs except that the ingress factor is RETAINED and
  distributed over the candidate sum, where each rooted per-candidate rate
  absorbs it; the class-rate conclusions (at the candidate-counted
  constants) are unchanged;
* `UniformActualImageCandidateRateProducerRooted` (the rooted D2 head,
  NATIVE's obligation): the three rooted per-candidate rates under exactly
  the D1 hypotheses;
* the rooted uniform packaging to the D1 producer, unchanged in shape.

The original definitions and theorems are retained; nothing here changes an
existing statement.  No rate is proved in this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BlueprintActualImageCandidateRootedRates

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open Section92InitialLinkCandidateData Section92NormalizedRegularQualification
open Boltzmann.Molecule.Section10
open Prop97ActualSourceFamilyQualification BlueprintClassIntegralRateContract
open Boltzmann.Kinetic BlueprintNativeLayerRecursion BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.BlueprintEarlierLayerClassRateStandingBoundContract
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open scoped ENNReal BigOperators

noncomputable section

variable {parameters : Proposition325Parameters} {d : ℕ}
  (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (constants : ClassIntegralRateConstants)
  (ell : PositiveCumulantLayerIndex parameters.L)
  (convention : InitialLinkBoundaryConvention)

section RootedScalarAbsorption

/-- The regular class rate is nonnegative (the published assembly's private
scalar lemma, restated for this module's glue). -/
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

/-- The exceptional class rate is nonnegative. -/
private theorem errorClassRate_nonnegative
    (constants : ClassIntegralRateConstants) (d : ℕ) {epsilon : ℝ}
    (epsilonNonnegative : 0 ≤ epsilon) (paymentWidth : ℝ)
    (widthNonnegative : 0 ≤ paymentWidth) (m rho s : ℕ) :
    0 ≤ errorClassRate constants d epsilon paymentWidth m rho s :=
  mul_nonneg
    (regularClassRate_nonnegative constants d epsilonNonnegative paymentWidth
      widthNonnegative m rho)
    (Real.rpow_nonneg epsilonNonnegative _)

/-- The candidate-count logarithm enters the analytic exponent `K`; the
original atom, width, error-loss and epsilon factors are unchanged. -/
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

/-- The same absorption on the exceptional class rate retains the original
integer root loss `D` at the true count `s`. -/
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

/-- The parameter block's 10.4 size exponent at the fixed dimension and
layer count. -/
private theorem proposition104SizeExponent_fixed (parameters : Proposition325Parameters)
    {d L : ℕ} (compatible : parameters.DimensionCompatible d) (sameL : parameters.L = L) :
    parameters.proposition104SizeExponent = fixedProposition104SizeExponent d L := by
  have sameDimension : parameters.scaleDimension = d := compatible
  unfold Proposition325Parameters.proposition104SizeExponent
    Proposition325Parameters.layerSizeExponent Proposition325Parameters.maximalLayerExponent
    fixedProposition104SizeExponent
  rw [sameDimension, sameL]

end RootedScalarAbsorption

section RootedCandidateRatePremises

/-- The named Section 9.2 per-candidate rate obligation on the actual
regular image, ROOTED: the ingress factor `epsilon ^ (H.card * (d - 1))`
times the genuine candidate's whole PLUS integral is bounded by the regular
class rate at the SAME attained physical profile and the SAME numerical
payment width.  This is the shape printed (9.52)–(9.53) proves; it is not
proved in this module. -/
def RegularImageCandidateRateRooted (paymentWidth : ℝ) : Prop :=
  ∀ (H : Finset ℕ) (cap : H.card ≤ parameters.A ell.1)
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule),
    Proposition97Qualified.QualifiedMember (parameters.fParameters ell) .regular
      (actualRegularImageCandidate cap target candidate) →
    ENNReal.ofReal (parameters.epsilon ^ (H.card * (d - 1))) *
      candidateOriginalPlusIntegral
        (originalSchedule (fullSourceImageRepresentative cap target).1)
        (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
        ((actualRegularImageCandidateInput cap hd two f0 finite convention target
          candidate).originalPlusQ) ≤
      ENNReal.ofReal (regularClassRate constants d parameters.epsilon paymentWidth
        (regularImageProfile cap target).1 (regularImageProfile cap target).2)

/-- The named Section 9.2 per-candidate rate obligation on the actual
later-error image, ROOTED at the original `s` root loss.  Not proved in
this module. -/
def LaterErrorImageCandidateRateRooted (paymentWidth : ℝ) : Prop :=
  ∀ (later : 2 ≤ ell.1) (compatible : parameters.DimensionCompatible d)
    (s : ℕ) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(identitySourceTargetImage later hd compatible rootCap))
    (candidate : Candidate
      (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (laterErrorImageCandidate hd later compatible rootCap target candidate) →
    ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
      candidateOriginalPlusIntegral
        (originalSchedule (errorSourceImageRepresentative later hd compatible rootCap target).1)
        (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention
          target)
        ((laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap
          target candidate).originalPlusQ) ≤
      ENNReal.ofReal (errorClassRate constants d parameters.epsilon paymentWidth
        (errorImageProfile later hd compatible rootCap target).1
        (errorImageProfile later hd compatible rootCap target).2 s)

/-- The named Section 9.2 per-candidate rate obligation on the attained
first-error image, ROOTED at the original `s` root loss.  Not proved in
this module. -/
def FirstErrorImageCandidateRateRooted (paymentWidth : ℝ) : Prop :=
  ∀ (first : ell.1 = 1) (s : ℕ) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap))
    (candidate : Candidate
      (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (firstErrorImageCandidate first rootCap target candidate) →
    ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
      candidateOriginalPlusIntegral
        (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
        (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
          InitialLinkBoundaryConvention.near target)
        ((firstErrorImageCandidateInput hd two f0 finite first rootCap target
          candidate).originalPlusQ) ≤
      ENNReal.ofReal (errorClassRate constants d parameters.epsilon paymentWidth
        (firstErrorAttainedProfile first rootCap target).1
        (firstErrorAttainedProfile first rootCap target).2 s)

end RootedCandidateRatePremises

section RootedFamilyAssemblies

/-- The regular I1 assembly from the ROOTED per-candidate rate: the ingress
factor is retained and distributed over the candidate sum, where each
rooted rate absorbs it.  The conclusion is the published class rate at the
candidate-counted constants. -/
theorem regularImageClassIntegralRates_of_rootedCandidateRate
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (sameScales : parameters.scaleDimension = d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ 1)
    (smallThreshold : parameters.epsilon ≤ actualRegularSupportThreshold d parameters.L)
    (candidateRate : RegularImageCandidateRateRooted hd two f0 finite constants ell convention
      paymentWidth) :
    RegularImageClassIntegralRates hd two f0 finite
      (candidateCountedConstants parameters constants) ell convention paymentWidth := by
  intro H _nonempty _positiveH cap target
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
          Finset.sum_le_sum (fun candidate _ => candidateRate H cap target candidate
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

/-- The later-error I1 assembly at layers at least two from the ROOTED
per-candidate rate, retaining the original `s` root loss. -/
theorem laterErrorImageClassIntegralRates_of_rootedCandidateRate
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (sameScales : parameters.scaleDimension = d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ 1)
    (smallThreshold : parameters.epsilon ≤ actualBoundedErrorSupportThreshold d parameters.L)
    (candidateRate : LaterErrorImageCandidateRateRooted hd two f0 finite constants ell convention
      paymentWidth) :
    LaterErrorImageClassIntegralRates hd two f0 finite
      (candidateCountedConstants parameters constants) ell convention paymentWidth := by
  intro later compatible s _positiveS rootCap target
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
          Finset.sum_le_sum (fun candidate _ => candidateRate later compatible s rootCap target
            candidate (candidateQualified candidate))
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

/-- The attained first-error I1 assembly from the ROOTED per-candidate
rate, with the original empty gain and the original `s` root loss. -/
theorem firstErrorImageClassIntegralRates_of_rootedCandidateRate
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (sameScales : parameters.scaleDimension = d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ 1)
    (smallThreshold : parameters.epsilon ≤ actualBoundedErrorSupportThreshold d parameters.L)
    (candidateRate : FirstErrorImageCandidateRateRooted hd two f0 finite constants ell
      paymentWidth) :
    FirstErrorImageClassIntegralRates hd two f0 finite
      (candidateCountedConstants parameters constants) ell paymentWidth := by
  intro first s _positiveS rootCap target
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
          Finset.sum_le_sum (fun candidate _ => candidateRate first s rootCap target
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

/-- The three actual image rates assembled together from the three ROOTED
per-candidate rates: the I1 contract at the candidate-counted constants. -/
theorem actualImageClassIntegralRates_of_rootedCandidateRates
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (sameScales : parameters.scaleDimension = d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ 1)
    (regularSmallThreshold : parameters.epsilon ≤ actualRegularSupportThreshold d parameters.L)
    (errorSmallThreshold : parameters.epsilon ≤ actualBoundedErrorSupportThreshold d parameters.L)
    (regularRate : RegularImageCandidateRateRooted hd two f0 finite constants ell convention
      paymentWidth)
    (laterErrorRate : LaterErrorImageCandidateRateRooted hd two f0 finite constants ell convention
      paymentWidth)
    (firstErrorRate : FirstErrorImageCandidateRateRooted hd two f0 finite constants ell
      paymentWidth) :
    ActualImageClassIntegralRates hd two f0 finite
      (candidateCountedConstants parameters constants) ell convention paymentWidth where
  regular := regularImageClassIntegralRates_of_rootedCandidateRate hd two f0 finite constants ell
    convention paymentWidth widthNonnegative sameScales logSmall small regularSmallThreshold
    regularRate
  laterError := laterErrorImageClassIntegralRates_of_rootedCandidateRate hd two f0 finite
    constants ell convention paymentWidth widthNonnegative sameScales logSmall small
    errorSmallThreshold laterErrorRate
  firstError := firstErrorImageClassIntegralRates_of_rootedCandidateRate hd two f0 finite
    constants ell paymentWidth widthNonnegative sameScales logSmall small errorSmallThreshold
    firstErrorRate

end RootedFamilyAssemblies

section RootedUniformPackaging

/-- The ROOTED uniform per-candidate rate producer obligation (the rooted
D2 head, NATIVE's obligation): under exactly the D1 hypotheses (the actual
parameters, initial regularity, solution q, Maxwellian bound, standing
bound and the covered Before at ell), all three ROOTED actual per-candidate
rates.  The candidate PLUS integral is built from f^A of the actual datum
and the rate constants are fixed before it, so the hypotheses are exactly
what the Section 9.2 two-family RATE producer consumes; nothing here proves
it. -/
def UniformActualImageCandidateRateProducerRooted (d L Gamma : ℕ) (hd : 2 ≤ d)
    (T beta A B0 : ℝ) (constants : ClassIntegralRateConstants)
    (paymentWidth epsilon0 : ℝ) : Prop :=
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
      ∀ (convention : InitialLinkBoundaryConvention)
        (ell : PositiveCumulantLayerIndex parameters.L),
        ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
        RegularImageCandidateRateRooted hd two f0 finite constants ell convention paymentWidth ∧
          LaterErrorImageCandidateRateRooted hd two f0 finite constants ell convention
            paymentWidth ∧
          FirstErrorImageCandidateRateRooted hd two f0 finite constants ell paymentWidth

/-- The rooted uniform packaging to the D1 producer: the rooted
per-candidate producer under the D1 hypotheses yields the covered I1
producer with the standing bound, at the fixed candidate-counted
constants. -/
theorem earlierLayerActualCoveredClassRateStandingBoundProducer_of_rootedUniformProducer
    (d L Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ)
    (constants : ClassIntegralRateConstants)
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (rateEpsilon0 : ℝ)
    (producer : UniformActualImageCandidateRateProducerRooted d L Gamma hd T beta A B0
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
  exact actualImageClassIntegralRates_of_rootedCandidateRates hd two f0 finite constants ell
    convention paymentWidth widthNonnegative sameDimension logSmall smallOne
    (sameL.symm ▸ smallRegular) (sameL.symm ▸ smallError)
    regularRate laterErrorRate firstErrorRate

/-- The same rooted production with the constants and the epsilon threshold
existentially packaged. -/
theorem exists_candidateCounted_earlierLayerActualCoveredClassRateStandingBoundProducer_of_rootedUniformProducer
    (d L Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ)
    (constants : ClassIntegralRateConstants)
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (rateEpsilon0 : ℝ) (ratePositive : 0 < rateEpsilon0)
    (producer : UniformActualImageCandidateRateProducerRooted d L Gamma hd T beta A B0
      constants paymentWidth rateEpsilon0) :
    ∃ (countedConstants : ClassIntegralRateConstants) (epsilon0 : ℝ), 0 < epsilon0 ∧
      EarlierLayerActualCoveredClassRateStandingBoundProducer d L Gamma hd T beta A B0
        countedConstants paymentWidth epsilon0 := by
  refine ⟨fixedCandidateCountedConstants d L constants,
    min rateEpsilon0 (min 1 (min (actualRegularSupportThreshold d L)
      (actualBoundedErrorSupportThreshold d L))), ?_, ?_⟩
  · exact lt_min ratePositive
      (lt_min (by norm_num) (lt_min (actualRegularSupportThreshold_pos d L)
        (actualBoundedErrorSupportThreshold_pos d L)))
  · exact earlierLayerActualCoveredClassRateStandingBoundProducer_of_rootedUniformProducer
      d L Gamma hd T beta A B0 constants paymentWidth widthNonnegative rateEpsilon0 producer

end RootedUniformPackaging

end

end Boltzmann.Estimates.BlueprintActualImageCandidateRootedRates
