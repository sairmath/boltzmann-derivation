module

public import Boltzmann.Estimates.BlueprintClassIntegralRateContract
public import Boltzmann.Estimates.Prop97ActualRegularImagePlusIngress
public import Boltzmann.Estimates.Prop97ActualFirstErrorImagePlusIngress
public import Boltzmann.Estimates.Prop97ActualSourceFamilyQualification
public import Boltzmann.Main.BlueprintEarlierLayerCoveredClassRateStandingBoundContract

/-!
# H1/H2 glue: from the per-candidate Section 9.2 rate to the three actual image class rates

This module assembles the I1 contract `ActualImageClassIntegralRates` out of
the published pieces and one named upstream obligation per actual family:

1. **P7.5 ingress** (main): each actual regular, later-error and attained
   first-error image whole mass is bounded by the root epsilon factor times
   the SAME selected source's full approved magnitude PLUS
   (`actualRegularImageWhole_lintegral_le_fullPLUS`,
   `actualFirstError_imageWhole_lintegral_le_fullPLUS` with
   `actualErrorImageOriginalPlusMass_eq_fullPLUS`,
   `actualFirstErrorAttainedWhole_lintegral_le_fullPLUS`).
2. **Proposition 10.1 normalization** (main): on the original full regular
   associated collision measure, the complete PLUS functional with the
   original gain paid once is majorized by the finite sum over the genuine
   relaxed-link candidates
   (`Section92QualifiedRegularNormalization.original_plus_gain_lintegral_le_typed_candidate_sum`,
   `Section92QualifiedNormalizedErrorSource.original_plus_gain_lintegral_le_typed_candidate_sum`).
   A failed NoTwo condition has zero whole contribution
   (`actualRegularImage_zero_or_candidatesQualified`,
   `actualErrorImage_zero_or_qualifiedMembers`,
   `actualFirstErrorAttained_zero_or_qualifiedMembers`).
3. **Per-candidate rate** (named premise, NOT proved here): the Section 9.2
   two-family RATE producer's per-subcase output. Every genuine candidate,
   with its published qualified membership, has its whole PLUS integral
   bounded by the class rate at the SAME attained physical profile and the
   SAME numerical payment width. These are
   `RegularImageCandidateRate`, `LaterErrorImageCandidateRate` and
   `FirstErrorImageCandidateRate` below.
4. **Candidate count** (main): the fixed replacement family is paid by the
   actual source caps and the author's corrected rho
   (`actual_regular_candidate_card_le_log_correctedRho`,
   `actual_boundedError_candidate_card_le_log_correctedRho`). Its logarithmic
   cost is absorbed into the analytic exponent `K` before epsilon is chosen;
   the root epsilon factor from the ingress only helps and is dropped.

No whole Q is replaced, no quotient representative is chosen, and the
original physical clocks, densities, gains and profiles are retained. The
per-candidate premises are preparation against the RATE interface: this
module proves no rate itself. The uniform threshold is fixed by the
dimension and layer count alone, before the physical width, the actual
data and the candidates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BlueprintActualImageClassRateAssembly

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
open scoped ENNReal BigOperators

noncomputable section

variable {parameters : Proposition325Parameters} {d : ℕ}
  (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (constants : ClassIntegralRateConstants)
  (ell : PositiveCumulantLayerIndex parameters.L)
  (convention : InitialLinkBoundaryConvention)

section ScalarAbsorption

/-- The class-rate constants with one fixed logarithmic cost absorbed into
the analytic exponent `K`, before epsilon is chosen. Every other original
constant is retained. -/
def candidateCountAbsorbedConstants (constants : ClassIntegralRateConstants) (e : ℝ)
    (eNonnegative : 0 ≤ e) : ClassIntegralRateConstants where
  C := constants.C
  C_positive := constants.C_positive
  K := constants.K + e
  K_nonnegative := add_nonneg constants.K_nonnegative eNonnegative
  C13 := constants.C13
  C13_positive := constants.C13_positive
  D := constants.D
  D_nonnegative := constants.D_nonnegative

/-- The class-rate constants paying the actual candidate count at the
parameter block's own 10.4 size exponent. -/
def candidateCountedConstants (parameters : Proposition325Parameters)
    (constants : ClassIntegralRateConstants) : ClassIntegralRateConstants :=
  candidateCountAbsorbedConstants constants (2 * (parameters.proposition104SizeExponent : ℝ))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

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

/-- The root epsilon factor from the P7.5 ingress only helps the rate. -/
private theorem ofReal_epsilon_pow_mul_ofReal_le {epsilon : ℝ} (epsilonPositive : 0 < epsilon)
    (small : epsilon ≤ 1) (n : ℕ) (r : ℝ) :
    ENNReal.ofReal (epsilon ^ n) * ENNReal.ofReal r ≤ ENNReal.ofReal r := by
  have powSmall : epsilon ^ n ≤ 1 := pow_le_one₀ epsilonPositive.le small
  calc ENNReal.ofReal (epsilon ^ n) * ENNReal.ofReal r
      ≤ (1 : ℝ≥0∞) * ENNReal.ofReal r := by
        apply mul_le_mul_left
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal powSmall
    _ = ENNReal.ofReal r := one_mul _

end ScalarAbsorption

section CandidateHelpers

variable {parameters : Proposition325Parameters} {d : ℕ}
  {ell : PositiveCumulantLayerIndex parameters.L} {s : ℕ}

/-- The original source's own atom linearization schedule. -/
abbrev originalSchedule (original : InitialGainMolecule) :
    original.molecule.data.incidence.Definition73AtomLinearization :=
  original.molecule.wellFormed.parentAcyclic.definition73AtomLinearization

/-- One genuine candidate's whole PLUS integral on the SAME original full
regular associated collision measure, schedule, carrier and presentations. -/
def candidateOriginalPlusIntegral {original : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}
    (schedule : original.molecule.data.incidence.Definition73AtomLinearization)
    (input : Proposition97Blueprint.SourceInput original d epsilon)
    (candidatePlusQ : Definition73RealAssociatedVariables d original.molecule.data.incidence → ℝ) :
    ℝ≥0∞ :=
  schedule.definition73FullRegularAssociatedLIntegral input.full
    original.molecule.wellFormed.linePathWellFormed input.presentations epsilon
    (fun state => ENNReal.ofReal (candidatePlusQ state))

/-- The genuine normalized candidate of the actual later-error image source,
retaining its original raw incidence, layers, gains and literal roots. -/
def laterErrorImageCandidate (hd : 2 ≤ d) (later : 2 ≤ ell.1)
    (compatible : parameters.DimensionCompatible d) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(identitySourceTargetImage later hd compatible rootCap))
    (candidate : Candidate
      (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule) :
    InitialGainMolecule :=
  normalizedSource (errorSourceImageRepresentative later hd compatible rootCap target).1
    (errorSourceImageRepresentative later hd compatible rootCap target).2.1.1.1
    (errorSourceImageRepresentative later hd compatible rootCap target).2.1.1.2.2.2.2.2.2.1.2
    candidate

/-- Its relaxed-link normalized-error input on the original physical data,
with the actual density, physical layer width and boundary convention. -/
def laterErrorImageCandidateInput (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (later : 2 ≤ ell.1) (compatible : parameters.DimensionCompatible d)
    (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(identitySourceTargetImage later hd compatible rootCap))
    (candidate : Candidate
      (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule) :
    Proposition97NormalizedError.SourceInput
      (laterErrorImageCandidate hd later compatible rootCap target candidate) d
      parameters.epsilon :=
  Section92QualifiedNormalizedErrorSource.actualNormalizedErrorCandidateInput
    (errorSourceImageRepresentative later hd compatible rootCap target).1
    (errorSourceImageRepresentative later hd compatible rootCap target).2.1.1.1
    (errorSourceImageRepresentative later hd compatible rootCap target).2.1.1.2.2.2.2.2.2.1.2
    candidate (fun _ => convention)
    (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention target)

/-- The genuine normalized candidate of the attained first-error source,
with its original empty gain and literal first-layer roots. -/
def firstErrorImageCandidate (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap))
    (candidate : Candidate
      (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule) :
    InitialGainMolecule :=
  normalizedSource (actualFirstErrorAttainedRepresentative first rootCap target).1
    (actualFirstErrorAttainedRepresentative first rootCap target).2.1.1.1
    (actualFirstErrorAttainedRepresentative first rootCap target).2.1.1.2.2.2.2.2.2.1.2
    candidate

/-- Its relaxed-link normalized-error input on the original physical data;
the first-error whole majorant uses the fixed near convention. -/
def firstErrorImageCandidateInput (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (first : ell.1 = 1) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap))
    (candidate : Candidate
      (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule) :
    Proposition97NormalizedError.SourceInput
      (firstErrorImageCandidate first rootCap target candidate) d parameters.epsilon :=
  Section92QualifiedNormalizedErrorSource.actualNormalizedErrorCandidateInput
    (actualFirstErrorAttainedRepresentative first rootCap target).1
    (actualFirstErrorAttainedRepresentative first rootCap target).2.1.1.1
    (actualFirstErrorAttainedRepresentative first rootCap target).2.1.1.2.2.2.2.2.2.1.2
    candidate (fun _ => InitialLinkBoundaryConvention.near)
    (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
      InitialLinkBoundaryConvention.near target)

end CandidateHelpers

section CandidateRatePremises

/-- The named Section 9.2 per-candidate rate obligation on the actual
regular image: every genuine normalization candidate of an attained regular
source, with its published qualified membership, has its whole PLUS
integral bounded by the regular class rate at the SAME attained physical
profile and the SAME numerical payment width. This is the RATE producer's
regular output, consumed by the glue; it is not proved in this module. -/
def RegularImageCandidateRate (paymentWidth : ℝ) : Prop :=
  ∀ (H : Finset ℕ) (cap : H.card ≤ parameters.A ell.1)
    (target : ↥(fullSourceTargetImage cap))
    (candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule),
    Proposition97Qualified.QualifiedMember (parameters.fParameters ell) .regular
      (actualRegularImageCandidate cap target candidate) →
    candidateOriginalPlusIntegral
      (originalSchedule (fullSourceImageRepresentative cap target).1)
      (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
      ((actualRegularImageCandidateInput cap hd two f0 finite convention target
        candidate).originalPlusQ) ≤
      ENNReal.ofReal (regularClassRate constants d parameters.epsilon paymentWidth
        (regularImageProfile cap target).1 (regularImageProfile cap target).2)

/-- The named Section 9.2 per-candidate rate obligation on the actual
later-error image, with the original `s` root loss at the attained
physical profile. Not proved in this module. -/
def LaterErrorImageCandidateRate (paymentWidth : ℝ) : Prop :=
  ∀ (later : 2 ≤ ell.1) (compatible : parameters.DimensionCompatible d)
    (s : ℕ) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(identitySourceTargetImage later hd compatible rootCap))
    (candidate : Candidate
      (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (laterErrorImageCandidate hd later compatible rootCap target candidate) →
    candidateOriginalPlusIntegral
      (originalSchedule (errorSourceImageRepresentative later hd compatible rootCap target).1)
      (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention target)
      ((laterErrorImageCandidateInput hd two f0 finite convention later compatible rootCap target
        candidate).originalPlusQ) ≤
      ENNReal.ofReal (errorClassRate constants d parameters.epsilon paymentWidth
        (errorImageProfile later hd compatible rootCap target).1
        (errorImageProfile later hd compatible rootCap target).2 s)

/-- The named Section 9.2 per-candidate rate obligation on the attained
first-error image, with the original `s` root loss at the attained
empty-gain profile. Not proved in this module. -/
def FirstErrorImageCandidateRate (paymentWidth : ℝ) : Prop :=
  ∀ (first : ell.1 = 1) (s : ℕ) (rootCap : s ≤ parameters.A ell.1)
    (target : ↥(firstErrorAttainedTargetImage first rootCap))
    (candidate : Candidate
      (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule),
    Proposition97NormalizedError.Member (parameters.fParameters ell)
      (firstErrorImageCandidate first rootCap target candidate) →
    candidateOriginalPlusIntegral
      (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
      (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
        InitialLinkBoundaryConvention.near target)
      ((firstErrorImageCandidateInput hd two f0 finite first rootCap target
        candidate).originalPlusQ) ≤
      ENNReal.ofReal (errorClassRate constants d parameters.epsilon paymentWidth
        (firstErrorAttainedProfile first rootCap target).1
        (firstErrorAttainedProfile first rootCap target).2 s)

end CandidateRatePremises

section SupportThresholds

/-- The fixed actual regular normalization support threshold at dimension
d and layer count L, chosen by the published threshold theorem: every
exact-F representative's initial-link label set is bounded through its
line count by the class line bound, which the natural caps pay
logarithmically, so one threshold fixed before epsilon suffices. -/
def actualRegularSupportThreshold (d L : ℕ) : ℝ :=
  Classical.choose
    (Section92NormalizedRegularReadback.exists_actual_regular_support_threshold d L)

theorem actualRegularSupportThreshold_pos (d L : ℕ) :
    0 < actualRegularSupportThreshold d L :=
  (Classical.choose_spec
    (Section92NormalizedRegularReadback.exists_actual_regular_support_threshold d L)).1

/-- The support smallness of an actual regular representative, discharged
inside the glue from its published caps. -/
theorem initialLinkSupportSmall_of_actualRegularRepresentative
    {parameters : Proposition325Parameters} {d L : ℕ}
    (sameScales : parameters.scaleDimension = d) (sameL : parameters.L = L) (hd : 2 ≤ d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ actualRegularSupportThreshold d L)
    (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule)
    (member : original.ExactIsFRepresentative (parameters.fParameters ell)) :
    InitialLinkSupportSmall d parameters.epsilon (initialLinkLabelSet original.molecule).card :=
  (Classical.choose_spec
    (Section92NormalizedRegularReadback.exists_actual_regular_support_threshold d L)).2
    parameters sameScales sameL (by omega) logSmall parameters.epsilon_positive small ell
    original member

/-- The fixed bounded-error normalization support threshold at dimension d
and layer count L, from the published bounded-error threshold theorem. -/
def actualBoundedErrorSupportThreshold (d L : ℕ) : ℝ :=
  Classical.choose (exists_actual_boundedError_support_threshold d L)

theorem actualBoundedErrorSupportThreshold_pos (d L : ℕ) :
    0 < actualBoundedErrorSupportThreshold d L :=
  (Classical.choose_spec (exists_actual_boundedError_support_threshold d L)).1

/-- The support smallness of an actual bounded-error representative,
discharged inside the glue from its published caps. -/
theorem initialLinkSupportSmall_of_actualBoundedErrorRepresentative
    {parameters : Proposition325Parameters} {d L : ℕ}
    (sameScales : parameters.scaleDimension = d) (sameL : parameters.L = L) (hd : 2 ≤ d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ actualBoundedErrorSupportThreshold d L)
    (ell : PositiveCumulantLayerIndex parameters.L) (original : InitialGainMolecule)
    (member : original.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)) :
    InitialLinkSupportSmall d parameters.epsilon (initialLinkLabelSet original.molecule).card :=
  (Classical.choose_spec (exists_actual_boundedError_support_threshold d L)).2
    parameters sameScales sameL (by omega) logSmall parameters.epsilon_positive small ell
    original member

end SupportThresholds

section FamilyAssemblies

/-- The regular I1 assembly: ingress, normalization, per-candidate rate and
candidate count give the actual regular image class rate at the
candidate-counted constants. The only named premise is the per-candidate
rate; the normalization support smallness is discharged inside. -/
theorem regularImageClassIntegralRates_of_candidateRate
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (sameScales : parameters.scaleDimension = d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ 1)
    (smallThreshold : parameters.epsilon ≤ actualRegularSupportThreshold d parameters.L)
    (candidateRate : RegularImageCandidateRate hd two f0 finite constants ell convention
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
        (∑ candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule,
            candidateOriginalPlusIntegral
              (originalSchedule (fullSourceImageRepresentative cap target).1)
              (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
              ((actualRegularImageCandidateInput cap hd two f0 finite convention target
                candidate).originalPlusQ)) ≤
          ENNReal.ofReal (regularClassRate (candidateCountedConstants parameters constants) d
            parameters.epsilon paymentWidth
            (regularImageProfile cap target).1 (regularImageProfile cap target).2) := by
      calc (∑ candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule,
              candidateOriginalPlusIntegral
                (originalSchedule (fullSourceImageRepresentative cap target).1)
                (actualRegularImagePhysicalInput cap hd two f0 finite convention target)
                ((actualRegularImageCandidateInput cap hd two f0 finite convention target
                  candidate).originalPlusQ)) ≤
            ∑ _candidate : Candidate (fullSourceImageRepresentative cap target).1.molecule,
              ENNReal.ofReal (regularClassRate constants d parameters.epsilon paymentWidth
                (regularImageProfile cap target).1 (regularImageProfile cap target).2) :=
          Finset.sum_le_sum (fun candidate _ => candidateRate H cap target candidate
            (qualified candidate))
        _ = (Fintype.card (Candidate (fullSourceImageRepresentative cap target).1.molecule) : ℝ≥0∞) *
              ENNReal.ofReal (regularClassRate constants d parameters.epsilon paymentWidth
                (regularImageProfile cap target).1 (regularImageProfile cap target).2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ENNReal.ofReal
              ((Fintype.card (Candidate (fullSourceImageRepresentative cap target).1.molecule) : ℝ) *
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
    exact (mul_le_mul_right (normalized.trans sumBound) _).trans
      (ofReal_epsilon_pow_mul_ofReal_le parameters.epsilon_positive small _ _)

/-- The later-error I1 assembly at layers at least two, retaining the
original `s` root loss and the attained physical profile. -/
theorem laterErrorImageClassIntegralRates_of_candidateRate
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (sameScales : parameters.scaleDimension = d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ 1)
    (smallThreshold : parameters.epsilon ≤ actualBoundedErrorSupportThreshold d parameters.L)
    (candidateRate : LaterErrorImageCandidateRate hd two f0 finite constants ell convention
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
        (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention target)
        (originalSchedule (errorSourceImageRepresentative later hd compatible rootCap target).1)
        parameters.epsilon_positive small (supportSmall later compatible s rootCap target)
    have sumBound :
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
      calc (∑ candidate : Candidate
              (errorSourceImageRepresentative later hd compatible rootCap target).1.molecule,
              candidateOriginalPlusIntegral
                (originalSchedule
                  (errorSourceImageRepresentative later hd compatible rootCap target).1)
                (actualErrorImagePhysicalInput later hd compatible rootCap two f0 finite convention
                  target)
                ((laterErrorImageCandidateInput hd two f0 finite convention later compatible
                  rootCap target candidate).originalPlusQ)) ≤
            ∑ _candidate : Candidate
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
    exact (mul_le_mul_right (normalized.trans sumBound) _).trans
      (ofReal_epsilon_pow_mul_ofReal_le parameters.epsilon_positive small _ _)

/-- The attained first-error I1 assembly on the unchanged whole target,
with the original empty gain and the original `s` root loss. -/
theorem firstErrorImageClassIntegralRates_of_candidateRate
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (sameScales : parameters.scaleDimension = d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ 1)
    (smallThreshold : parameters.epsilon ≤ actualBoundedErrorSupportThreshold d parameters.L)
    (candidateRate : FirstErrorImageCandidateRate hd two f0 finite constants ell paymentWidth) :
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
      calc (∑ candidate : Candidate
              (actualFirstErrorAttainedRepresentative first rootCap target).1.molecule,
              candidateOriginalPlusIntegral
                (originalSchedule (actualFirstErrorAttainedRepresentative first rootCap target).1)
                (actualFirstErrorAttainedPhysicalInput first rootCap hd two f0 finite
                  InitialLinkBoundaryConvention.near target)
                ((firstErrorImageCandidateInput hd two f0 finite first rootCap target
                  candidate).originalPlusQ)) ≤
            ∑ _candidate : Candidate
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
    exact (mul_le_mul_right (normalized.trans sumBound) _).trans
      (ofReal_epsilon_pow_mul_ofReal_le parameters.epsilon_positive small _ _)

/-- The three actual image rates assembled together: the I1 contract at the
candidate-counted constants, from the three named per-candidate rates. -/
theorem actualImageClassIntegralRates_of_candidateRates
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (sameScales : parameters.scaleDimension = d)
    (logSmall : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (small : parameters.epsilon ≤ 1)
    (regularSmallThreshold : parameters.epsilon ≤ actualRegularSupportThreshold d parameters.L)
    (errorSmallThreshold : parameters.epsilon ≤ actualBoundedErrorSupportThreshold d parameters.L)
    (regularRate : RegularImageCandidateRate hd two f0 finite constants ell convention
      paymentWidth)
    (laterErrorRate : LaterErrorImageCandidateRate hd two f0 finite constants ell convention
      paymentWidth)
    (firstErrorRate : FirstErrorImageCandidateRate hd two f0 finite constants ell paymentWidth) :
    ActualImageClassIntegralRates hd two f0 finite
      (candidateCountedConstants parameters constants) ell convention paymentWidth where
  regular := regularImageClassIntegralRates_of_candidateRate hd two f0 finite constants ell
    convention paymentWidth widthNonnegative sameScales logSmall small regularSmallThreshold
    regularRate
  laterError := laterErrorImageClassIntegralRates_of_candidateRate hd two f0 finite constants ell
    convention paymentWidth widthNonnegative sameScales logSmall small errorSmallThreshold
    laterErrorRate
  firstError := firstErrorImageClassIntegralRates_of_candidateRate hd two f0 finite constants ell
    paymentWidth widthNonnegative sameScales logSmall small errorSmallThreshold firstErrorRate

end FamilyAssemblies

section UniformPackaging

/-- The fixed 10.4 size exponent at dimension d and layer count L. -/
def fixedProposition104SizeExponent (d L : ℕ) : ℕ :=
  L + ((10 * d) ^ 2) ^ L * (1 + 20 * d) + 2

private theorem proposition104SizeExponent_fixed (parameters : Proposition325Parameters)
    {d L : ℕ} (compatible : parameters.DimensionCompatible d) (sameL : parameters.L = L) :
    parameters.proposition104SizeExponent = fixedProposition104SizeExponent d L := by
  have sameDimension : parameters.scaleDimension = d := compatible
  unfold Proposition325Parameters.proposition104SizeExponent
    Proposition325Parameters.layerSizeExponent Proposition325Parameters.maximalLayerExponent
    fixedProposition104SizeExponent
  rw [sameDimension, sameL]

/-- The class-rate constants paying the actual candidate count at the fixed
dimension and layer count, before epsilon and the actual data. -/
def fixedCandidateCountedConstants (d L : ℕ)
    (constants : ClassIntegralRateConstants) : ClassIntegralRateConstants :=
  candidateCountAbsorbedConstants constants (2 * (fixedProposition104SizeExponent d L : ℝ))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

/-- The uniform per-candidate rate producer obligation (D2 of cc's review
decision `tmp/CC_FRONT_C8B109150_REVIEW_DECISION.json`): under exactly the
D1 hypotheses (the actual parameters, initial regularity, solution q,
Maxwellian bound, standing bound and the covered Before at ell), all
three actual per-candidate rates. The candidate PLUS integral is built
from f^A of the actual datum and the rate constants are fixed before it,
so the hypotheses are exactly what the Section 9.2 two-family RATE
producer consumes; nothing here proves it. -/
def UniformActualImageCandidateRateProducer (d L Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ)
    (constants : ClassIntegralRateConstants) (paymentWidth epsilon0 : ℝ) : Prop :=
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
        RegularImageCandidateRate hd two f0 finite constants ell convention paymentWidth ∧
          LaterErrorImageCandidateRate hd two f0 finite constants ell convention paymentWidth ∧
          FirstErrorImageCandidateRate hd two f0 finite constants ell paymentWidth

/-- The uniform packaging to the D1 producer: the per-candidate producer
under the D1 hypotheses yields the covered I1 producer with the standing
bound, at the fixed candidate-counted constants. The normalization
support thresholds come from the published actual regular and
bounded-error threshold theorems. -/
theorem earlierLayerActualCoveredClassRateStandingBoundProducer_of_uniformProducer
    (d L Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ)
    (constants : ClassIntegralRateConstants)
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (rateEpsilon0 : ℝ)
    (producer : UniformActualImageCandidateRateProducer d L Gamma hd T beta A B0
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
  exact actualImageClassIntegralRates_of_candidateRates hd two f0 finite constants ell convention
    paymentWidth widthNonnegative sameDimension logSmall smallOne
    (sameL.symm ▸ smallRegular) (sameL.symm ▸ smallError)
    regularRate laterErrorRate firstErrorRate

/-- The same production with the constants and the epsilon threshold
existentially packaged. -/
theorem exists_candidateCounted_earlierLayerActualCoveredClassRateStandingBoundProducer_of_uniformProducer
    (d L Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ)
    (constants : ClassIntegralRateConstants)
    (paymentWidth : ℝ) (widthNonnegative : 0 ≤ paymentWidth)
    (rateEpsilon0 : ℝ) (ratePositive : 0 < rateEpsilon0)
    (producer : UniformActualImageCandidateRateProducer d L Gamma hd T beta A B0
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
  · exact earlierLayerActualCoveredClassRateStandingBoundProducer_of_uniformProducer
      d L Gamma hd T beta A B0 constants paymentWidth widthNonnegative rateEpsilon0 producer

end UniformPackaging

end
end Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
