import Boltzmann.Estimates.BlueprintProposition62FromClassRates
import Boltzmann.Estimates.BlueprintActualImageClassRateAssembly

/-!
# Proposition 6.2 composition preparation: (6.3)/(6.4) from the uniform candidate-rate producer

This module instantiates the named rate premises of
`BlueprintProposition62FromClassRates` against the class rates assembled
from the named uniform per-candidate Section 9.2 producer
(`UniformActualImageCandidateRateProducer`). The chain is:

1. the per-candidate producer (named premise, NOT proved anywhere in this
   module) yields, at the fixed candidate-counted constants and one
   numerical payment width, the three actual image class rates
   (`exists_epsilon0_actualImageClassIntegralRates_fixedCandidateCounted_of_uniformProducer`);
2. the published conditional Proposition 6.2 theorems consume those rates:
   the `E_H` coherent-cumulant integral is already bounded by the whole-Q
   image integral sums and the regular/error grouping in main
   (`Section6ActualCumulantIntegralSum`, `Section6ActualFirstErrorIntegralSum`,
   `Section6ActualFirstLayerErrorIntegralSum` and the counted class-rate
   groupings), leaving only the scalar double-sum absorption, which the
   conditional theorems perform at fixed scales.

The result is equations (6.3) and (6.4) at one numerical payment width
`paymentWidth <= tauMax`, with one epsilon threshold fixed before the
physical width, the actual data and the candidates. The physical-tau
versions are the separate uniform-time (UT) interface step; this module
does not identify the numerical width with the physical layer width, and
it proves no rate itself.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BlueprintProposition62FromCandidateRates

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open Section6InitialGainCountingBounds BlueprintClassIntegralRateContract
open BlueprintActualImageClassRateAssembly
open scoped ENNReal BigOperators

noncomputable section

/-- Conditional equation (6.3) at one numerical payment width, with the
actual regular class rate produced from the named uniform per-candidate
producer. The atom smallness and the error hierarchy are stated on the
producer's own constants; the candidate-count absorption keeps them. -/
theorem exists_pos_equation63_atPaymentWidth_of_uniformCandidateRateProducer
    (d L : ℕ) (hd : 2 ≤ d) (spatialBound : ℝ≥0∞) (spatialFinite : spatialBound ≠ ⊤)
    (constants : ClassIntegralRateConstants) (tauMax C14 : ℝ)
    (tauMaxPositive : 0 < tauMax) (c14Positive : 0 < C14)
    (atomSmall : ((3125 * 2 ^ 33 : ℝ) * constants.C) * tauMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (hierarchy : 1 / C14 < 1 / (5 * constants.C13))
    (paymentWidth : ℝ) (paymentPositive : 0 < paymentWidth)
    (paymentBound : paymentWidth ≤ tauMax)
    (rateEpsilon0 : ℝ) (ratePositive : 0 < rateEpsilon0)
    (producer : UniformActualImageCandidateRateProducer d L hd constants paymentWidth
      rateEpsilon0) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        (parameters.tau.1 : ℝ) ≤ tauMax →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) spatialBound →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L)
            (H : Finset ℕ), H.Nonempty → (∀ label ∈ H, 1 ≤ label) →
              H.card ≤ parameters.A ell.1 →
              let actual := Section5ActualResidualFamilyIteration.actualConstructedLayerState
                parameters hd two (fun point => (f0 point).toReal)
                (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) ell.1
              (∫⁻ root : LabelConfiguration d H,
                ENNReal.ofReal |actual.2.coherent.value H root|) ≤
                ENNReal.ofReal (parameters.epsilon ^
                  (initialLinkUpsilon d / 3 + (H.card : ℝ) / C14)) := by
  obtain ⟨rateThreshold, rateThresholdPositive, rates⟩ :=
    exists_epsilon0_actualImageClassIntegralRates_fixedCandidateCounted_of_uniformProducer
      d L hd constants paymentWidth paymentPositive.le rateEpsilon0 ratePositive producer
  obtain ⟨sumThreshold, sumPositive, sumBound⟩ :=
    BlueprintProposition62FromClassRates.exists_pos_actualClassRates_imply_equation63_atPaymentWidth_fixedScales
      d L spatialBound hd spatialFinite (fixedCandidateCountedConstants d L constants) tauMax C14
      tauMaxPositive c14Positive atomSmall hierarchy
  refine ⟨min rateThreshold sumThreshold, lt_min rateThresholdPositive sumPositive, ?_⟩
  intro parameters compatible sameL small logSmall widthBound two f0 finite spatial ell
    H nonempty positiveH cap
  exact sumBound parameters compatible sameL (small.trans (min_le_right _ _)) logSmall widthBound
    paymentWidth paymentPositive paymentBound two f0 finite spatial
    InitialLinkBoundaryConvention.near ell
    (rates parameters compatible sameL (small.trans (min_le_left _ _)) logSmall two f0 finite
      InitialLinkBoundaryConvention.near ell).regular
    H nonempty positiveH cap

/-- Conditional equation (6.4) at one numerical payment width, with both
actual exceptional class rates produced from the named uniform
per-candidate producer. -/
theorem exists_pos_equation64_atPaymentWidth_of_uniformCandidateRateProducer
    (d L : ℕ) (hd : 2 ≤ d) (spatialBound : ℝ≥0∞) (spatialFinite : spatialBound ≠ ⊤)
    (constants : ClassIntegralRateConstants) (tauMax : ℝ)
    (tauMaxPositive : 0 < tauMax) (tauMaxSmall : tauMax < 1)
    (atomSmall : ((3125 * 2 ^ 33 : ℝ) * constants.C) * tauMax ^ (1 / 180 : ℝ) ≤ 1 / 2)
    (paymentWidth : ℝ) (paymentPositive : 0 < paymentWidth)
    (paymentBound : paymentWidth ≤ tauMax)
    (rateEpsilon0 : ℝ) (ratePositive : 0 < rateEpsilon0)
    (producer : UniformActualImageCandidateRateProducer d L hd constants paymentWidth
      rateEpsilon0) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        (parameters.tau.1 : ℝ) ≤ tauMax →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (_finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) spatialBound →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L)
            (s : ℕ), 1 ≤ s → s ≤ parameters.A ell.1 →
              (∫⁻ head : Configuration d s,
                ENNReal.ofReal |Section5ActualConstructedErrorFamily.actualConstructedFirstErrorFamily
                  parameters hd two f0 ell.1 s head|) ≤
                ENNReal.ofReal (paymentWidth ^ ((parameters.Lambda ell.1 : ℝ) / 10)) := by
  obtain ⟨rateThreshold, rateThresholdPositive, rates⟩ :=
    exists_epsilon0_actualImageClassIntegralRates_fixedCandidateCounted_of_uniformProducer
      d L hd constants paymentWidth paymentPositive.le rateEpsilon0 ratePositive producer
  obtain ⟨sumThreshold, sumPositive, sumBound⟩ :=
    BlueprintProposition62FromClassRates.exists_pos_actualClassRates_imply_equation64_atPaymentWidth_fixedScales
      d L spatialBound hd spatialFinite (fixedCandidateCountedConstants d L constants) tauMax
      tauMaxPositive tauMaxSmall atomSmall
  refine ⟨min rateThreshold sumThreshold, lt_min rateThresholdPositive sumPositive, ?_⟩
  intro parameters compatible sameL small logSmall widthBound two f0 _finite spatial ell
    s positiveS cap
  exact sumBound parameters compatible sameL (small.trans (min_le_right _ _)) logSmall widthBound
    paymentWidth paymentPositive paymentBound two f0 _finite spatial
    InitialLinkBoundaryConvention.near ell
    (rates parameters compatible sameL (small.trans (min_le_left _ _)) logSmall two f0 _finite
      InitialLinkBoundaryConvention.near ell).laterError
    (rates parameters compatible sameL (small.trans (min_le_left _ _)) logSmall two f0 _finite
      InitialLinkBoundaryConvention.near ell).firstError
    s positiveS cap

/-- The Proposition 6.2 pair (6.3)/(6.4) at one numerical payment width
from the named uniform per-candidate producer, with one common epsilon
threshold, one common spatial bound and the SAME class rates. -/
theorem exists_pos_equation63_and_equation64_atPaymentWidth_of_uniformCandidateRateProducer
    (d L : ℕ) (hd : 2 ≤ d) (spatialBound : ℝ≥0∞) (spatialFinite : spatialBound ≠ ⊤)
    (constants : ClassIntegralRateConstants) (tauMax C14 : ℝ)
    (tauMaxPositive : 0 < tauMax) (tauMaxSmall : tauMax < 1) (c14Positive : 0 < C14)
    (atomSmall63 : ((3125 * 2 ^ 33 : ℝ) * constants.C) * tauMax ^ (1 / 9 : ℝ) ≤ 1 / 2)
    (atomSmall64 : ((3125 * 2 ^ 33 : ℝ) * constants.C) * tauMax ^ (1 / 180 : ℝ) ≤ 1 / 2)
    (hierarchy : 1 / C14 < 1 / (5 * constants.C13))
    (paymentWidth : ℝ) (paymentPositive : 0 < paymentWidth)
    (paymentBound : paymentWidth ≤ tauMax)
    (rateEpsilon0 : ℝ) (ratePositive : 0 < rateEpsilon0)
    (producer : UniformActualImageCandidateRateProducer d L hd constants paymentWidth
      rateEpsilon0) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
        (parameters.tau.1 : ℝ) ≤ tauMax →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) spatialBound →
          ∀ (ell : PositiveCumulantLayerIndex parameters.L),
            (∀ (H : Finset ℕ), H.Nonempty → (∀ label ∈ H, 1 ≤ label) →
              H.card ≤ parameters.A ell.1 →
              let actual := Section5ActualResidualFamilyIteration.actualConstructedLayerState
                parameters hd two (fun point => (f0 point).toReal)
                (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) ell.1
              (∫⁻ root : LabelConfiguration d H,
                ENNReal.ofReal |actual.2.coherent.value H root|) ≤
                ENNReal.ofReal (parameters.epsilon ^
                  (initialLinkUpsilon d / 3 + (H.card : ℝ) / C14))) ∧
            (∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A ell.1 →
              (∫⁻ head : Configuration d s,
                ENNReal.ofReal |Section5ActualConstructedErrorFamily.actualConstructedFirstErrorFamily
                  parameters hd two f0 ell.1 s head|) ≤
                ENNReal.ofReal (paymentWidth ^ ((parameters.Lambda ell.1 : ℝ) / 10))) := by
  obtain ⟨threshold63, positive63, bound63⟩ :=
    exists_pos_equation63_atPaymentWidth_of_uniformCandidateRateProducer
      d L hd spatialBound spatialFinite constants tauMax C14 tauMaxPositive c14Positive
      atomSmall63 hierarchy paymentWidth paymentPositive paymentBound rateEpsilon0 ratePositive
      producer
  obtain ⟨threshold64, positive64, bound64⟩ :=
    exists_pos_equation64_atPaymentWidth_of_uniformCandidateRateProducer
      d L hd spatialBound spatialFinite constants tauMax tauMaxPositive tauMaxSmall atomSmall64
      paymentWidth paymentPositive paymentBound rateEpsilon0 ratePositive producer
  refine ⟨min threshold63 threshold64, lt_min positive63 positive64, ?_⟩
  intro parameters compatible sameL small logSmall widthBound two f0 finite spatial ell
  exact ⟨bound63 parameters compatible sameL (small.trans (min_le_left _ _)) logSmall widthBound
      two f0 finite spatial ell,
    bound64 parameters compatible sameL (small.trans (min_le_right _ _)) logSmall widthBound
      two f0 finite spatial ell⟩

end
end Boltzmann.Estimates.BlueprintProposition62FromCandidateRates
