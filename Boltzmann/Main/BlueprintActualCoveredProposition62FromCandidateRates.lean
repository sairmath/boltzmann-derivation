module

public import Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
public import Boltzmann.Estimates.BlueprintProposition62FromClassRates
public import Boltzmann.Main.BlueprintActualCoveredTheoremOneContract
public import Boltzmann.Main.Proposition518Equation579ClassicalInitialDensityCumulantConsumer

/-!
# Covered Proposition 6.2 from the D2 uniform candidate-rate producer

The bridge-1 route A P6.2 composition, revised per cc's review decision
D2 (`tmp/CC_FRONT_C8B109150_REVIEW_DECISION.json`): the covered
`BlueprintActualCoveredProposition62` is produced from the D2 uniform
per-candidate producer (`UniformActualImageCandidateRateProducer`), under
exactly the D1 hypotheses — the actual parameters, initial regularity,
solution q, Maxwellian bound, standing bound and the covered Before at
ell. The chain per layer is: the D2 producer gives the three
per-candidate rates; the H1/H2 glue assembles
`ActualImageClassIntegralRates` at the candidate-counted constants (the
D1 producer); the published conditional Proposition 6.2 theorems convert
those rates into (6.3) and (6.4), with the initial spatial density bound
read off the same solution and Maxwellian bound. No rate is proved in
this module.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualCoveredProposition62FromCandidateRates

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Boltzmann.Estimates Boltzmann.Kinetic
open Boltzmann.Estimates.BlueprintClassIntegralRateContract
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open Boltzmann.Estimates.BlueprintEarlierLayerClassRateStandingBoundContract
open BlueprintActualCoveredNativeLayerRecursion BlueprintNativeLayerRecursion
open Boltzmann.Estimates.BlueprintProposition62FromClassRates
open scoped ENNReal BigOperators

noncomputable section

/-- The covered Proposition 6.2 at one numerical payment width, with the
actual (6.3)--(6.4) produced from the D2 uniform per-candidate producer
under the D1 hypotheses. The atom smallness and error hierarchy are
stated on the producer's own constants; the candidate-count absorption
keeps them. -/
theorem exists_pos_blueprintActualCoveredProposition62_atPaymentWidth_of_uniformCandidateRateProducer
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
    (producer : UniformActualImageCandidateRateProducer d L Gamma hd T beta A B0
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
  have d1 := earlierLayerActualCoveredClassRateStandingBoundProducer_of_uniformProducer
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

end
end Boltzmann.Main.BlueprintActualCoveredProposition62FromCandidateRates
