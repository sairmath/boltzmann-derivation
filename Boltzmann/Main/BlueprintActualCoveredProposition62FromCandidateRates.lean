import Boltzmann.Estimates.BlueprintProposition62FromCandidateRates
import Boltzmann.Main.BlueprintActualCoveredTheoremOneContract

/-!
# Covered Proposition 6.2 from the uniform candidate-rate producer

The bridge-1 route A retargeting of the P6.2 composition: the published
conditional (6.3)--(6.4) at one numerical payment width, packaged as the
covered-family `BlueprintActualCoveredProposition62`. The earlier input
is `ActualCoveredProposition61Before` on the same actual covered factors
that the Section 9.2 two-family analysis consumes; the legacy native
composition remains alongside. The class rates are still produced from
the named uniform per-candidate producer
(`UniformActualImageCandidateRateProducer`); the covered Before is a
hypothesis of the packaged statement, not of the rate production. No
rate is proved in this module.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualCoveredProposition62FromCandidateRates

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Boltzmann.Estimates Boltzmann.Kinetic
open Boltzmann.Estimates.BlueprintClassIntegralRateContract
open Boltzmann.Estimates.BlueprintActualImageClassRateAssembly
open Boltzmann.Estimates.BlueprintProposition62FromCandidateRates
open scoped ENNReal BigOperators

noncomputable section

/-- The covered Proposition 6.2 at one numerical payment width, with the
actual (6.3)--(6.4) produced from the named uniform per-candidate
producer. The atom smallness and error hierarchy are stated on the
producer's own constants; the candidate-count absorption keeps them. -/
theorem exists_pos_blueprintActualCoveredProposition62_atPaymentWidth_of_uniformCandidateRateProducer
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
          (f0 : OneParticleProbabilityDensity d) (_finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) spatialBound →
          ∀ (beta : ℝ) (q : TimeDependentDensity d),
            BlueprintActualCoveredProposition62 parameters hd two f0 _finite beta C14 q
              (⟨⟨paymentWidth, paymentPositive.le⟩, paymentPositive⟩ : PositiveLayerWidth) := by
  obtain ⟨thresholds, positive, both⟩ :=
    exists_pos_equation63_and_equation64_atPaymentWidth_of_uniformCandidateRateProducer
      d L hd spatialBound spatialFinite constants tauMax C14 tauMaxPositive tauMaxSmall c14Positive
      atomSmall63 atomSmall64 hierarchy paymentWidth paymentPositive paymentBound rateEpsilon0
      ratePositive producer
  refine ⟨thresholds, positive, ?_⟩
  intro parameters compatible sameL small logSmall widthBound two f0 _finite spatial beta q ell
    _coveredBefore
  exact both parameters compatible sameL small logSmall widthBound two f0 _finite spatial ell

end
end Boltzmann.Main.BlueprintActualCoveredProposition62FromCandidateRates
