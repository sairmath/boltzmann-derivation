module

public import Boltzmann.Estimates.Section6FirstErrorAttainedIntegralGrouping
public import Boltzmann.HardSphere.Section5ActualMeasurableLayerApproximation

/-!
# I1: the missing rates on the three actual class images

These are producer obligations, not estimates proved in this module.
The regular and later-error representatives retain the author-corrected
initial gain; the first-error image is the already proved empty-gain image.
In every case `m` and `rho` are read from the SAME attained representative.
The numerical `paymentWidth` defaults to the original physical width.
An explicit fixed payment width changes only the scalar bound, never the
actual source, its parameters or its input clocks.
The exceptional root loss uses the physical particle count `s`, not the
logarithmic root-count exponent used in Proposition 7.2.

The §9.2 two-family rate producer, corrected Proposition 9.7, PLUS
Propositions 7.5/8.18 and the strictly earlier-layer I3 induction are the
named upstream obligations. Uniform existence of the constants and epsilon
threshold will use the NATIVE I3 contract; it is not asserted here from an
arbitrary measurable representative or from these rate predicates alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BlueprintClassIntegralRateContract
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section5ActualFirstErrorWholeBound Section5ActualMeasurableLayerApproximation
open Section6InitialGainImageIntegralGrouping Section6FirstErrorAttainedIntegralGrouping
open scoped ENNReal BigOperators
noncomputable section

/-- These constants must be chosen before epsilon and the actual data.
`K` is the analytic logarithmic exponent, before class multiplicities. -/
structure ClassIntegralRateConstants where
  C : ℝ
  C_positive : 0 < C
  K : ℝ
  K_nonnegative : 0 ≤ K
  C13 : ℝ
  C13_positive : 0 < C13
  D : ℝ
  D_nonnegative : 0 ≤ D

/-- The original per-class regular rate, including the atom-free term. -/
def regularClassRate (constants : ClassIntegralRateConstants)
    (d : ℕ) (epsilon tau : ℝ) (m rho : ℕ) : ℝ :=
  epsilon ^ (2 * initialLinkUpsilon d / 5) *
    (constants.C * tau ^ (1 / 9 : ℝ)) ^ m *
    (|Real.log epsilon| ^ constants.K * epsilon ^ (1 / (5 * constants.C13))) ^ rho

/-- The exceptional root loss is charged exactly once at the true count. -/
def errorClassRate (constants : ClassIntegralRateConstants)
    (d : ℕ) (epsilon tau : ℝ) (m rho s : ℕ) : ℝ :=
  regularClassRate constants d epsilon tau m rho * epsilon ^ (-constants.D * (s : ℝ))

variable {parameters : Proposition325Parameters} {d : ℕ}
  (hd : 2 ≤ d)
  (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
  (constants : ClassIntegralRateConstants)
  (ell : PositiveCumulantLayerIndex parameters.L)
  (convention : InitialLinkBoundaryConvention)

/-- Regular I1 on the actual finite gain-class image. This changes neither
the whole Q, its clocks, the initial law nor the selected representative. -/
def RegularImageClassIntegralRates
    (paymentWidth : ℝ := (parameters.tau.1 : ℝ)) : Prop :=
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  ∀ (H : Finset ℕ), H.Nonempty → (∀ label ∈ H, 1 ≤ label) →
    ∀ (cap : H.card ≤ parameters.A ell.1)
      (target : ↥(fullSourceTargetImage cap)),
      let profile := regularImageProfile cap target
      (∫⁻ root : LabelConfiguration d H,
        fullSourceImageWholeGeometricMajorant cap hd parameters.epsilon_positive
          parameters.tau fA (fun _ _ _ => convention) target root) ≤
        ENNReal.ofReal (regularClassRate constants d parameters.epsilon
          paymentWidth profile.1 profile.2)

/-- Exceptional I1 at layers at least two, with the actual appended whole,
gain and physical profile. The support `Lambda <= m + 1` is already proved
by `errorImageProfile_clusterCap_le_atoms_add_one`, not assumed as a rate. -/
def LaterErrorImageClassIntegralRates
    (paymentWidth : ℝ := (parameters.tau.1 : ℝ)) : Prop :=
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  ∀ (later : 2 ≤ ell.1) (compatible : parameters.DimensionCompatible d)
    (s : ℕ), 1 ≤ s → ∀ (cap : s ≤ parameters.A ell.1)
      (target : ↥(identitySourceTargetImage later hd compatible cap)),
      let profile := errorImageProfile later hd compatible cap target
      (∫⁻ head : Configuration d s,
        errorSourceImageWholeGeometricMajorant later hd compatible cap
          parameters.epsilon_positive parameters.tau fA
            (fun _ _ _ => convention) target head) ≤
        ENNReal.ofReal (errorClassRate constants d parameters.epsilon
          paymentWidth profile.1 profile.2 s)

/-- First-layer I1 only on the actual attained full image; the unchanged
whole target is zero off this image. Its true root count is again `s`. -/
def FirstErrorImageClassIntegralRates
    (paymentWidth : ℝ := (parameters.tau.1 : ℝ)) : Prop :=
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  ∀ (first : ell.1 = 1) (s : ℕ), 1 ≤ s →
    ∀ (cap : s ≤ parameters.A ell.1)
      (target : ↥(firstErrorAttainedTargetImage first cap)),
      let profile := firstErrorAttainedProfile first cap target
      (∫⁻ head : Configuration d s,
        firstErrorTargetWholeMajorant first hd parameters.epsilon_positive
          parameters.tau fA cap target.1 head) ≤
        ENNReal.ofReal (errorClassRate constants d parameters.epsilon
          paymentWidth profile.1 profile.2 s)

/-- The three actual analytic producer obligations at one layer.
This structure has no unconditional constructor. In particular it does
not supply Proposition 6.3, the truncation-error estimate. -/
structure ActualImageClassIntegralRates
    (paymentWidth : ℝ := (parameters.tau.1 : ℝ)) : Prop where
  regular : RegularImageClassIntegralRates hd two f0 finite constants ell convention paymentWidth
  laterError : LaterErrorImageClassIntegralRates hd two f0 finite constants ell convention paymentWidth
  firstError : FirstErrorImageClassIntegralRates hd two f0 finite constants ell paymentWidth

end
end Boltzmann.Estimates.BlueprintClassIntegralRateContract
