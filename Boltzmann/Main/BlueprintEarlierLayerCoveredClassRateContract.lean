module

public import Boltzmann.Estimates.BlueprintEarlierLayerClassRateContract
public import Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion

/-!
# I1's uniform producer contract on the actual covered factor family

This module adds the covered-family versions of the I1 producer heads
next to the legacy native ones, under the approved bridge-1 route A
(`tmp/CC_BRIDGE1_ROUTE_A_DECISION.json` and the inventory review
`tmp/CC_ROUTE_A_INVENTORY_REVIEW_DECISION.json`). The pointwise
Proposition 6.1 bounds live on the same actual covered factors that the
§9.2 two-family analysis consumes; the legacy native producer and its
uniform statement are unchanged and remain alongside.

The covered input carries ONLY strictly earlier estimates and the actual
AE readback of the literal covered recursion. No new premise beyond the
covered Before is introduced; the native recursion geometry is simply
not needed by the covered family. No constructor of this contract is
proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BlueprintEarlierLayerClassRateContract
open Boltzmann Boltzmann.Kinetic Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.Main BlueprintClassIntegralRateContract BlueprintNativeLayerRecursion
open BlueprintActualCoveredNativeLayerRecursion
open Section14ActualFNativePaperStep
noncomputable section

/-- I1 at fixed numerical choices, on the actual covered factor family.
The SAME final classical solution and actual initial datum appear in the
earlier covered bounds and the three actual image rates. All scalar
choices precede data, diameter and width. -/
def EarlierLayerActualCoveredClassRateProducer
    (d L Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ)
    (constants : ClassIntegralRateConstants) (tauMax epsilon0 : ℝ) : Prop :=
  ∀ (parameters : Proposition325Parameters),
    parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
    parameters.epsilon ≤ epsilon0 →
    (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| →
    (parameters.tau.1 : ℝ) ≤ tauMax → nativeGridTime parameters parameters.L ≤ T →
    ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
      (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
      (q : TimeDependentDensity d),
      TheoremOneClassicalInitialRegularity beta B0 f0 →
      FiniteIntervalClassicalBoltzmannSolution T f0 q →
      maxwellianEssSupBound beta A q T →
      ∀ (convention : InitialLinkBoundaryConvention)
        (ell : PositiveCumulantLayerIndex parameters.L),
        ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
        ActualImageClassIntegralRates hd two f0 finite constants ell convention tauMax

/-- The covered-family uniform statement: the constants and width bound
are fixed before the epsilon threshold; the latter precedes every actual
parameter, datum, solution and prefix. This is the open covered I1
production obligation, not a proven existence result. -/
def UniformEarlierLayerActualCoveredClassRateStatement
    (d L Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∃ constants : ClassIntegralRateConstants,
    ∃ tauMax : ℝ, 0 < tauMax ∧ tauMax < 1 ∧
      ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
        EarlierLayerActualCoveredClassRateProducer d L Gamma hd T beta A B0
          constants tauMax epsilon0

end
end Boltzmann.Estimates.BlueprintEarlierLayerClassRateContract
