module

public import Boltzmann.Estimates.BlueprintClassIntegralRateContract
public import Boltzmann.Estimates.BlueprintNativeLayerRecursion
public import Boltzmann.Main.TheoremOneClassicalStatement

/-!
# I1's uniform producer contract with the pinned earlier I3 prefix

The NATIVE interface fixes the full native class recursion, including its
zero/successor equations. Its `NativeProposition61Before ell` carries ONLY
strictly earlier estimates and the actual AE readback. We do not substitute
an arbitrary measurable sequence, a whole-layer induction hypothesis, the
legacy PaperBoltzmannSolution, or a pointwise bound on an AE representative.

The named producer is the shared §9.2 two-family analysis, consuming GAIN's
corrected Proposition 9.7 and the FRONT/NATIVE PLUS source and cutting bridges.
Its same-source fixed-payment analysis input remains open. The numerical
`tauMax` pays the rate while all physical clocks retain `parameters.tau`. No constructor of this contract is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BlueprintEarlierLayerClassRateContract
open Boltzmann Boltzmann.Kinetic Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.Main BlueprintClassIntegralRateContract BlueprintNativeLayerRecursion
open Section14ActualFNativePaperStep
noncomputable section

/-- I1 at fixed numerical choices. The SAME final classical solution and
actual initial datum appear in the earlier native bounds and the three
actual image rates. All scalar choices precede data, diameter and width. -/
def EarlierLayerActualClassRateProducer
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
      ∀ (geometry : NativeRecursionGeometry parameters)
        (convention : InitialLinkBoundaryConvention)
        (ell : PositiveCumulantLayerIndex parameters.L),
        NativeProposition61Before parameters geometry hd two f0 finite beta q ell.1 →
        ActualImageClassIntegralRates hd two f0 finite constants ell convention tauMax

/-- The constants and width bound are fixed before the epsilon threshold;
the latter precedes every actual parameter, datum, solution and prefix.
This is the open I1 production obligation, not a proven existence result. -/
def UniformEarlierLayerActualClassRateStatement
    (d L Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∃ constants : ClassIntegralRateConstants,
    ∃ tauMax : ℝ, 0 < tauMax ∧ tauMax < 1 ∧
      ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
        EarlierLayerActualClassRateProducer d L Gamma hd T beta A B0
          constants tauMax epsilon0

end
end Boltzmann.Estimates.BlueprintEarlierLayerClassRateContract
