module

public import Boltzmann.Main.BlueprintEarlierLayerCoveredClassRateContract
public import Boltzmann.Main.Section14CoveredSameRepresentativeStandingBound

/-!
# The covered I1 producer head with the standing bound (D1)

Per cc's review decision D1 (`tmp/CC_FRONT_C8B109150_REVIEW_DECISION.json`):
the covered I1 producer head gains the standing hypothesis

  `∀ t ∈ paperSolutionTimeInterval T,
    BolNormBounded beta (q t)
      (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal`

whose constant depends only on `beta, T, A, B0, d` and is fixed before
`epsilon0`. HUB's published rate pieces (for example the velocity tail)
need exactly this bound in addition to the covered Before, and it is not
AE-invariant: it holds for the SAME covered representative
(`theoremOneClassical_exists_sameRepresentative_standingBolBound_leadingComparison`,
main `13f77d88c`), which is the solution the T1 assembly instantiates.
The legacy native head and the route-A covered head are unchanged and
remain alongside. No constructor of this contract is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.BlueprintEarlierLayerClassRateStandingBoundContract

open Boltzmann Boltzmann.Kinetic Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.Main BlueprintClassIntegralRateContract BlueprintNativeLayerRecursion
open BlueprintActualCoveredNativeLayerRecursion
open Section14ActualFNativePaperStep

noncomputable section

/-- I1 at fixed numerical choices, on the actual covered factor family,
with the standing bound. The SAME final classical solution and actual
initial datum appear in the earlier covered bounds, the standing bound
and the three actual image rates. All scalar choices precede data,
diameter and width. -/
def EarlierLayerActualCoveredClassRateStandingBoundProducer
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
      (∀ t ∈ paperSolutionTimeInterval T,
        BolNormBounded beta (q t)
          (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
      ∀ (convention : InitialLinkBoundaryConvention)
        (ell : PositiveCumulantLayerIndex parameters.L),
        ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
        ActualImageClassIntegralRates hd two f0 finite constants ell convention tauMax

/-- The covered-family uniform statement with the standing bound: the
constants and width bound are fixed before the epsilon threshold; the
latter precedes every actual parameter, datum, solution and prefix.
This is the open covered I1 production obligation that HUB's rate
targets; it is not a proven existence result. -/
def UniformEarlierLayerActualCoveredClassRateStandingBoundStatement
    (d L Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∃ constants : ClassIntegralRateConstants,
    ∃ tauMax : ℝ, 0 < tauMax ∧ tauMax < 1 ∧
      ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
        EarlierLayerActualCoveredClassRateStandingBoundProducer d L Gamma hd T beta A B0
          constants tauMax epsilon0

end
end Boltzmann.Estimates.BlueprintEarlierLayerClassRateStandingBoundContract
