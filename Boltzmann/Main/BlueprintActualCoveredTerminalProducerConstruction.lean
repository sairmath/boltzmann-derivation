module

public import Boltzmann.Main.BlueprintActualTerminalProducers
public import Boltzmann.Main.BlueprintActualCoveredTheoremOneContract
public import Boltzmann.Main.BlueprintActualCumulantBridge

/-!
# The necessary actual terminal producer record, covered-family version

Bridge-1 route-A covered companions of the page-62 constructor and the
terminal producer record assembly (`tmp/CC_BRIDGE1_ROUTE_A_DECISION.json`,
review `tmp/CC_ROUTE_A_INVENTORY_REVIEW_DECISION.json`). The same
Chapter-5 and scalar producers supply the epsilon threshold; the covered
Through, covered actual Proposition 6.2 at Delta and actual Proposition
6.3 remain explicit inputs: this assembly does not produce those
estimates. The legacy native constructors are unchanged and remain
alongside.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualTerminalProducerConstruction

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Kinetic
open Boltzmann.Estimates Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainActualFamily BlueprintNativeLayerRecursion
open Section14ActualFNativePaperStep
open BlueprintActualTensorOverlapBridges BlueprintActualCumulantBridge BlueprintActualScalarAllocation
open BlueprintActualCoveredNativeLayerRecursion Section14ActualCompletePointwiseCoveredNativeRecursion
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- The actual COVERED page-62 record for the same finite classical
solution, terminal factor, constructed cumulant and terminal clock. Its
three fields consume exactly the actual covered Step-3, Step-4 and the
unchanged Step-5 endpoints. Covered Through and terminal capped (6.3)
remain the corresponding fields' inputs. -/
theorem actualCoveredPageSixtyTwoBridges_of_finiteClassical
    {d : ℕ} {parameters : Proposition325Parameters}
    {hd : 2 ≤ d}
    {two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n}
    {f0 : OneParticleProbabilityDensity d} {finite : ∀ phase, f0 phase ≠ ⊤}
    {T beta A C14 : ℝ} {q : TimeDependentDensity d}
    (positiveBeta : 0 < beta) (nonnegativeA : 0 ≤ A)
    (finiteSol : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (maxwellian : maxwellianEssSupBound beta A q T)
    (timeIn : (parameters.finalTime : ℝ) ∈ Set.Icc 0 T) :
    BlueprintActualCoveredPageSixtyTwoBridges parameters hd two f0 finite beta A C14 q := by
  refine { tensorFrom61 := ?_, cumulantsFrom63 := ?_, excludedOverlap := ?_ }
  · intro covered s positiveS cap
    exact coveredTensorFrom61_actualEndpoint positiveBeta nonnegativeA finiteSol maxwellian
      timeIn covered s positiveS cap
  · intro covered capped s positiveS cap
    exact coveredCumulantsFrom63_actualEndpoint positiveBeta nonnegativeA finiteSol maxwellian
      timeIn covered capped s positiveS cap
  · intro s positiveS cap
    exact excludedOverlap_actualEndpoint hd positiveBeta nonnegativeA finiteSol maxwellian
      timeIn s positiveS cap

/-- Fill the already-produced fields of the SAME actual COVERED terminal
record, uniformly after fixing the numerical scales. Only the three
still-unproduced covered and Chapter-6 estimates are supplied by their
own producers. -/
theorem exists_pos_blueprintActualCoveredTerminalProducers_fixedPaymentWidth
    (d L Gamma : ℕ) (paymentWidth : PositiveLayerWidth) (beta A C14 : ℝ)
    (hd : 2 ≤ d) (positiveLayers : 1 ≤ L)
    (paymentSmall : (paymentWidth.1 : ℝ) < 1)
    (positiveBeta : 0 < beta) (nonnegativeA : 0 ≤ A) (positiveC14 : 0 < C14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters)
        (compatible : parameters.DimensionCompatible d),
        parameters.L = L → parameters.Gamma = Gamma → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
          (T : ℝ) (q : TimeDependentDensity d),
          FiniteIntervalClassicalBoltzmannSolution T f0 q →
          maxwellianEssSupBound beta A q T →
          (parameters.finalTime : ℝ) ∈ Set.Icc 0 T →
          ∀ convention : InitialLinkBoundaryConvention,
            ActualCoveredProposition61Through parameters hd two f0 finite beta q parameters.L →
            BlueprintActualCoveredProposition62 parameters hd two f0 finite beta C14 q paymentWidth →
            BlueprintActualProposition63 parameters hd f0 →
              BlueprintActualCoveredTerminalProducers parameters hd two f0 finite
                compatible convention beta A C14 q paymentWidth := by
  let rho : ℝ≥0∞ := ENNReal.ofReal A * gaussianMass (2 * beta) d
  have rhoFinite : rho ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (gaussianMass_ne_top (by positivity : 0 < 2 * beta) d)
  obtain ⟨epsilonChapter5, positiveChapter5, chapter5⟩ :=
    exists_pos_actualChapter5Family_fixedScales d L Gamma rho hd rhoFinite
  obtain ⟨epsilonScalar, positiveScalar, scalar⟩ :=
    exists_pos_blueprintActualScalarAllocation_fixedPaymentWidth
      d L paymentWidth beta A C14 hd positiveLayers paymentSmall positiveBeta positiveC14
  refine ⟨min epsilonChapter5 epsilonScalar, lt_min positiveChapter5 positiveScalar, ?_⟩
  intro parameters compatible sameL sameGamma small two f0 finite
    T q finiteSol maxwellian timeIn convention covered proposition62 proposition63
  have smallChapter5 : parameters.epsilon ≤ epsilonChapter5 := small.trans (min_le_left _ _)
  have smallScalar : parameters.epsilon ≤ epsilonScalar := small.trans (min_le_right _ _)
  have nonnegativeT : 0 ≤ T := parameters.finalTime.2.trans timeIn.2
  have spatial : AESpatialDensityBound (fun phase => f0 phase) rho :=
    aeSpatialDensityBound_initial_of_finiteIntervalClassicalSolution_maxwellianEssSupBound
      nonnegativeT f0 finiteSol maxwellian
  exact {
    chapter5 := chapter5 parameters compatible sameL sameGamma smallChapter5 two f0 finite spatial convention
    proposition61 := covered
    proposition62 := proposition62
    proposition63 := proposition63
    page62 := actualCoveredPageSixtyTwoBridges_of_finiteClassical positiveBeta nonnegativeA
      finiteSol maxwellian timeIn
    scalarAllocation := fun s _positiveS cap => scalar parameters compatible sameL smallScalar s cap }

end
end Boltzmann.Main.BlueprintActualTerminalProducerConstruction
