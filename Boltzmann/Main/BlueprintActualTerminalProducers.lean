module

public import Boltzmann.Main.BlueprintActualCumulantBridge
public import Boltzmann.Main.BlueprintActualScalarAllocation
public import Boltzmann.Main.Proposition518Equation579ClassicalInitialDensityCumulantConsumer

/-!
# The necessary actual terminal producer record

For the positive-time I4 parameter family, the fixed dimension, layer count,
Gamma, numerical payment width Delta, beta, amplitude and C14 precede the
epsilon threshold. The existing Chapter-5 and scalar producers supply that
threshold before the actual parameters, initial density, solution and time.

The same finite classical solution and its original Maxwellian bound give
the initial spatial bound, with exactly ofReal(A) * gaussianMass(2*beta,d).
The actual page-62 constructor supplies the three terminal row bridges.
Native Through, actual Proposition 6.2 at Delta and actual Proposition 6.3
remain explicit inputs: this record assembly does not produce those estimates.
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
open BlueprintActualCumulantBridge BlueprintActualScalarAllocation
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- Fill the already-produced fields of the SAME actual terminal record,
uniformly after fixing the numerical scales. Only the three still-unproduced
native and Chapter-6 estimates are supplied by their own producers. -/
theorem exists_pos_blueprintActualTerminalProducers_fixedPaymentWidth
    (d L Gamma : ℕ) (paymentWidth : PositiveLayerWidth) (beta A C14 : ℝ)
    (hd : 2 ≤ d) (positiveLayers : 1 ≤ L)
    (paymentSmall : (paymentWidth.1 : ℝ) < 1)
    (positiveBeta : 0 < beta) (nonnegativeA : 0 ≤ A) (positiveC14 : 0 < C14) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters)
        (compatible : parameters.DimensionCompatible d),
        parameters.L = L → parameters.Gamma = Gamma → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (geometry : NativeRecursionGeometry parameters)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
          (T : ℝ) (q : TimeDependentDensity d),
          FiniteIntervalClassicalBoltzmannSolution T f0 q →
          maxwellianEssSupBound beta A q T →
          (parameters.finalTime : ℝ) ∈ Set.Icc 0 T →
          ∀ convention : InitialLinkBoundaryConvention,
            NativeProposition61Through parameters geometry hd two f0 finite beta q parameters.L →
            BlueprintActualProposition62 parameters geometry hd two f0 finite beta C14 q paymentWidth →
            BlueprintActualProposition63 parameters hd f0 →
              BlueprintActualTerminalProducers parameters geometry hd two f0 finite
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
  intro parameters compatible sameL sameGamma small two geometry f0 finite
    T q finiteSol maxwellian timeIn convention native proposition62 proposition63
  have smallChapter5 : parameters.epsilon ≤ epsilonChapter5 := small.trans (min_le_left _ _)
  have smallScalar : parameters.epsilon ≤ epsilonScalar := small.trans (min_le_right _ _)
  have nonnegativeT : 0 ≤ T := parameters.finalTime.2.trans timeIn.2
  have spatial : AESpatialDensityBound (fun phase => f0 phase) rho :=
    aeSpatialDensityBound_initial_of_finiteIntervalClassicalSolution_maxwellianEssSupBound
      nonnegativeT f0 finiteSol maxwellian
  exact {
    chapter5 := chapter5 parameters compatible sameL sameGamma smallChapter5 two f0 finite spatial convention
    proposition61 := native
    proposition62 := proposition62
    proposition63 := proposition63
    page62 := actualPageSixtyTwoBridges_of_finiteClassical positiveBeta nonnegativeA
      finiteSol maxwellian timeIn
    scalarAllocation := fun s _positiveS cap => scalar parameters compatible sameL smallScalar s cap }

end
end Boltzmann.Main.BlueprintActualTerminalProducerConstruction
