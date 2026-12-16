module

public import Boltzmann.Main.TheoremOneClassicalStatement
public import Boltzmann.Main.ZeroTimeInitialSeriesBoundary
public import Boltzmann.Estimates.BlueprintNativeLayerRecursion
public import Boltzmann.Estimates.BlueprintClassIntegralRateContract
public import Boltzmann.Estimates.Section6ActualResidualPaymentWidth
public import Boltzmann.Estimates.MaxwellianDensity
public import Boltzmann.HardSphere.Section4OriginalEvolutionActualCorrelationReadback

/-!
# I4: the actual-object, classical Theorem 1 conditional contract

The final consumer uses the SAME actual Chapter 4 sectors, Chapter 5 state,
initial probability law, epsilon, native recursion, solution and clocks.
No legacy `PaperBoltzmannSolution` or pointwise `MatchesOriginalFlow` enters.

Producer ledger (the missing estimates remain obligations):
* NATIVE: `NativeProposition61Through`, including the fixed native formula
  and AE readback. Pointwise Bol bounds concern that formula, never an
  arbitrary measurable representative of actual fA.
* FRONT I1 / HUB / GAIN: conditional actual (6.3)--(6.4), using only
  `NativeProposition61Before ell`. Only positive capped roots needed by
  the actual subsets of [s] occur; no all-H extension is claimed.
* FRONT sources / CC Section 15 / HUB: actual (6.5).
* FRONT I4: Steps 3--5, the initial-series zero-time rate, parameter
  selection and scalar budget. Step 2 directly reuses the proved actual
  residual-family iteration, paid with fixed numerical Delta. The original
  flow/correlation AE bridge is
  proved by `Section4OriginalEvolutionActualCorrelationReadback` and
  consumed directly, without a readback hypothesis.

The uniform contract chooses constants and numerical payment width Delta,
then epsilon0, before data, solutions, epsilon, certificates, s and t.
The approved route retains physical tau=t/L, SAME Q and every clock, and
pays first-error norms and residual budgets with fixed Delta. The required
same-Q fixed-Delta analysis rates and the other named producers are still
OPEN; this scalar payment proof does not produce them. Terminal-clipped
reconstruction is sealed and paused, and is not used here. Each AE statement
is at the same fixed physical time; no simultaneous-in-time conull set or
certificate/object identity is assumed.

The two consumer theorems below prove only assembly from the explicitly
named obligations. They do not prove any missing estimate or Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Kinetic
open Boltzmann.Estimates Boltzmann.HardSphere
open Boltzmann.HardSphere.Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualResidualFamilyIteration Section5ActualConstructedErrorFamily
open Section5ActualMeasurableLayerApproximation Section5InitialGainActualFamily
open BlueprintNativeLayerRecursion Section14ActualFNativePaperStep
open scoped ENNReal NNReal BigOperators

noncomputable section

/-- Numerical choices precede epsilon0. Their hierarchy and uniform analytic
applicability remain the responsibility of the named producer contracts. -/
structure BlueprintTheoremOneScales where
  L : ℕ
  L_positive : 1 ≤ L
  Gamma : ℕ
  Gamma_positive : 1 ≤ Gamma
  C14 : ℝ
  C14_positive : 0 < C14
  /-- Fixed numerical payment width Delta, also an upper bound for physical tau. -/
  tauMax : PositiveLayerWidth
  tauMax_lt_one : (tauMax.1 : ℝ) < 1
  classRates : BlueprintClassIntegralRateContract.ClassIntegralRateConstants

/-- The actual parameter slice selected for one positive physical time.
It retains the natural cap construction and the original terminal time. -/
structure BlueprintActualTerminalContext (d : ℕ) (epsilon time : ℝ)
    (scales : BlueprintTheoremOneScales) where
  parameters : Proposition325Parameters
  compatible : parameters.DimensionCompatible d
  epsilon_eq : parameters.epsilon = epsilon
  layerCount_eq : parameters.L = scales.L
  Gamma_eq : parameters.Gamma = scales.Gamma
  Cstar_eq : parameters.Cstar = scales.C14
  width_le : parameters.tau.1 ≤ scales.tauMax.1
  finalTime_eq : parameters.finalTime = time.toNNReal
  two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n
  geometry : NativeRecursionGeometry parameters
  convention : InitialLinkBoundaryConvention

private def blueprintActualState {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤) (n : ℕ) :=
  actualConstructedLayerState parameters hd two (fun phase => (f0 phase).toReal)
    (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) n

/-- Actual (6.3) exactly on the root carriers consumed by Theorem 1. -/
def BlueprintActualEquation63 {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (C14 : ℝ) (ell : PositiveCumulantLayerIndex parameters.L) : Prop :=
  ∀ H : Finset ℕ, H.Nonempty → (∀ label ∈ H, 1 ≤ label) →
    H.card ≤ parameters.A ell.1 →
      (∫⁻ root : LabelConfiguration d H,
        ENNReal.ofReal |(blueprintActualState parameters hd two f0 finite ell.1).2.coherent.value H root|) ≤
        ENNReal.ofReal (parameters.epsilon ^
          (initialLinkUpsilon d / 3 + (H.card : ℝ) / C14))

/-- Actual (6.4) retains every positive sector up to the original cutoff.
Only its numerical payment width is independent of physical tau. -/
def BlueprintActualEquation64 {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (paymentWidth : PositiveLayerWidth := parameters.tau) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ parameters.A ell.1 →
    (∫⁻ head : Configuration d s,
      ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head|) ≤
      ENNReal.ofReal ((paymentWidth.1 : ℝ) ^ ((parameters.Lambda ell.1 : ℝ) / 10))

/-- Actual Proposition 6.2 has a strict-earlier-layer hypothesis, not the
estimate currently being proved. Its producer is FRONT's I1 composition. -/
def BlueprintActualProposition62 {d : ℕ} (parameters : Proposition325Parameters)
    (geometry : NativeRecursionGeometry parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (beta C14 : ℝ) (q : TimeDependentDensity d)
    (paymentWidth : PositiveLayerWidth := parameters.tau) : Prop :=
  ∀ ell : PositiveCumulantLayerIndex parameters.L,
    NativeProposition61Before parameters geometry hd two f0 finite beta q ell.1 →
      BlueprintActualEquation63 parameters hd two f0 finite C14 ell ∧
        BlueprintActualEquation64 parameters hd two f0 ell paymentWidth

/-- Actual (6.5) is the original propagated signed error correlation. -/
def BlueprintActualProposition63 {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d) (f0 : OneParticleProbabilityDensity d) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ parameters.A parameters.L →
    (∫⁻ head : Configuration d s,
      ENNReal.ofReal |actualSignedCorrelation parameters.epsilon
        (actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
          parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0) s head|) ≤
      ENNReal.ofReal (parameters.epsilon ^ mainEstimateBaseExponent d)

/-- The proved flow bridge is an AE equality of the actual correlations.
Sector-wise same-law backward-flow readback followed by the existing
`rescaledCorrelation_congr_ae` supplies it. The consumer constructs this
identity directly from the proved flow module, without a new premise. -/
def BlueprintOriginalCorrelationReadback {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d) (f0 : OneParticleProbabilityDensity d) : Prop :=
  ∀ (R : OriginalHardSphereRegularityInput) (s : ℕ),
    rescaledCorrelation parameters.epsilon
        (originalGrandCanonicalEvolution R hd parameters.epsilon_positive f0)
        s parameters.finalTime =ᵐ[volume]
      actualOriginalPositiveCorrelation parameters.epsilon_positive parameters.tau.1 parameters.L f0 s

private def blueprintL1 {d s : ℕ} (row : Configuration d s → ℝ) : ℝ≥0∞ :=
  ∫⁻ head, ENNReal.ofReal |row head|

private def blueprintTensor {d : ℕ} (factor : PhasePoint d → ℝ) (s : ℕ)
    (head : Configuration d s) : ℝ := ∏ label, factor (head label)

/-- Exact terminal Bol-to-L1 scalar, using the author-confirmed cell radius. -/
def blueprintOneParticleGap {d : ℕ} (parameters : Proposition325Parameters) (beta : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Position d) (Real.sqrt (d : ℝ))) *
    (gaussianMass (layerBeta parameters.L beta parameters.L) d *
      ENNReal.ofReal (parameters.epsilon ^ layerTheta parameters.L d parameters.L))

/-- The SAME Step-2 scalar, paid with the explicit numerical width and
retaining the doubled (3.19) amplification. Its default remains physical tau. -/
def blueprintResidualBudget {d : ℕ} (parameters : Proposition325Parameters)
    (paymentWidth : PositiveLayerWidth := parameters.tau) : ℝ≥0∞ :=
  Section6ActualResidualPaymentWidth.actualResidualPaymentBudget
    d parameters paymentWidth parameters.L

/-- Exact nonempty-subset Step-4 sum, restricted to the needed paper roots. -/
def blueprintCumulantBudget {d : ℕ} (parameters : Proposition325Parameters)
    (beta C14 : ℝ) (s : ℕ) : ℝ≥0∞ :=
  ∑ H ∈ Finset.univ.filter (fun H : PaperLabelSubset s => H.1.Nonempty),
    ENNReal.ofReal (parameters.epsilon ^ (initialLinkUpsilon d / 3 + (H.1.card : ℝ) / C14)) *
      (1 + blueprintOneParticleGap (d := d) parameters beta) ^ (s - H.1.card)

/-- The original Step-3 tensor-difference scalar. -/
def blueprintTensorBudget {d : ℕ} (parameters : Proposition325Parameters)
    (beta : ℝ) (s : ℕ) : ℝ≥0∞ :=
  (s : ℝ≥0∞) * (1 + blueprintOneParticleGap (d := d) parameters beta) ^ (s - 1) *
    blueprintOneParticleGap (d := d) parameters beta

/-- The original Step-5 excluded-overlap scalar at Maxwellian weight 2 beta. -/
def blueprintOverlapBudget {d : ℕ} (parameters : Proposition325Parameters)
    (beta A : ℝ) (s : ℕ) : ℝ≥0∞ :=
  (s : ℝ≥0∞) ^ 2 * ((ENNReal.ofReal A *
    ENNReal.ofReal ((Real.pi / (2 * beta)) ^ ((d : ℝ) / 2))) *
      ((ENNReal.ofReal parameters.epsilon) ^ d * euclideanBallVolumeConstant d))

private def blueprintCoherent {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (s : ℕ) (head : Configuration d s) : ℝ :=
  actualCoherentTensorDensity s
    (actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime)
    (blueprintActualState parameters hd two f0 finite parameters.L).2
    ((paperConfigurationMeasurableEquiv d s).symm head)

/-- The three separate actual-object bridges on page 62. Their producers
are FRONT I4. The existing abstract/common-context result does not supply
this record, and the record has no overall convergence-bound field. -/
structure BlueprintActualPageSixtyTwoBridges {d : ℕ} (parameters : Proposition325Parameters)
    (geometry : NativeRecursionGeometry parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (beta A C14 : ℝ) (q : TimeDependentDensity d) : Prop where
  tensorFrom61 : NativeProposition61Through parameters geometry hd two f0 finite beta q parameters.L →
    ∀ s : ℕ, 1 ≤ s → s ≤ parameters.A parameters.L →
      let factor := actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime
      let solution := fun phase => (q (parameters.finalTime : ℝ) phase).toReal
      AEMeasurable (fun head : Configuration d s => blueprintTensor factor s head - blueprintTensor solution s head) volume ∧
        blueprintL1 (fun head => blueprintTensor factor s head - blueprintTensor solution s head) ≤
          blueprintTensorBudget (d := d) parameters beta s
  cumulantsFrom63 : NativeProposition61Through parameters geometry hd two f0 finite beta q parameters.L →
    BlueprintActualEquation63 parameters hd two f0 finite C14
      ⟨parameters.L, Finset.mem_Icc.mpr ⟨parameters.L_positive, le_rfl⟩⟩ →
    ∀ s : ℕ, 1 ≤ s → s ≤ parameters.A parameters.L →
      let factor := actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime
      AEMeasurable (fun head : Configuration d s => blueprintCoherent parameters hd two f0 finite s head - blueprintTensor factor s head) volume ∧
        blueprintL1 (fun head => blueprintCoherent parameters hd two f0 finite s head - blueprintTensor factor s head) ≤
          blueprintCumulantBudget (d := d) parameters beta C14 s
  excludedOverlap : ∀ s : ℕ, 1 ≤ s → s ≤ parameters.A parameters.L →
    let solution := fun phase => (q (parameters.finalTime : ℝ) phase).toReal
    AEMeasurable (fun head : Configuration d s => blueprintTensor solution s head -
      (boltzmannProductComparison parameters.epsilon s (q (parameters.finalTime : ℝ)) head).toReal) volume ∧
      blueprintL1 (fun head => blueprintTensor solution s head -
        (boltzmannProductComparison parameters.epsilon s (q (parameters.finalTime : ℝ)) head).toReal) ≤
        blueprintOverlapBudget (d := d) parameters beta A s

/-- All producers on ONE actual terminal parameter slice. The Chapter 5
family, Step-2 proof and original-flow/correlation readback are already
available; existence of the other estimate/bridge fields is not asserted. -/
structure BlueprintActualTerminalProducers {d : ℕ} (parameters : Proposition325Parameters)
    (geometry : NativeRecursionGeometry parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (compatible : parameters.DimensionCompatible d)
    (convention : InitialLinkBoundaryConvention)
    (beta A C14 : ℝ) (q : TimeDependentDensity d)
    (paymentWidth : PositiveLayerWidth := parameters.tau) : Prop where
  chapter5 : ActualChapter5Family parameters hd two f0 finite compatible convention
  proposition61 : NativeProposition61Through parameters geometry hd two f0 finite beta q parameters.L
  proposition62 : BlueprintActualProposition62 parameters geometry hd two f0 finite beta C14 q paymentWidth
  proposition63 : BlueprintActualProposition63 parameters hd f0
  page62 : BlueprintActualPageSixtyTwoBridges parameters geometry hd two f0 finite beta A C14 q
  scalarAllocation : ∀ s : ℕ, 1 ≤ s → s ≤ parameters.A parameters.L →
    ENNReal.ofReal (parameters.epsilon ^ mainEstimateBaseExponent d) +
      blueprintResidualBudget (d := d) parameters paymentWidth + blueprintCumulantBudget (d := d) parameters beta C14 s +
        blueprintTensorBudget (d := d) parameters beta s + blueprintOverlapBudget (d := d) parameters beta A s ≤
          ENNReal.ofReal (parameters.epsilon ^ paperTheta d)

private theorem blueprintL1_add_le {d s : ℕ} (f g : Configuration d s → ℝ)
    (measurable : AEMeasurable g volume) :
    blueprintL1 (fun head => f head + g head) ≤ blueprintL1 f + blueprintL1 g := by
  unfold blueprintL1
  calc
    _ ≤ ∫⁻ head, ENNReal.ofReal |f head| + ENNReal.ofReal |g head| := by
      apply lintegral_mono
      intro head
      change ENNReal.ofReal |f head + g head| ≤ ENNReal.ofReal |f head| + ENNReal.ofReal |g head|
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = _ := lintegral_add_right' _ measurable.abs.ennreal_ofReal

private theorem blueprintFiveTermAlgebra
    (error residual coherent factor solution comparison : ℝ) :
    (coherent + residual + error) - comparison =
      error + residual + (coherent - factor) + (factor - solution) + (solution - comparison) := by
  ring

private theorem blueprintL1_fiveTerms_le {d s : ℕ}
    (f1 f2 f3 f4 f5 : Configuration d s → ℝ)
    (meas2 : AEMeasurable f2 volume) (meas3 : AEMeasurable f3 volume)
    (meas4 : AEMeasurable f4 volume) (meas5 : AEMeasurable f5 volume) :
    blueprintL1 (fun head => f1 head + f2 head + f3 head + f4 head + f5 head) ≤
      blueprintL1 f1 + blueprintL1 f2 + blueprintL1 f3 + blueprintL1 f4 + blueprintL1 f5 := by
  calc
    _ ≤ blueprintL1 (fun head => f1 head + f2 head + f3 head + f4 head) + blueprintL1 f5 :=
      blueprintL1_add_le _ f5 meas5
    _ ≤ blueprintL1 (fun head => f1 head + f2 head + f3 head) + blueprintL1 f4 + blueprintL1 f5 :=
      add_le_add (blueprintL1_add_le _ f4 meas4) le_rfl
    _ ≤ blueprintL1 (fun head => f1 head + f2 head) + blueprintL1 f3 + blueprintL1 f4 + blueprintL1 f5 :=
      add_le_add (add_le_add (blueprintL1_add_le _ f3 meas3) le_rfl) le_rfl
    _ ≤ blueprintL1 f1 + blueprintL1 f2 + blueprintL1 f3 + blueprintL1 f4 + blueprintL1 f5 :=
      add_le_add (add_le_add (add_le_add (blueprintL1_add_le f1 f2 meas2) le_rfl) le_rfl) le_rfl

/-- Actual page-62 assembly. Step 2 is the existing proved actual theorem;
strict earlier native bounds supply precisely the conditional P6.2 inputs. -/
theorem blueprintActualTerminalProducers_finiteCorrelationErrorBound
    {d : ℕ} {parameters : Proposition325Parameters} {geometry : NativeRecursionGeometry parameters}
    {hd : 2 ≤ d} {two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n}
    {f0 : OneParticleProbabilityDensity d} {finite : ∀ phase, f0 phase ≠ ⊤}
    {compatible : parameters.DimensionCompatible d} {convention : InitialLinkBoundaryConvention}
    {beta A C14 : ℝ} {q : TimeDependentDensity d} {paymentWidth : PositiveLayerWidth}
    (producers : BlueprintActualTerminalProducers parameters geometry hd two f0 finite compatible convention beta A C14 q paymentWidth)
    {T : ℝ} (solution : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (timeIn : (parameters.finalTime : ℝ) ∈ Set.Icc 0 T)
    (R : OriginalHardSphereRegularityInput) (s : ℕ) (positiveS : 1 ≤ s)
    (cap : s ≤ parameters.A parameters.L) :
    FiniteCorrelationErrorBound parameters.epsilon
      (originalGrandCanonicalEvolution R hd parameters.epsilon_positive f0)
      s parameters.finalTime (q (parameters.finalTime : ℝ)) (parameters.epsilon ^ paperTheta d) := by
  have earlier (ell : PositiveCumulantLayerIndex parameters.L) :
      NativeProposition61Before parameters geometry hd two f0 finite beta q ell.1 := {
    ell_le := (Finset.mem_Icc.mp ell.2).2
    measurable := fun k before => producers.proposition61.measurable k
      (before.le.trans (Finset.mem_Icc.mp ell.2).2)
    actualAE := fun k before => producers.proposition61.actualAE k
      (before.le.trans (Finset.mem_Icc.mp ell.2).2)
    bound := fun k before => producers.proposition61.bound k
      (before.le.trans (Finset.mem_Icc.mp ell.2).2) }
  have firstError := fun ell => (producers.proposition62 ell (earlier ell)).2
  have residual := Section6ActualResidualPaymentWidth.actualResidual_L1_le_paymentBudget
    parameters hd two f0 finite compatible convention producers.chapter5 paymentWidth firstError
    parameters.L le_rfl s cap
  let terminal : PositiveCumulantLayerIndex parameters.L :=
    ⟨parameters.L, Finset.mem_Icc.mpr ⟨parameters.L_positive, le_rfl⟩⟩
  obtain ⟨tensorMeas, tensorBound⟩ := producers.page62.tensorFrom61 producers.proposition61 s positiveS cap
  obtain ⟨cumulantMeas, cumulantBound⟩ := producers.page62.cumulantsFrom63 producers.proposition61
    (producers.proposition62 terminal (earlier terminal)).1 s positiveS cap
  obtain ⟨overlapMeas, overlapBound⟩ := producers.page62.excludedOverlap s positiveS cap
  let factor := actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime
  let solutionFactor := fun phase => (q (parameters.finalTime : ℝ) phase).toReal
  let error := actualSignedCorrelation parameters.epsilon
    (actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
      parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0) s
  let residualRow := actualLayerResidualFamily parameters hd two f0 parameters.L s
  let cumulantRow := fun head => blueprintCoherent parameters hd two f0 finite s head - blueprintTensor factor s head
  let tensorRow := fun head => blueprintTensor factor s head - blueprintTensor solutionFactor s head
  let overlapRow := fun head => blueprintTensor solutionFactor s head -
    (boltzmannProductComparison parameters.epsilon s (q (parameters.finalTime : ℝ)) head).toReal
  have capPositive : ∀ n, 1 ≤ n → n ≤ parameters.L → 1 ≤ parameters.Lambda n := by
    intro n positive bounded
    exact (by omega : 1 ≤ 2).trans (two n positive bounded)
  have originalReadback : BlueprintOriginalCorrelationReadback parameters hd f0 := by
    intro source roots
    exact Boltzmann.HardSphere.Section4OriginalEvolutionActualCorrelationReadback.ae_rescaledCorrelation_eq_actualOriginalPositiveCorrelation
      hd parameters.epsilon_positive
        source parameters.tau.1 parameters.L f0 roots
  have rows : (fun head : Configuration d s =>
      (rescaledCorrelation parameters.epsilon
        (originalGrandCanonicalEvolution R hd parameters.epsilon_positive f0) s parameters.finalTime head).toReal -
        (boltzmannProductComparison parameters.epsilon s (q (parameters.finalTime : ℝ)) head).toReal) =ᵐ[volume]
      fun head => error head + residualRow head + cumulantRow head + tensorRow head + overlapRow head := by
    filter_upwards [originalReadback R s,
      ae_actualOriginalPositiveCorrelation_finite_toReal hd parameters.epsilon_positive parameters.Lambda
        parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L capPositive f0 finite s,
      ae_actual_equation314 hd parameters.epsilon_positive parameters.Lambda parameters.Gamma
        parameters.tau.1 parameters.tau.2 parameters.L capPositive f0 finite s,
      producers.chapter5.expansion parameters.L le_rfl s] with head read original split expansion
    change actualSignedCorrelation parameters.epsilon
        (actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
          parameters.Gamma parameters.tau.1 parameters.L f0) s head =
      blueprintCoherent parameters hd two f0 finite s head + residualRow head at expansion
    rw [read, original.2, split, expansion]
    change (blueprintCoherent parameters hd two f0 finite s head + residualRow head + error head) -
      (boltzmannProductComparison parameters.epsilon s (q (parameters.finalTime : ℝ)) head).toReal = _
    dsimp only [cumulantRow, tensorRow, overlapRow]
    exact blueprintFiveTermAlgebra (error head) (residualRow head)
      (blueprintCoherent parameters hd two f0 finite s head)
      (blueprintTensor factor s head) (blueprintTensor solutionFactor s head)
      (boltzmannProductComparison parameters.epsilon s (q (parameters.finalTime : ℝ)) head).toReal
  have total : blueprintL1 (fun head => error head + residualRow head + cumulantRow head + tensorRow head + overlapRow head) ≤
      blueprintL1 error + blueprintL1 residualRow + blueprintL1 cumulantRow + blueprintL1 tensorRow + blueprintL1 overlapRow := by
    have residualMeas := (producers.chapter5.residualL1 parameters.L le_rfl s).aestronglyMeasurable.aemeasurable
    exact blueprintL1_fiveTerms_le error residualRow cumulantRow tensorRow overlapRow
      residualMeas cumulantMeas tensorMeas overlapMeas
  have budget : blueprintL1 (fun head => error head + residualRow head + cumulantRow head + tensorRow head + overlapRow head) ≤
      ENNReal.ofReal (parameters.epsilon ^ paperTheta d) := by
    apply total.trans
    apply le_trans _ (producers.scalarAllocation s positiveS cap)
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (producers.proposition63 s positiveS cap) residual) cumulantBound) tensorBound) overlapBound
  have bound : realCorrelationErrorL1 parameters.epsilon
      (originalGrandCanonicalEvolution R hd parameters.epsilon_positive f0) s parameters.finalTime
      (q (parameters.finalTime : ℝ)) ≤ ENNReal.ofReal (parameters.epsilon ^ paperTheta d) := by
    unfold realCorrelationErrorL1
    have same := lintegral_congr_ae (rows.fun_comp (fun value : ℝ => ENNReal.ofReal |value|))
    exact same.le.trans budget
  have correlationFinite := ae_rescaledCorrelation_originalGrandCanonicalEvolution_ne_top
    R hd parameters.epsilon_positive f0 s parameters.finalTime
  have comparisonFinite : ∀ᵐ head : Configuration d s ∂volume,
      boltzmannProductComparison parameters.epsilon s (q (parameters.finalTime : ℝ)) head ≠ ⊤ :=
    Filter.Eventually.of_forall
      (boltzmannProductComparison_ne_top_of_finite parameters.epsilon s (q (parameters.finalTime : ℝ))
        (solution.finite_on_interval _ timeIn))
  exact (finiteCorrelationErrorBound_iff_realCorrelationErrorL1_le parameters.epsilon _ s
    parameters.finalTime (q (parameters.finalTime : ℝ)) (parameters.epsilon ^ paperTheta d)
    correlationFinite comparisonFinite).mpr bound

/-- The exact uniform final contract. No constructor is claimed. In
particular the existence of its positive-time producer family remains open. -/
def BlueprintTheoremOneContract (d : ℕ) : Prop :=
  ∀ (hd : 2 ≤ d) (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
    ∃ scales : BlueprintTheoremOneScales, ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (f0 : OneParticleProbabilityDensity d) (q : TimeDependentDensity d)
        (initial : TheoremOneClassicalInitialRegularity beta B0 f0)
        (_solution : FiniteIntervalClassicalBoltzmannSolution T f0 q),
        maxwellianEssSupBound beta A q T →
        ∀ (epsilon : ℝ) (_positive : 0 < epsilon), epsilon ≤ epsilon0 →
          InitialSeriesZeroTimeCorrelationBound epsilon f0 ∧
            ∀ time : ℝ, 0 < time → time ≤ T →
              ∃ ctx : BlueprintActualTerminalContext d epsilon time scales,
                BlueprintActualTerminalProducers ctx.parameters ctx.geometry hd ctx.two f0 initial.finite
                  ctx.compatible ctx.convention beta A scales.C14 q scales.tauMax

/-- Minimal final signature: the named actual-object contract implies the
existing explicit classical target, without changing any original quantifier. -/
theorem blueprintTheoremOneClassicalExplicitRate_of_contract
    {d : ℕ} (contract : BlueprintTheoremOneContract d) :
    TheoremOneClassicalExplicitRateStatement d := by
  intro hd T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  obtain ⟨scales, epsilon0, positive0, producers⟩ :=
    contract hd T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0
  refine ⟨epsilon0, positive0, ?_⟩
  intro f0 q initial solution maxwellian epsilon positive small R s positiveS logCap time timeIn
  obtain ⟨zero, positiveTime⟩ := producers f0 q initial solution maxwellian epsilon positive small
  by_cases atZero : time = 0
  · subst time
    apply (finiteCorrelationErrorBound_original_iff hd positive R f0 q solution s 0 timeIn _).mpr
    rw [Real.toNNReal_zero, solution.equation.initial_eq,
      correlationErrorL1_originalGrandCanonicalEvolution_zero_eq_initialSeries]
    exact zero s positiveS logCap
  · have timePositive : 0 < time := lt_of_le_of_ne timeIn.1 (Ne.symm atZero)
    obtain ⟨ctx, actual⟩ := positiveTime time timePositive timeIn.2
    have cap : s ≤ ctx.parameters.A ctx.parameters.L :=
      (ctx.parameters.A_terminal_spec s).mpr (by simpa only [ctx.epsilon_eq] using logCap)
    have terminalIn : (ctx.parameters.finalTime : ℝ) ∈ Set.Icc 0 T := by
      simpa only [ctx.finalTime_eq, Real.coe_toNNReal _ timeIn.1] using timeIn
    have estimate := blueprintActualTerminalProducers_finiteCorrelationErrorBound actual solution terminalIn R s positiveS cap
    have sameSource :
        originalGrandCanonicalEvolution R hd ctx.parameters.epsilon_positive f0 =
          originalGrandCanonicalEvolution R hd positive f0 := by
      have samePositiveEpsilon :
          (⟨ctx.parameters.epsilon, ctx.parameters.epsilon_positive⟩ : {radius : ℝ // 0 < radius}) =
            ⟨epsilon, positive⟩ := Subtype.ext ctx.epsilon_eq
      exact congrArg (fun radius : {radius : ℝ // 0 < radius} =>
        originalGrandCanonicalEvolution R hd radius.property f0) samePositiveEpsilon
    rw [sameSource, ctx.epsilon_eq, ctx.finalTime_eq,
      Real.coe_toNNReal _ timeIn.1] at estimate
    change FiniteCorrelationErrorBound epsilon
      (originalGrandCanonicalEvolution R hd positive f0) s time.toNNReal (q time)
      (epsilon ^ paperTheta d)
    exact estimate

end
end Boltzmann.Main
