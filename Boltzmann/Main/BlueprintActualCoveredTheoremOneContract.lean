module

public import Boltzmann.Main.BlueprintTheoremOneContract
public import Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion

/-!
# I4: the actual-object contract on the covered factor family

This module adds the covered-family versions of the I4 contract heads
next to the legacy native ones, under the approved bridge-1 route A
(`tmp/CC_BRIDGE1_ROUTE_A_DECISION.json`, inventory
`tmp/NATIVE_R3_ROUTE_A_CONSUMER_INVENTORY_20261005.md`, review
`tmp/CC_ROUTE_A_INVENTORY_REVIEW_DECISION.json`). The pointwise
Proposition 6.1 bounds live on the same actual covered factors that the
§9.2 two-family analysis consumes; every legacy native statement and
proof is unchanged and remains alongside.

The covered contract keeps the SAME actual Chapter 4 sectors, Chapter 5
state, initial probability law, epsilon, solution and clocks, and the
SAME constants and epsilon-threshold order; only the factor family of
the Before/Through positions changes. No new premise beyond the covered
Before/Through is introduced, and the covered assembly concludes the
SAME `FiniteCorrelationErrorBound`.

The private scalar helpers below mirror the frozen module's private
implementation verbatim (Lean privacy is module-scoped); no frozen
declaration is renamed, removed or altered.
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
open BlueprintActualCoveredNativeLayerRecursion
open Section14ActualCompletePointwiseCoveredNativeRecursion
open scoped ENNReal NNReal BigOperators

noncomputable section

private def blueprintActualState {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤) (n : ℕ) :=
  actualConstructedLayerState parameters hd two (fun phase => (f0 phase).toReal)
    (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) n

private def blueprintL1 {d s : ℕ} (row : Configuration d s → ℝ) : ℝ≥0∞ :=
  ∫⁻ head, ENNReal.ofReal |row head|

private def blueprintTensor {d : ℕ} (factor : PhasePoint d → ℝ) (s : ℕ)
    (head : Configuration d s) : ℝ := ∏ label, factor (head label)

private def blueprintCoherent {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (s : ℕ) (head : Configuration d s) : ℝ :=
  actualCoherentTensorDensity s
    (actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime)
    (blueprintActualState parameters hd two f0 finite parameters.L).2
    ((paperConfigurationMeasurableEquiv d s).symm head)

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

/-- Actual Proposition 6.2 on the covered family, with the same
strict-earlier-layer hypothesis shape. Its producer is FRONT's I1
composition on the covered heads. -/
def BlueprintActualCoveredProposition62 {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (beta C14 : ℝ) (q : TimeDependentDensity d)
    (paymentWidth : PositiveLayerWidth := parameters.tau) : Prop :=
  ∀ ell : PositiveCumulantLayerIndex parameters.L,
    ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 →
      BlueprintActualEquation63 parameters hd two f0 finite C14 ell ∧
        BlueprintActualEquation64 parameters hd two f0 ell paymentWidth

/-- The three separate actual-object bridges on page 62, on the covered
factor family. Their producers are FRONT I4; the fields are unchanged
apart from the covered Through inputs. -/
structure BlueprintActualCoveredPageSixtyTwoBridges {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (beta A C14 : ℝ) (q : TimeDependentDensity d) : Prop where
  tensorFrom61 : ActualCoveredProposition61Through parameters hd two f0 finite beta q parameters.L →
    ∀ s : ℕ, 1 ≤ s → s ≤ parameters.A parameters.L →
      let factor := actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime
      let solution := fun phase => (q (parameters.finalTime : ℝ) phase).toReal
      AEMeasurable (fun head : Configuration d s => blueprintTensor factor s head - blueprintTensor solution s head) volume ∧
        blueprintL1 (fun head : Configuration d s => blueprintTensor factor s head - blueprintTensor solution s head) ≤
          blueprintTensorBudget (d := d) parameters beta s
  cumulantsFrom63 : ActualCoveredProposition61Through parameters hd two f0 finite beta q parameters.L →
    BlueprintActualEquation63 parameters hd two f0 finite C14
      ⟨parameters.L, Finset.mem_Icc.mpr ⟨parameters.L_positive, le_rfl⟩⟩ →
    ∀ s : ℕ, 1 ≤ s → s ≤ parameters.A parameters.L →
      let factor := actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime
      AEMeasurable (fun head : Configuration d s => blueprintCoherent parameters hd two f0 finite s head - blueprintTensor factor s head) volume ∧
        blueprintL1 (fun head : Configuration d s => blueprintCoherent parameters hd two f0 finite s head - blueprintTensor factor s head) ≤
          blueprintCumulantBudget (d := d) parameters beta C14 s
  excludedOverlap : ∀ s : ℕ, 1 ≤ s → s ≤ parameters.A parameters.L →
    let solution := fun phase => (q (parameters.finalTime : ℝ) phase).toReal
    AEMeasurable (fun head : Configuration d s => blueprintTensor solution s head -
      (boltzmannProductComparison parameters.epsilon s (q (parameters.finalTime : ℝ)) head).toReal) volume ∧
      blueprintL1 (fun head : Configuration d s => blueprintTensor solution s head -
        (boltzmannProductComparison parameters.epsilon s (q (parameters.finalTime : ℝ)) head).toReal) ≤
        blueprintOverlapBudget (d := d) parameters beta A s

/-- All producers on ONE actual terminal parameter slice, on the covered
factor family. The Chapter 5 family, Step-2 proof and original-flow
readback are unchanged; the covered Proposition 6.1/6.2 and page-62
bridge fields replace only the factor family. -/
structure BlueprintActualCoveredTerminalProducers {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (compatible : parameters.DimensionCompatible d)
    (convention : InitialLinkBoundaryConvention)
    (beta A C14 : ℝ) (q : TimeDependentDensity d)
    (paymentWidth : PositiveLayerWidth := parameters.tau) : Prop where
  chapter5 : ActualChapter5Family parameters hd two f0 finite compatible convention
  proposition61 : ActualCoveredProposition61Through parameters hd two f0 finite beta q parameters.L
  proposition62 : BlueprintActualCoveredProposition62 parameters hd two f0 finite beta C14 q paymentWidth
  proposition63 : BlueprintActualProposition63 parameters hd f0
  page62 : BlueprintActualCoveredPageSixtyTwoBridges parameters hd two f0 finite beta A C14 q
  scalarAllocation : ∀ s : ℕ, 1 ≤ s → s ≤ parameters.A parameters.L →
    ENNReal.ofReal (parameters.epsilon ^ mainEstimateBaseExponent d) +
      blueprintResidualBudget (d := d) parameters paymentWidth + blueprintCumulantBudget (d := d) parameters beta C14 s +
        blueprintTensorBudget (d := d) parameters beta s + blueprintOverlapBudget (d := d) parameters beta A s ≤
          ENNReal.ofReal (parameters.epsilon ^ paperTheta d)

/-- Actual page-62 assembly on the covered family. Step 2 is the
existing proved actual theorem; strict earlier covered bounds supply
precisely the conditional P6.2 inputs. The conclusion is the SAME
`FiniteCorrelationErrorBound` with the same constants. -/
theorem blueprintActualCoveredTerminalProducers_finiteCorrelationErrorBound
    {d : ℕ} {parameters : Proposition325Parameters}
    {hd : 2 ≤ d} {two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n}
    {f0 : OneParticleProbabilityDensity d} {finite : ∀ phase, f0 phase ≠ ⊤}
    {compatible : parameters.DimensionCompatible d} {convention : InitialLinkBoundaryConvention}
    {beta A C14 : ℝ} {q : TimeDependentDensity d} {paymentWidth : PositiveLayerWidth}
    (producers : BlueprintActualCoveredTerminalProducers parameters hd two f0 finite
      compatible convention beta A C14 q paymentWidth)
    {T : ℝ} (solution : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (timeIn : (parameters.finalTime : ℝ) ∈ Set.Icc 0 T)
    (R : OriginalHardSphereRegularityInput) (s : ℕ) (positiveS : 1 ≤ s)
    (cap : s ≤ parameters.A parameters.L) :
    FiniteCorrelationErrorBound parameters.epsilon
      (originalGrandCanonicalEvolution R hd parameters.epsilon_positive f0)
      s parameters.finalTime (q (parameters.finalTime : ℝ)) (parameters.epsilon ^ paperTheta d) := by
  have earlier (ell : PositiveCumulantLayerIndex parameters.L) :
      ActualCoveredProposition61Before parameters hd two f0 finite beta q ell.1 := {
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
  let cumulantRow := fun head : Configuration d s => blueprintCoherent parameters hd two f0 finite s head - blueprintTensor factor s head
  let tensorRow := fun head : Configuration d s => blueprintTensor factor s head - blueprintTensor solutionFactor s head
  let overlapRow := fun head : Configuration d s => blueprintTensor solutionFactor s head -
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

end
end Boltzmann.Main
