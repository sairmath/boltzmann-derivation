module

public import Boltzmann.Main.BlueprintTheoremOneContract
public import Boltzmann.Main.TheoremOneMassNormalization
public import Boltzmann.Estimates.PageSixtyTwo
public import Boltzmann.Estimates.LatticeBallsCoverDimension
public import Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion

/-!
# Actual terminal tensor and excluded-overlap endpoints for I4

These two endpoints fill `tensorFrom61` and `excludedOverlap` in the actual
`BlueprintActualPageSixtyTwoBridges` constructor. They retain the same
constructed measurable factor, native recursion, finite classical solution,
physical terminal time L*tau and configuration volume. The scalar budgets
are the existing I4 budgets, with no new mass or desired-L1 assumption.

The third field, `cumulantsFrom63`, is not constructed here. The final actual
record constructor is the single consumer of these two endpoints; the native
Proposition 6.1 producer and the actual cumulant estimate remain distinct.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualTensorOverlapBridges

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Kinetic
open Boltzmann.Estimates Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation
open BlueprintNativeLayerRecursion Section14ActualFNativePaperStep
open scoped ENNReal NNReal BigOperators

noncomputable section

private theorem terminal_clock_readback (parameters : Proposition325Parameters) :
    (parameters.L : ℝ≥0) * parameters.tau.1 = parameters.finalTime ∧
      nativeGridTime parameters parameters.L = (parameters.finalTime : ℝ) := by
  constructor <;> rfl

/-- The actual terminal tensor row satisfies the exact Step-3 budget.
The native bound is transported only as an AE identity under ordinary
phase volume. Unit mass is proved for the same q from the final classical
inputs before the already proved tensor-difference estimate is applied. -/
theorem tensorFrom61_actualEndpoint
    {d : ℕ} {parameters : Proposition325Parameters}
    {geometry : NativeRecursionGeometry parameters} {hd : 2 ≤ d}
    {two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n}
    {f0 : OneParticleProbabilityDensity d} {finite : ∀ phase, f0 phase ≠ ⊤}
    {T beta A : ℝ} {q : TimeDependentDensity d}
    (positiveBeta : 0 < beta) (_nonnegativeA : 0 ≤ A)
    (finiteSol : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (maxwellian : maxwellianEssSupBound beta A q T)
    (timeIn : (parameters.finalTime : ℝ) ∈ Set.Icc 0 T)
    (native : NativeProposition61Through parameters geometry hd two f0 finite beta q parameters.L)
    (s : ℕ) (positiveS : 1 ≤ s) (_cap : s ≤ parameters.A parameters.L) :
    let factor := actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime
    let qReal := fun phase => (q (parameters.finalTime : ℝ) phase).toReal
    AEMeasurable (fun head : Configuration d s =>
      (∏ label, factor (head label)) - ∏ label, qReal (head label)) volume ∧
      (∫⁻ head : Configuration d s, ENNReal.ofReal
        |(∏ label, factor (head label)) - ∏ label, qReal (head label)|) ≤
          blueprintTensorBudget (d := d) parameters beta s := by
  intro factor qReal
  have factorMeas : Measurable factor :=
    (actualMeasurableLayerApproximation parameters hd two f0 finite).measurable_phase _
  have qRealMeas : Measurable qReal := finiteSol.measurable_toReal _ timeIn
  have nativeAE : nativeLayerFactors parameters geometry f0 parameters.L =ᵐ[volume] factor := by
    have same := native.actualAE parameters.L le_rfl
    rw [(terminal_clock_readback parameters).1] at same
    exact same
  have nativeBound := native.bound parameters.L le_rfl
  rw [(terminal_clock_readback parameters).2] at nativeBound
  change bolNormReal (layerBeta parameters.L beta parameters.L)
    (fun phase => nativeLayerFactors parameters geometry f0 parameters.L phase - qReal phase) ≤
      ENNReal.ofReal (parameters.epsilon ^ layerTheta parameters.L d parameters.L) at nativeBound
  have nativeGap : (∫⁻ phase : PhasePoint d, ENNReal.ofReal
      |nativeLayerFactors parameters geometry f0 parameters.L phase - qReal phase|) ≤
      blueprintOneParticleGap (d := d) parameters beta := by
    have converted := lintegral_ofReal_abs_le_bolNormReal
      (beta := layerBeta parameters.L beta parameters.L)
      (latticeBallsCover_all_dimensions d)
      (fun phase => nativeLayerFactors parameters geometry f0 parameters.L phase - qReal phase)
    exact converted.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl nativeBound))
  have actualGap : (∫⁻ phase : PhasePoint d,
      ENNReal.ofReal |factor phase - qReal phase|) ≤
      blueprintOneParticleGap (d := d) parameters beta := by
    have same : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase - qReal phase|) =
        ∫⁻ phase : PhasePoint d, ENNReal.ofReal
          |nativeLayerFactors parameters geometry f0 parameters.L phase - qReal phase| := by
      apply lintegral_congr_ae
      filter_upwards [nativeAE] with phase equal
      rw [equal]
    exact same.le.trans nativeGap
  have qMass : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |qReal phase|) = 1 := by
    calc
      _ = ∫⁻ phase : PhasePoint d, q (parameters.finalTime : ℝ) phase := by
        apply lintegral_congr
        intro phase
        change ENNReal.ofReal |(q (parameters.finalTime : ℝ) phase).toReal| = _
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact finiteSol.ofReal_toReal _ timeIn phase
      _ = 1 := theoremOneClassical_totalMass_eq_one f0 finiteSol positiveBeta maxwellian timeIn
  have factorMass : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase|) ≤
      1 + blueprintOneParticleGap (d := d) parameters beta := by
    calc
      _ ≤ ∫⁻ phase : PhasePoint d,
          ENNReal.ofReal |qReal phase| + ENNReal.ofReal |factor phase - qReal phase| := by
        apply lintegral_mono
        intro phase
        change ENNReal.ofReal |factor phase| ≤
          ENNReal.ofReal |qReal phase| + ENNReal.ofReal |factor phase - qReal phase|
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        calc
          |factor phase| = |qReal phase + (factor phase - qReal phase)| := by
            congr 1
            ring
          _ ≤ |qReal phase| + |factor phase - qReal phase| := abs_add_le _ _
      _ = (∫⁻ phase : PhasePoint d, ENNReal.ofReal |qReal phase|) +
          ∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase - qReal phase| :=
        lintegral_add_left' qRealMeas.abs.ennreal_ofReal.aemeasurable _
      _ ≤ _ := add_le_add qMass.le actualGap
  have qMassBound : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |qReal phase|) ≤
      1 + blueprintOneParticleGap (d := d) parameters beta :=
    qMass.le.trans (le_add_right le_rfl)
  have factorTensorMeas : Measurable (fun head : Configuration d s =>
      ∏ label, factor (head label)) :=
    Finset.measurable_prod _ (fun label _ => factorMeas.comp (measurable_pi_apply label))
  have qTensorMeas : Measurable (fun head : Configuration d s =>
      ∏ label, qReal (head label)) :=
    Finset.measurable_prod _ (fun label _ => qRealMeas.comp (measurable_pi_apply label))
  refine ⟨(factorTensorMeas.sub qTensorMeas).aemeasurable, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  calc
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) *
        (1 + blueprintOneParticleGap (d := d) parameters beta) ^ n *
          ∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase - qReal phase| :=
      lintegral_prod_sub_le factorMeas qRealMeas factorMass qMassBound n
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) *
        (1 + blueprintOneParticleGap (d := d) parameters beta) ^ n *
          blueprintOneParticleGap (d := d) parameters beta := mul_le_mul' le_rfl actualGap
    _ = blueprintTensorBudget (d := d) parameters beta (n + 1) := by
      simp only [blueprintTensorBudget, Nat.add_sub_cancel]

/-- The actual Step-5 row is exactly the SAME excluded product mass.
The source essential Maxwellian bound is used at weight 2 beta; the same
finite classical q supplies measurability, finite values and unit mass. -/
theorem excludedOverlap_actualEndpoint
    {d : ℕ} {parameters : Proposition325Parameters} (hd : 2 ≤ d)
    {f0 : OneParticleProbabilityDensity d} {T beta A : ℝ} {q : TimeDependentDensity d}
    (positiveBeta : 0 < beta) (_nonnegativeA : 0 ≤ A)
    (finiteSol : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (maxwellian : maxwellianEssSupBound beta A q T)
    (timeIn : (parameters.finalTime : ℝ) ∈ Set.Icc 0 T)
    (s : ℕ) (_positiveS : 1 ≤ s) (_cap : s ≤ parameters.A parameters.L) :
    let qReal := fun phase => (q (parameters.finalTime : ℝ) phase).toReal
    AEMeasurable (fun head : Configuration d s => (∏ label, qReal (head label)) -
      (boltzmannProductComparison parameters.epsilon s (q (parameters.finalTime : ℝ)) head).toReal) volume ∧
      (∫⁻ head : Configuration d s, ENNReal.ofReal
        |(∏ label, qReal (head label)) -
          (boltzmannProductComparison parameters.epsilon s
            (q (parameters.finalTime : ℝ)) head).toReal|) ≤
        blueprintOverlapBudget (d := d) parameters beta A s := by
  intro qReal
  have qMeas := finiteSol.measurable_on_interval (parameters.finalTime : ℝ) timeIn
  have qRealMeas : Measurable qReal := finiteSol.measurable_toReal _ timeIn
  have qTensorMeas : Measurable (fun head : Configuration d s =>
      ∏ label, qReal (head label)) :=
    Finset.measurable_prod _ (fun label _ => qRealMeas.comp (measurable_pi_apply label))
  have comparisonMeas := ENNReal.measurable_toReal.comp
    (measurable_boltzmannProductComparison parameters.epsilon s
      (q (parameters.finalTime : ℝ)) qMeas)
  refine ⟨(qTensorMeas.sub comparisonMeas).aemeasurable, ?_⟩
  have same (head : Configuration d s) : ENNReal.ofReal
      |(∏ label, qReal (head label)) -
        (boltzmannProductComparison parameters.epsilon s
          (q (parameters.finalTime : ℝ)) head).toReal| =
      (nonoverlapSet d s parameters.epsilon)ᶜ.indicator
        (productDensity (q (parameters.finalTime : ℝ))) head := by
    by_cases inside : Nonoverlap parameters.epsilon head
    · have outside : head ∉ (nonoverlapSet d s parameters.epsilon)ᶜ := by
        exact fun member => member inside
      rw [Set.indicator_of_notMem outside, boltzmannProductComparison_toReal,
        nonoverlapIndicator_of_nonoverlap inside]
      change ENNReal.ofReal |(∏ label, qReal (head label)) -
        (∏ label, qReal (head label)) * (1 : ℝ≥0∞).toReal| = 0
      simp only [ENNReal.toReal_one, mul_one, sub_self, abs_zero, ENNReal.ofReal_zero]
    · have belongs : head ∈ (nonoverlapSet d s parameters.epsilon)ᶜ := inside
      rw [Set.indicator_of_mem belongs, boltzmannProductComparison_toReal,
        nonoverlapIndicator_of_not_nonoverlap inside]
      change ENNReal.ofReal |(∏ label, qReal (head label)) -
        (∏ label, qReal (head label)) * (0 : ℝ≥0∞).toReal| = _
      rw [ENNReal.toReal_zero, mul_zero, sub_zero]
      have productNonnegative : 0 ≤ ∏ label, qReal (head label) :=
        Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
      rw [abs_of_nonneg productNonnegative,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
      apply Finset.prod_congr rfl
      intro label _
      exact finiteSol.ofReal_toReal _ timeIn (head label)
  have overlap := lintegral_productDensity_compl_nonoverlapSet_le_of_essSup
    (s := s) qMeas (by positivity : 0 < 2 * beta) (maxwellian _ timeIn)
    (theoremOneClassical_totalMass_eq_one f0 finiteSol positiveBeta maxwellian timeIn)
    (by omega : 0 < d) parameters.epsilon
  calc
    _ = ∫⁻ head : Configuration d s,
        (nonoverlapSet d s parameters.epsilon)ᶜ.indicator
          (productDensity (q (parameters.finalTime : ℝ))) head := lintegral_congr same
    _ = ∫⁻ head in (nonoverlapSet d s parameters.epsilon)ᶜ,
        productDensity (q (parameters.finalTime : ℝ)) head :=
      lintegral_indicator (measurableSet_nonoverlapSet d s parameters.epsilon).compl _
    _ ≤ blueprintOverlapBudget (d := d) parameters beta A s := overlap

open BlueprintActualCoveredNativeLayerRecursion Section14ActualCompletePointwiseCoveredNativeRecursion

/-- The actual terminal tensor row on the COVERED factor family,
satisfying the exact Step-3 budget. This is the bridge-1 route-A covered
endpoint, appended beside the legacy native one; the covered Through's
actualAE and bound fields replace their native counterparts verbatim,
and no frozen declaration above is altered. -/
theorem coveredTensorFrom61_actualEndpoint
    {d : ℕ} {parameters : Proposition325Parameters}
    {hd : 2 ≤ d}
    {two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n}
    {f0 : OneParticleProbabilityDensity d} {finite : ∀ phase, f0 phase ≠ ⊤}
    {T beta A : ℝ} {q : TimeDependentDensity d}
    (positiveBeta : 0 < beta) (_nonnegativeA : 0 ≤ A)
    (finiteSol : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (maxwellian : maxwellianEssSupBound beta A q T)
    (timeIn : (parameters.finalTime : ℝ) ∈ Set.Icc 0 T)
    (covered : ActualCoveredProposition61Through parameters hd two f0 finite beta q parameters.L)
    (s : ℕ) (positiveS : 1 ≤ s) (_cap : s ≤ parameters.A parameters.L) :
    let factor := actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime
    let qReal := fun phase => (q (parameters.finalTime : ℝ) phase).toReal
    AEMeasurable (fun head : Configuration d s =>
      (∏ label, factor (head label)) - ∏ label, qReal (head label)) volume ∧
      (∫⁻ head : Configuration d s, ENNReal.ofReal
        |(∏ label, factor (head label)) - ∏ label, qReal (head label)|) ≤
          blueprintTensorBudget (d := d) parameters beta s := by
  intro factor qReal
  have factorMeas : Measurable factor :=
    (actualMeasurableLayerApproximation parameters hd two f0 finite).measurable_phase _
  have qRealMeas : Measurable qReal := finiteSol.measurable_toReal _ timeIn
  have coveredAE :
      (actualCompletePointwiseCoveredNativeLayerFactors parameters hd two f0 finite
        parameters.L).1 =ᵐ[volume] factor := by
    have same := covered.actualAE parameters.L le_rfl
    rw [(terminal_clock_readback parameters).1] at same
    exact same
  have coveredBound := covered.bound parameters.L le_rfl
  rw [(terminal_clock_readback parameters).2] at coveredBound
  change bolNormReal (layerBeta parameters.L beta parameters.L)
    (fun phase => (actualCompletePointwiseCoveredNativeLayerFactors parameters hd two f0 finite
      parameters.L).1 phase - qReal phase) ≤
      ENNReal.ofReal (parameters.epsilon ^ layerTheta parameters.L d parameters.L) at coveredBound
  have coveredGap : (∫⁻ phase : PhasePoint d, ENNReal.ofReal
      |(actualCompletePointwiseCoveredNativeLayerFactors parameters hd two f0 finite
        parameters.L).1 phase - qReal phase|) ≤
      blueprintOneParticleGap (d := d) parameters beta := by
    have converted := lintegral_ofReal_abs_le_bolNormReal
      (beta := layerBeta parameters.L beta parameters.L)
      (latticeBallsCover_all_dimensions d)
      (fun phase => (actualCompletePointwiseCoveredNativeLayerFactors parameters hd two f0 finite
        parameters.L).1 phase - qReal phase)
    exact converted.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl coveredBound))
  have actualGap : (∫⁻ phase : PhasePoint d,
      ENNReal.ofReal |factor phase - qReal phase|) ≤
      blueprintOneParticleGap (d := d) parameters beta := by
    have same : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase - qReal phase|) =
        ∫⁻ phase : PhasePoint d, ENNReal.ofReal
          |(actualCompletePointwiseCoveredNativeLayerFactors parameters hd two f0 finite
            parameters.L).1 phase - qReal phase| := by
      apply lintegral_congr_ae
      filter_upwards [coveredAE] with phase equal
      rw [equal]
    exact same.le.trans coveredGap
  have qMass : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |qReal phase|) = 1 := by
    calc
      _ = ∫⁻ phase : PhasePoint d, q (parameters.finalTime : ℝ) phase := by
        apply lintegral_congr
        intro phase
        change ENNReal.ofReal |(q (parameters.finalTime : ℝ) phase).toReal| = _
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact finiteSol.ofReal_toReal _ timeIn phase
      _ = 1 := theoremOneClassical_totalMass_eq_one f0 finiteSol positiveBeta maxwellian timeIn
  have factorMass : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase|) ≤
      1 + blueprintOneParticleGap (d := d) parameters beta := by
    calc
      _ ≤ ∫⁻ phase : PhasePoint d,
          ENNReal.ofReal |qReal phase| + ENNReal.ofReal |factor phase - qReal phase| := by
        apply lintegral_mono
        intro phase
        change ENNReal.ofReal |factor phase| ≤
          ENNReal.ofReal |qReal phase| + ENNReal.ofReal |factor phase - qReal phase|
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        calc
          |factor phase| = |qReal phase + (factor phase - qReal phase)| := by
            congr 1
            ring
          _ ≤ |qReal phase| + |factor phase - qReal phase| := abs_add_le _ _
      _ = (∫⁻ phase : PhasePoint d, ENNReal.ofReal |qReal phase|) +
          ∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase - qReal phase| :=
        lintegral_add_left' qRealMeas.abs.ennreal_ofReal.aemeasurable _
      _ ≤ _ := add_le_add qMass.le actualGap
  have qMassBound : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |qReal phase|) ≤
      1 + blueprintOneParticleGap (d := d) parameters beta :=
    qMass.le.trans (le_add_right le_rfl)
  have factorTensorMeas : Measurable (fun head : Configuration d s =>
      ∏ label, factor (head label)) :=
    Finset.measurable_prod _ (fun label _ => factorMeas.comp (measurable_pi_apply label))
  have qTensorMeas : Measurable (fun head : Configuration d s =>
      ∏ label, qReal (head label)) :=
    Finset.measurable_prod _ (fun label _ => qRealMeas.comp (measurable_pi_apply label))
  refine ⟨(factorTensorMeas.sub qTensorMeas).aemeasurable, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  calc
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) *
        (1 + blueprintOneParticleGap (d := d) parameters beta) ^ n *
          ∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase - qReal phase| :=
      lintegral_prod_sub_le factorMeas qRealMeas factorMass qMassBound n
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) *
        (1 + blueprintOneParticleGap (d := d) parameters beta) ^ n *
          blueprintOneParticleGap (d := d) parameters beta := mul_le_mul' le_rfl actualGap
    _ = blueprintTensorBudget (d := d) parameters beta (n + 1) := by
      simp only [blueprintTensorBudget, Nat.add_sub_cancel]

end
end Boltzmann.Main.BlueprintActualTensorOverlapBridges
