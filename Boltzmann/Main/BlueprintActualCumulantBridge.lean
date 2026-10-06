module

public import Boltzmann.Main.BlueprintActualTensorOverlapBridges
public import Boltzmann.HardSphere.Section5ActualAllocatedRootProduct
public import Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion

/-!
# The actual terminal cumulant endpoint for I4 Step 4

The Step-4 endpoint supplies `cumulantsFrom63` in the actual
`BlueprintActualPageSixtyTwoBridges` constructor below. It uses the same constructed
coherent cumulant, measurable factor, terminal clock L*tau and ordinary
configuration volume. Only the original nonempty subsets H of [s] occur.

Measurable representatives are used inside this one finite sum, with the
original cumulant recovered by actual root-restriction null-set pullback.
No new coherent family, all-H estimate, pointwise expansion or legacy common
context is assumed. The factor mass is obtained by consuming the actual
Step-3 endpoint at one particle and the same q's proved unit mass.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.BlueprintActualCumulantBridge

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Kinetic
open Boltzmann.Estimates Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualResidualFamilyIteration Section5ActualMeasurableLayerApproximation
open BlueprintNativeLayerRecursion Section14ActualFNativePaperStep
open BlueprintActualTensorOverlapBridges
open scoped ENNReal NNReal BigOperators

noncomputable section

private def actualSubsets (s : ℕ) :
    PaperLabelSubset s ≃ {H : Finset ℕ // H ⊆ Finset.Icc 1 s} :=
  Equiv.subtypeEquivRight (fun H => by
    simp only [Finset.mem_powerset, paperParticleLabelSet])

private def emptySubset (s : ℕ) : PaperLabelSubset s :=
  ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩

private theorem nonempty_iff_ne_empty {s : ℕ} (H : PaperLabelSubset s) :
    H.1.Nonempty ↔ H ≠ emptySubset s := by
  rw [Finset.nonempty_iff_ne_empty]
  constructor
  · intro nonempty equal
    exact nonempty (congrArg Subtype.val equal)
  · intro different equal
    exact different (Subtype.ext equal)

private theorem nonemptySubsets_eq_erase (s : ℕ) :
    Finset.univ.filter (fun H : PaperLabelSubset s => H.1.Nonempty) =
      Finset.univ.erase (emptySubset s) := by
  ext H
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
    true_and, and_true, nonempty_iff_ne_empty]

private theorem coherent_eq_paper_sum {d s : ℕ} (factor : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (paper : PaperConfiguration d s) :
    actualCoherentTensorDensity s factor cumulant paper =
      ∑ H : PaperLabelSubset s, oneParticleTensorComplement factor H.1 paper *
        cumulant.coherent.value H.1 (restrictPaperConfiguration H paper) := by
  unfold actualCoherentTensorDensity
  rw [← (actualSubsets s).tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro H _
  rfl

private theorem coherent_sub_tensor_eq_nonempty {d s : ℕ} (factor : PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (paper : PaperConfiguration d s) :
    actualCoherentTensorDensity s factor cumulant paper -
        oneParticleTensorComplement factor ∅ paper =
      ∑ H ∈ Finset.univ.filter (fun H : PaperLabelSubset s => H.1.Nonempty),
        oneParticleTensorComplement factor H.1 paper *
          cumulant.coherent.value H.1 (restrictPaperConfiguration H paper) := by
  let term := fun H : PaperLabelSubset s =>
    oneParticleTensorComplement factor H.1 paper *
      cumulant.coherent.value H.1 (restrictPaperConfiguration H paper)
  have split : (∑ H : PaperLabelSubset s, term H) =
      (∑ H ∈ Finset.univ.erase (emptySubset s), term H) + term (emptySubset s) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  have empty : term (emptySubset s) = oneParticleTensorComplement factor ∅ paper := by
    change oneParticleTensorComplement factor ∅ paper *
      cumulant.coherent.value ∅ (restrictPaperConfiguration (emptySubset s) paper) = _
    rw [cumulant.empty_eq_one, mul_one]
  rw [coherent_eq_paper_sum, nonemptySubsets_eq_erase]
  change (∑ H : PaperLabelSubset s, term H) - _ = _
  rw [split, empty]
  ring

private theorem complement_card {s : ℕ} (H : PaperLabelSubset s) :
    Fintype.card {label : PaperParticleLabel s // label.1 ∉ H.1} = s - H.1.card := by
  rw [Fintype.card_subtype_compl (fun label : PaperParticleLabel s => label.1 ∈ H.1),
    Fintype.card_congr (paperParticleLabelEquivFin s), Fintype.card_fin,
    Fintype.card_congr (paperLabelSubtypeEquiv H), Fintype.card_coe]

private theorem terminal_factor_mass
    {d : ℕ} {parameters : Proposition325Parameters}
    {geometry : NativeRecursionGeometry parameters} {hd : 2 ≤ d}
    {two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n}
    {f0 : OneParticleProbabilityDensity d} {finite : ∀ phase, f0 phase ≠ ⊤}
    {T beta A : ℝ} {q : TimeDependentDensity d}
    (positiveBeta : 0 < beta) (nonnegativeA : 0 ≤ A)
    (finiteSol : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (maxwellian : maxwellianEssSupBound beta A q T)
    (timeIn : (parameters.finalTime : ℝ) ∈ Set.Icc 0 T)
    (native : NativeProposition61Through parameters geometry hd two f0 finite beta q parameters.L)
    (capOne : 1 ≤ parameters.A parameters.L) :
    (∫⁻ phase : PhasePoint d, ENNReal.ofReal
      |actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime phase|) ≤
        1 + blueprintOneParticleGap (d := d) parameters beta := by
  let factor := actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime
  let qReal := fun phase => (q (parameters.finalTime : ℝ) phase).toReal
  have factorMeas : Measurable factor :=
    (actualMeasurableLayerApproximation parameters hd two f0 finite).measurable_phase _
  have qRealMeas : Measurable qReal := finiteSol.measurable_toReal _ timeIn
  have one := (tensorFrom61_actualEndpoint positiveBeta nonnegativeA finiteSol maxwellian
    timeIn native 1 le_rfl capOne).2
  have oneRead : (∫⁻ head : Configuration d 1, ENNReal.ofReal
      |(∏ label, factor (head label)) - ∏ label, qReal (head label)|) =
        ∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase - qReal phase| := by
    rw [← (volume_preserving_funUnique (Fin 1) (PhasePoint d)).lintegral_comp
      (f := fun phase : PhasePoint d => ENNReal.ofReal |factor phase - qReal phase|)
      (factorMeas.sub qRealMeas).abs.ennreal_ofReal]
    apply lintegral_congr
    intro head
    simp
  have gap : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase - qReal phase|) ≤
      blueprintOneParticleGap (d := d) parameters beta := by
    rw [oneRead] at one
    simpa only [blueprintTensorBudget, Nat.cast_one, Nat.sub_self, pow_zero, one_mul] using one
  have qMass : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |qReal phase|) = 1 := by
    calc
      _ = ∫⁻ phase : PhasePoint d, q (parameters.finalTime : ℝ) phase := by
        apply lintegral_congr
        intro phase
        change ENNReal.ofReal |(q (parameters.finalTime : ℝ) phase).toReal| = _
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact finiteSol.ofReal_toReal _ timeIn phase
      _ = 1 := theoremOneClassical_totalMass_eq_one f0 finiteSol positiveBeta maxwellian timeIn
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
        _ ≤ _ := abs_add_le _ _
    _ = (∫⁻ phase : PhasePoint d, ENNReal.ofReal |qReal phase|) +
        ∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase - qReal phase| :=
      lintegral_add_left' qRealMeas.abs.ennreal_ofReal.aemeasurable _
    _ ≤ _ := add_le_add qMass.le gap

/-- Actual Step 4 for the original nonempty paper subsets of a capped
sector. The only small cumulant estimate is the same terminal actual (6.3)
supplied by the field's own producer; the factor mass uses the same native
Through input and finite classical q as the final I4 constructor. -/
theorem cumulantsFrom63_actualEndpoint
    {d : ℕ} {parameters : Proposition325Parameters}
    {geometry : NativeRecursionGeometry parameters} {hd : 2 ≤ d}
    {two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n}
    {f0 : OneParticleProbabilityDensity d} {finite : ∀ phase, f0 phase ≠ ⊤}
    {T beta A C14 : ℝ} {q : TimeDependentDensity d}
    (positiveBeta : 0 < beta) (nonnegativeA : 0 ≤ A)
    (finiteSol : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (maxwellian : maxwellianEssSupBound beta A q T)
    (timeIn : (parameters.finalTime : ℝ) ∈ Set.Icc 0 T)
    (native : NativeProposition61Through parameters geometry hd two f0 finite beta q parameters.L)
    (capped : BlueprintActualEquation63 parameters hd two f0 finite C14
      ⟨parameters.L, Finset.mem_Icc.mpr ⟨parameters.L_positive, le_rfl⟩⟩)
    (s : ℕ) (positiveS : 1 ≤ s) (cap : s ≤ parameters.A parameters.L) :
    let factor := actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime
    let actual := actualConstructedLayerState parameters hd two (fun phase => (f0 phase).toReal)
      (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) parameters.L
    AEMeasurable (fun head : Configuration d s =>
      actualCoherentTensorDensity s factor actual.2 ((paperConfigurationMeasurableEquiv d s).symm head) -
        ∏ label, factor (head label)) volume ∧
      (∫⁻ head : Configuration d s, ENNReal.ofReal
        |actualCoherentTensorDensity s factor actual.2 ((paperConfigurationMeasurableEquiv d s).symm head) -
          ∏ label, factor (head label)|) ≤
        blueprintCumulantBudget (d := d) parameters beta C14 s := by
  intro factor actual
  let cumulant := actual.2
  have spec := (actualMeasurableLayerApproximation_spec parameters hd two f0 finite).2
    parameters.L le_rfl
  have cumulantL1 : ∀ H, Integrable (cumulant.coherent.value H) := spec.2.2.1
  have factorMeas : Measurable factor :=
    (actualMeasurableLayerApproximation parameters hd two f0 finite).measurable_phase _
  have factorMass : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase|) ≤
      1 + blueprintOneParticleGap (d := d) parameters beta :=
    terminal_factor_mass positiveBeta nonnegativeA finiteSol maxwellian timeIn native
      (positiveS.trans cap)
  let t := Finset.univ.filter (fun H : PaperLabelSubset s => H.1.Nonempty)
  let rep := fun H : PaperLabelSubset s =>
    (cumulantL1 H.1).aestronglyMeasurable.mk (cumulant.coherent.value H.1)
  have repMeas (H : PaperLabelSubset s) : Measurable (rep H) :=
    AEStronglyMeasurable.measurable_mk _
  have repAE (H : PaperLabelSubset s) : cumulant.coherent.value H.1 =ᵐ[volume] rep H :=
    (cumulantL1 H.1).aestronglyMeasurable.ae_eq_mk
  have projected (H : PaperLabelSubset s) :
      (fun paper : PaperConfiguration d s =>
        cumulant.coherent.value H.1 (restrictPaperConfiguration H paper)) =ᵐ[volume]
      fun paper => rep H (restrictPaperConfiguration H paper) :=
    (actualRootRestriction_quasiMeasurePreserving (d := d)
      (Finset.mem_powerset.mp H.2)).ae (repAE H)
  let term := fun (H : PaperLabelSubset s) (paper : PaperConfiguration d s) =>
    oneParticleTensorComplement factor H.1 paper * rep H (restrictPaperConfiguration H paper)
  have termMeas (H : PaperLabelSubset s) : Measurable (term H) :=
    (measurable_oneParticleTensorComplement factorMeas H.1).mul
      ((repMeas H).comp (measurable_restrictPaperConfiguration H))
  let sum := fun paper : PaperConfiguration d s => ∑ H ∈ t, term H paper
  have sumMeas : Measurable sum :=
    Finset.measurable_sum t (fun H _ => termMeas H)
  have rowAE : (fun paper : PaperConfiguration d s =>
      actualCoherentTensorDensity s factor cumulant paper -
        oneParticleTensorComplement factor ∅ paper) =ᵐ[volume] sum := by
    filter_upwards [ae_all_iff.mpr projected] with paper each
    rw [coherent_sub_tensor_eq_nonempty]
    change (∑ H ∈ t, oneParticleTensorComplement factor H.1 paper *
      cumulant.coherent.value H.1 (restrictPaperConfiguration H paper)) = _
    apply Finset.sum_congr rfl
    intro H _
    exact congrArg (fun value => oneParticleTensorComplement factor H.1 paper * value) (each H)
  have sumNorm : (∫⁻ paper : PaperConfiguration d s, ENNReal.ofReal |sum paper|) ≤
      ∑ H ∈ t, (∫⁻ root : LabelConfiguration d H.1, ENNReal.ofReal |rep H root|) *
        (∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase|) ^
          Fintype.card {label : PaperParticleLabel s // label.1 ∉ H.1} := by
    refine (lintegral_ofReal_abs_sum_le t term (fun H _ => termMeas H)).trans_eq ?_
    apply Finset.sum_congr rfl
    intro H _
    exact lintegral_cumulantTerm_eq H factorMeas (repMeas H)
  have sumBudget : (∫⁻ paper : PaperConfiguration d s, ENNReal.ofReal |sum paper|) ≤
      blueprintCumulantBudget (d := d) parameters beta C14 s := by
    apply sumNorm.trans
    change (∑ H ∈ t, _) ≤ ∑ H ∈ t, _
    apply Finset.sum_le_sum
    intro H belongs
    have nonempty : H.1.Nonempty := (Finset.mem_filter.mp belongs).2
    have included := Finset.mem_powerset.mp H.2
    have positiveLabels : ∀ label ∈ H.1, 1 ≤ label := by
      intro label member
      exact (Finset.mem_Icc.mp (included member)).1
    have cardS : H.1.card ≤ s := by
      have bound := Finset.card_le_card included
      simpa only [paperParticleLabelSet, Nat.card_Icc, Nat.add_sub_cancel] using bound
    have originalBound := capped H.1 nonempty positiveLabels (cardS.trans cap)
    change (∫⁻ root : LabelConfiguration d H.1,
      ENNReal.ofReal |cumulant.coherent.value H.1 root|) ≤
        ENNReal.ofReal (parameters.epsilon ^
          (initialLinkUpsilon d / 3 + (H.1.card : ℝ) / C14)) at originalBound
    have repBound : (∫⁻ root : LabelConfiguration d H.1, ENNReal.ofReal |rep H root|) ≤
        ENNReal.ofReal (parameters.epsilon ^
          (initialLinkUpsilon d / 3 + (H.1.card : ℝ) / C14)) := by
      have same : (∫⁻ root : LabelConfiguration d H.1, ENNReal.ofReal |rep H root|) =
          ∫⁻ root : LabelConfiguration d H.1,
            ENNReal.ofReal |cumulant.coherent.value H.1 root| := by
        apply lintegral_congr_ae
        filter_upwards [repAE H] with root equal
        rw [equal]
      exact same.le.trans originalBound
    rw [complement_card H]
    exact mul_le_mul' repBound (pow_le_pow_left' factorMass _)
  let chart := (paperConfigurationMeasurableEquiv d s).symm
  have preserving : MeasurePreserving chart volume volume :=
    (measurePreserving_paperConfigurationToConfiguration d s).symm
      (paperConfigurationMeasurableEquiv d s)
  have actualRowAE : (fun head : Configuration d s =>
      actualCoherentTensorDensity s factor actual.2 (chart head) -
        ∏ label, factor (head label)) =ᵐ[volume] fun head => sum (chart head) := by
    have pulled := preserving.quasiMeasurePreserving.ae rowAE
    filter_upwards [pulled] with head equal
    change actualCoherentTensorDensity s factor cumulant (chart head) -
      oneParticleTensorComplement factor ∅ (chart head) = sum (chart head) at equal
    rw [oneParticleTensorComplement_empty_symm_apply] at equal
    exact equal
  refine ⟨(sumMeas.comp chart.measurable).aemeasurable.congr actualRowAE.symm, ?_⟩
  calc
    _ = ∫⁻ head : Configuration d s, ENNReal.ofReal |sum (chart head)| := by
      apply lintegral_congr_ae
      filter_upwards [actualRowAE] with head equal
      rw [equal]
    _ = ∫⁻ paper : PaperConfiguration d s, ENNReal.ofReal |sum paper| :=
      preserving.lintegral_comp sumMeas.abs.ennreal_ofReal
    _ ≤ _ := sumBudget

/-- The actual page-62 record for the same finite classical solution,
terminal factor, constructed cumulant and terminal clock. Its three fields
consume exactly the actual Step-3, Step-4 and Step-5 endpoints. Native Through
and terminal capped (6.3) remain the corresponding fields' original inputs;
no desired row bound or factor mass is assumed. -/
theorem actualPageSixtyTwoBridges_of_finiteClassical
    {d : ℕ} {parameters : Proposition325Parameters}
    {geometry : NativeRecursionGeometry parameters} {hd : 2 ≤ d}
    {two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n}
    {f0 : OneParticleProbabilityDensity d} {finite : ∀ phase, f0 phase ≠ ⊤}
    {T beta A C14 : ℝ} {q : TimeDependentDensity d}
    (positiveBeta : 0 < beta) (nonnegativeA : 0 ≤ A)
    (finiteSol : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (maxwellian : maxwellianEssSupBound beta A q T)
    (timeIn : (parameters.finalTime : ℝ) ∈ Set.Icc 0 T) :
    BlueprintActualPageSixtyTwoBridges parameters geometry hd two f0 finite beta A C14 q := by
  refine { tensorFrom61 := ?_, cumulantsFrom63 := ?_, excludedOverlap := ?_ }
  · intro native s positiveS cap
    exact tensorFrom61_actualEndpoint positiveBeta nonnegativeA finiteSol maxwellian
      timeIn native s positiveS cap
  · intro native capped s positiveS cap
    exact cumulantsFrom63_actualEndpoint positiveBeta nonnegativeA finiteSol maxwellian
      timeIn native capped s positiveS cap
  · intro s positiveS cap
    exact excludedOverlap_actualEndpoint hd positiveBeta nonnegativeA finiteSol maxwellian
      timeIn s positiveS cap

open BlueprintActualCoveredNativeLayerRecursion Section14ActualCompletePointwiseCoveredNativeRecursion

/-- The terminal factor mass on the COVERED factor family, through the
covered Step-3 endpoint. Bridge-1 route-A covered companion of
`terminal_factor_mass`; no frozen declaration above is altered. -/
private theorem coveredTerminal_factor_mass
    {d : ℕ} {parameters : Proposition325Parameters}
    {hd : 2 ≤ d}
    {two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n}
    {f0 : OneParticleProbabilityDensity d} {finite : ∀ phase, f0 phase ≠ ⊤}
    {T beta A : ℝ} {q : TimeDependentDensity d}
    (positiveBeta : 0 < beta) (nonnegativeA : 0 ≤ A)
    (finiteSol : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (maxwellian : maxwellianEssSupBound beta A q T)
    (timeIn : (parameters.finalTime : ℝ) ∈ Set.Icc 0 T)
    (covered : ActualCoveredProposition61Through parameters hd two f0 finite beta q parameters.L)
    (capOne : 1 ≤ parameters.A parameters.L) :
    (∫⁻ phase : PhasePoint d, ENNReal.ofReal
      |actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime phase|) ≤
        1 + blueprintOneParticleGap (d := d) parameters beta := by
  let factor := actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime
  let qReal := fun phase => (q (parameters.finalTime : ℝ) phase).toReal
  have factorMeas : Measurable factor :=
    (actualMeasurableLayerApproximation parameters hd two f0 finite).measurable_phase _
  have qRealMeas : Measurable qReal := finiteSol.measurable_toReal _ timeIn
  have one := (coveredTensorFrom61_actualEndpoint positiveBeta nonnegativeA finiteSol maxwellian
    timeIn covered 1 le_rfl capOne).2
  have oneRead : (∫⁻ head : Configuration d 1, ENNReal.ofReal
      |(∏ label, factor (head label)) - ∏ label, qReal (head label)|) =
        ∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase - qReal phase| := by
    rw [← (volume_preserving_funUnique (Fin 1) (PhasePoint d)).lintegral_comp
      (f := fun phase : PhasePoint d => ENNReal.ofReal |factor phase - qReal phase|)
      (factorMeas.sub qRealMeas).abs.ennreal_ofReal]
    apply lintegral_congr
    intro head
    simp
  have gap : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase - qReal phase|) ≤
      blueprintOneParticleGap (d := d) parameters beta := by
    rw [oneRead] at one
    simpa only [blueprintTensorBudget, Nat.cast_one, Nat.sub_self, pow_zero, one_mul] using one
  have qMass : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |qReal phase|) = 1 := by
    calc
      _ = ∫⁻ phase : PhasePoint d, q (parameters.finalTime : ℝ) phase := by
        apply lintegral_congr
        intro phase
        change ENNReal.ofReal |(q (parameters.finalTime : ℝ) phase).toReal| = _
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact finiteSol.ofReal_toReal _ timeIn phase
      _ = 1 := theoremOneClassical_totalMass_eq_one f0 finiteSol positiveBeta maxwellian timeIn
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
        _ ≤ _ := abs_add_le _ _
    _ = (∫⁻ phase : PhasePoint d, ENNReal.ofReal |qReal phase|) +
        ∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase - qReal phase| :=
      lintegral_add_left' qRealMeas.abs.ennreal_ofReal.aemeasurable _
    _ ≤ _ := add_le_add qMass.le gap

/-- Actual Step 4 on the COVERED factor family for the original nonempty
paper subsets of a capped sector. The only small cumulant estimate is
the same terminal actual (6.3); the factor mass uses the same covered
Through input and finite classical q. Bridge-1 route-A covered companion
of `cumulantsFrom63_actualEndpoint`. -/
theorem coveredCumulantsFrom63_actualEndpoint
    {d : ℕ} {parameters : Proposition325Parameters}
    {hd : 2 ≤ d}
    {two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n}
    {f0 : OneParticleProbabilityDensity d} {finite : ∀ phase, f0 phase ≠ ⊤}
    {T beta A C14 : ℝ} {q : TimeDependentDensity d}
    (positiveBeta : 0 < beta) (nonnegativeA : 0 ≤ A)
    (finiteSol : FiniteIntervalClassicalBoltzmannSolution T f0 q)
    (maxwellian : maxwellianEssSupBound beta A q T)
    (timeIn : (parameters.finalTime : ℝ) ∈ Set.Icc 0 T)
    (covered : ActualCoveredProposition61Through parameters hd two f0 finite beta q parameters.L)
    (capped : BlueprintActualEquation63 parameters hd two f0 finite C14
      ⟨parameters.L, Finset.mem_Icc.mpr ⟨parameters.L_positive, le_rfl⟩⟩)
    (s : ℕ) (positiveS : 1 ≤ s) (cap : s ≤ parameters.A parameters.L) :
    let factor := actualMeasurableLayerApproximation parameters hd two f0 finite parameters.finalTime
    let actual := actualConstructedLayerState parameters hd two (fun phase => (f0 phase).toReal)
      (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) parameters.L
    AEMeasurable (fun head : Configuration d s =>
      actualCoherentTensorDensity s factor actual.2 ((paperConfigurationMeasurableEquiv d s).symm head) -
        ∏ label, factor (head label)) volume ∧
      (∫⁻ head : Configuration d s, ENNReal.ofReal
        |actualCoherentTensorDensity s factor actual.2 ((paperConfigurationMeasurableEquiv d s).symm head) -
          ∏ label, factor (head label)|) ≤
        blueprintCumulantBudget (d := d) parameters beta C14 s := by
  intro factor actual
  let cumulant := actual.2
  have spec := (actualMeasurableLayerApproximation_spec parameters hd two f0 finite).2
    parameters.L le_rfl
  have cumulantL1 : ∀ H, Integrable (cumulant.coherent.value H) := spec.2.2.1
  have factorMeas : Measurable factor :=
    (actualMeasurableLayerApproximation parameters hd two f0 finite).measurable_phase _
  have factorMass : (∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase|) ≤
      1 + blueprintOneParticleGap (d := d) parameters beta :=
    coveredTerminal_factor_mass positiveBeta nonnegativeA finiteSol maxwellian timeIn covered
      (positiveS.trans cap)
  let t := Finset.univ.filter (fun H : PaperLabelSubset s => H.1.Nonempty)
  let rep := fun H : PaperLabelSubset s =>
    (cumulantL1 H.1).aestronglyMeasurable.mk (cumulant.coherent.value H.1)
  have repMeas (H : PaperLabelSubset s) : Measurable (rep H) :=
    AEStronglyMeasurable.measurable_mk _
  have repAE (H : PaperLabelSubset s) : cumulant.coherent.value H.1 =ᵐ[volume] rep H :=
    (cumulantL1 H.1).aestronglyMeasurable.ae_eq_mk
  have projected (H : PaperLabelSubset s) :
      (fun paper : PaperConfiguration d s =>
        cumulant.coherent.value H.1 (restrictPaperConfiguration H paper)) =ᵐ[volume]
      fun paper => rep H (restrictPaperConfiguration H paper) :=
    (actualRootRestriction_quasiMeasurePreserving (d := d)
      (Finset.mem_powerset.mp H.2)).ae (repAE H)
  let term := fun (H : PaperLabelSubset s) (paper : PaperConfiguration d s) =>
    oneParticleTensorComplement factor H.1 paper * rep H (restrictPaperConfiguration H paper)
  have termMeas (H : PaperLabelSubset s) : Measurable (term H) :=
    (measurable_oneParticleTensorComplement factorMeas H.1).mul
      ((repMeas H).comp (measurable_restrictPaperConfiguration H))
  let sum := fun paper : PaperConfiguration d s => ∑ H ∈ t, term H paper
  have sumMeas : Measurable sum :=
    Finset.measurable_sum t (fun H _ => termMeas H)
  have rowAE : (fun paper : PaperConfiguration d s =>
      actualCoherentTensorDensity s factor cumulant paper -
        oneParticleTensorComplement factor ∅ paper) =ᵐ[volume] sum := by
    filter_upwards [ae_all_iff.mpr projected] with paper each
    rw [coherent_sub_tensor_eq_nonempty]
    change (∑ H ∈ t, oneParticleTensorComplement factor H.1 paper *
      cumulant.coherent.value H.1 (restrictPaperConfiguration H paper)) = _
    apply Finset.sum_congr rfl
    intro H _
    exact congrArg (fun value => oneParticleTensorComplement factor H.1 paper * value) (each H)
  have sumNorm : (∫⁻ paper : PaperConfiguration d s, ENNReal.ofReal |sum paper|) ≤
      ∑ H ∈ t, (∫⁻ root : LabelConfiguration d H.1, ENNReal.ofReal |rep H root|) *
        (∫⁻ phase : PhasePoint d, ENNReal.ofReal |factor phase|) ^
          Fintype.card {label : PaperParticleLabel s // label.1 ∉ H.1} := by
    refine (lintegral_ofReal_abs_sum_le t term (fun H _ => termMeas H)).trans_eq ?_
    apply Finset.sum_congr rfl
    intro H _
    exact lintegral_cumulantTerm_eq H factorMeas (repMeas H)
  have sumBudget : (∫⁻ paper : PaperConfiguration d s, ENNReal.ofReal |sum paper|) ≤
      blueprintCumulantBudget (d := d) parameters beta C14 s := by
    apply sumNorm.trans
    change (∑ H ∈ t, _) ≤ ∑ H ∈ t, _
    apply Finset.sum_le_sum
    intro H belongs
    have nonempty : H.1.Nonempty := (Finset.mem_filter.mp belongs).2
    have included := Finset.mem_powerset.mp H.2
    have positiveLabels : ∀ label ∈ H.1, 1 ≤ label := by
      intro label member
      exact (Finset.mem_Icc.mp (included member)).1
    have cardS : H.1.card ≤ s := by
      have bound := Finset.card_le_card included
      simpa only [paperParticleLabelSet, Nat.card_Icc, Nat.add_sub_cancel] using bound
    have originalBound := capped H.1 nonempty positiveLabels (cardS.trans cap)
    change (∫⁻ root : LabelConfiguration d H.1,
      ENNReal.ofReal |cumulant.coherent.value H.1 root|) ≤
        ENNReal.ofReal (parameters.epsilon ^
          (initialLinkUpsilon d / 3 + (H.1.card : ℝ) / C14)) at originalBound
    have repBound : (∫⁻ root : LabelConfiguration d H.1, ENNReal.ofReal |rep H root|) ≤
        ENNReal.ofReal (parameters.epsilon ^
          (initialLinkUpsilon d / 3 + (H.1.card : ℝ) / C14)) := by
      have same : (∫⁻ root : LabelConfiguration d H.1, ENNReal.ofReal |rep H root|) =
          ∫⁻ root : LabelConfiguration d H.1,
            ENNReal.ofReal |cumulant.coherent.value H.1 root| := by
        apply lintegral_congr_ae
        filter_upwards [repAE H] with root equal
        rw [equal]
      exact same.le.trans originalBound
    rw [complement_card H]
    exact mul_le_mul' repBound (pow_le_pow_left' factorMass _)
  let chart := (paperConfigurationMeasurableEquiv d s).symm
  have preserving : MeasurePreserving chart volume volume :=
    (measurePreserving_paperConfigurationToConfiguration d s).symm
      (paperConfigurationMeasurableEquiv d s)
  have actualRowAE : (fun head : Configuration d s =>
      actualCoherentTensorDensity s factor actual.2 (chart head) -
        ∏ label, factor (head label)) =ᵐ[volume] fun head => sum (chart head) := by
    have pulled := preserving.quasiMeasurePreserving.ae rowAE
    filter_upwards [pulled] with head equal
    change actualCoherentTensorDensity s factor cumulant (chart head) -
      oneParticleTensorComplement factor ∅ (chart head) = sum (chart head) at equal
    rw [oneParticleTensorComplement_empty_symm_apply] at equal
    exact equal
  refine ⟨(sumMeas.comp chart.measurable).aemeasurable.congr actualRowAE.symm, ?_⟩
  calc
    _ = ∫⁻ head : Configuration d s, ENNReal.ofReal |sum (chart head)| := by
      apply lintegral_congr_ae
      filter_upwards [actualRowAE] with head equal
      rw [equal]
    _ = ∫⁻ paper : PaperConfiguration d s, ENNReal.ofReal |sum paper| :=
      preserving.lintegral_comp sumMeas.abs.ennreal_ofReal
    _ ≤ _ := sumBudget

end
end Boltzmann.Main.BlueprintActualCumulantBridge
