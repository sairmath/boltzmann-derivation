module

public import Boltzmann.Molecule.Definition73NonfullSharpDomainCutoffLimits
public import Boltzmann.Molecule.Definition73TwoSidedIntegralLimitSqueeze
public import Boltzmann.Molecule.Definition73NonfullJointProfileLimit
public import Mathlib.Algebra.Order.Group.MinMax

/-!
# Sharp original-domain profile limits from actual source boundary nullity


Locked Definition 7.3 and Remark 7.4, printed 64--65. These are genuine
conditional kernels for the existing nonfull scheduled regular joint
source: the displayed ORIGINAL time-frontier preimage must be null for
that same source. No independent measure, density, or profile-limit law
is supplied. Concrete geometry consumers must derive this nullity.

The nonnegative proof keeps the existing continuous inner/outer cutoffs,
actual-source dominated convergence and the two-index squeeze. It does
not exchange cutoff and profile limits. The signed proof derives source
and positive-scale approximant L1 before subtracting positive and negative
parts of the SAME continuous compact test. Original signed clocks, ALL
fixed labels, the literal strict-D indicator and the full profile-flux
product are unchanged. One common real scale tends to infinity.

Profiles retain their nonnegative compact unit-mass scope. No finite-total
source mass, supplied Q-L1, fixed-side orientation or whole33A shape is
assumed; no physical Delta or prescribed-fiber conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonfullSharpDomainProfileLimit

open Classical MeasureTheory Filter Set
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open scoped Topology

noncomputable section

/-- Actual source boundary nullity gives the nonnegative compact sharp-D
profile limit, using the same original fixed-coordinate carrier. -/
theorem tendsto_nonnegative_compact_sharp_domain_of_boundary_null
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (boundaryNull :
      nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
        {input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M |
          input.1.2 ∈ frontier (definition73RealAssociatedTimeDomain layers tau)} = 0)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (nonnegativeQ : ∀ input, 0 ≤ Q input)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    Tendsto (fun scale : ℝ =>
      ∫ input,
        {input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M |
          input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
        ∂((definition73RealAssociatedLebesgueVolume d M).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M))))
      atTop (𝓝 (∫ input,
        {input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M |
          input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let D := definition73RealAssociatedTimeDomain layers tau
  let event : Set X := {input | input.1.2 ∈ D}
  let source := nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
  let ordinary := (definition73RealAssociatedLebesgueVolume d M).prod
    (volume : Measure (Definition73FixedPhaseConfiguration d M))
  let weight : ℝ → X → ℝ := fun scale input =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (definition73ScaledLocalResidualProfiles profiles scale)
      (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
  let lower : ℕ → X → ℝ := fun n input =>
    definition73WholeRealDomainCutoff layers tau n input.1.2 * Q input
  let upper : ℕ → X → ℝ := fun n input =>
    (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1)) D input.1.2 : ℝ) * Q input
  have timeContinuous : Continuous (fun input : X => input.1.2) :=
    continuous_snd.comp continuous_fst
  have eventMeasurable : MeasurableSet event :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage
      timeContinuous.measurable
  have lowerContinuous (n : ℕ) : Continuous (lower n) :=
    ((continuous_definition73WholeRealDomainCutoff layers tau n).comp
      timeContinuous).mul continuousQ
  have upperContinuous (n : ℕ) : Continuous (upper n) :=
    ((NNReal.continuous_coe.comp
      (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1)) D).continuous).comp
      timeContinuous).mul continuousQ
  have lowerCompact (n : ℕ) : HasCompactSupport (lower n) := compactQ.mul_left
  have upperCompact (n : ℕ) : HasCompactSupport (upper n) := compactQ.mul_left
  obtain ⟨_sharpSourceL1, lowerCutoff, upperCutoff⟩ :=
    NonfullSharpDomainCutoffLimits.integrable_and_tendsto_lower_upper_cutoff
      schedule hpath presentations epsilon layers tau
      Q continuousQ compactQ nonnegativeQ boundaryNull
  have lowerLimit (n : ℕ) : Tendsto
      (fun scale : ℝ => ∫ input, lower n input * weight scale input ∂ordinary)
      atTop (𝓝 (∫ input, lower n input ∂source)) :=
    tendsto_integral_scaledProfileFluxProduct_nonfull_joint_compact schedule
      hpath presentations hd he (lower n) (lowerContinuous n)
      (lowerCompact n) profiles nonnegative compactProfiles unitMass
  have upperLimit (n : ℕ) : Tendsto
      (fun scale : ℝ => ∫ input, upper n input * weight scale input ∂ordinary)
      atTop (𝓝 (∫ input, upper n input ∂source)) :=
    tendsto_integral_scaledProfileFluxProduct_nonfull_joint_compact schedule
      hpath presentations hd he (upper n) (upperContinuous n)
      (upperCompact n) profiles nonnegative compactProfiles unitMass
  have pointwise (n : ℕ) (input : X) :
      lower n input ≤ event.indicator Q input ∧ event.indicator Q input ≤ upper n input := by
    by_cases member : input ∈ event
    · have memberD : input.1.2 ∈ D := member
      rw [Set.indicator_of_mem member]
      constructor
      · exact mul_le_of_le_one_left (nonnegativeQ input)
          (definition73WholeRealDomainCutoff_mem_Icc layers tau n input.1.2).2
      · change Q input ≤ (thickenedIndicator _ D input.1.2 : ℝ) * Q input
        rw [thickenedIndicator_one _ D memberD]
        simp
    · have outside : input.1.2 ∉ D := member
      rw [Set.indicator_of_notMem member]
      constructor
      · change definition73WholeRealDomainCutoff layers tau n input.1.2 * Q input ≤ 0
        rw [definition73WholeRealDomainCutoff_eq_zero layers tau n input.1.2 outside,
          zero_mul]
      · exact mul_nonneg (NNReal.coe_nonneg _) (nonnegativeQ input)
  have bounds (n : ℕ) : ∀ᶠ scale : ℝ in atTop,
      (∫ input, lower n input * weight scale input ∂ordinary) ≤
        (∫ input, event.indicator Q input * weight scale input ∂ordinary) ∧
      (∫ input, event.indicator Q input * weight scale input ∂ordinary) ≤
        (∫ input, upper n input * weight scale input ∂ordinary) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positiveScale
    have uncutL1 : Integrable (fun input => Q input * weight scale input) ordinary :=
      integrable_scaledProfileFluxProduct_nonfull_joint schedule
        hpath presentations he Q continuousQ compactQ
        profiles nonnegative unitMass positiveScale
    have sharpL1 : Integrable (fun input => event.indicator Q input * weight scale input) ordinary := by
      apply (uncutL1.indicator eventMeasurable).congr
      apply Filter.Eventually.of_forall
      intro input
      by_cases member : input ∈ event <;> simp [Set.indicator, member]
    have lowerL1 : Integrable (fun input => lower n input * weight scale input) ordinary :=
      integrable_scaledProfileFluxProduct_nonfull_joint schedule
        hpath presentations he (lower n) (lowerContinuous n)
        (lowerCompact n) profiles nonnegative unitMass positiveScale
    have upperL1 : Integrable (fun input => upper n input * weight scale input) ordinary :=
      integrable_scaledProfileFluxProduct_nonfull_joint schedule
        hpath presentations he (upper n) (upperContinuous n)
        (upperCompact n) profiles nonnegative unitMass positiveScale
    have weightNonnegative (input : X) : 0 ≤ weight scale input := ENNReal.toReal_nonneg
    exact ⟨integral_mono lowerL1 sharpL1 (fun input =>
        mul_le_mul_of_nonneg_right (pointwise n input).1 (weightNonnegative input)),
      integral_mono sharpL1 upperL1 (fun input =>
        mul_le_mul_of_nonneg_right (pointwise n input).2 (weightNonnegative input))⟩
  exact TwoSidedIntegralLimitSqueeze.tendsto_of_cutoff_squeeze
    lowerLimit upperLimit bounds lowerCutoff upperCutoff


/-- The same boundary-null hypothesis gives the signed compact sharp-D
limit; every integral subtraction is justified by derived genuine L1. -/
theorem tendsto_compact_sharp_domain_of_boundary_null
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (boundaryNull :
      nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
        {input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M |
          input.1.2 ∈ frontier (definition73RealAssociatedTimeDomain layers tau)} = 0)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    Tendsto (fun scale : ℝ =>
      ∫ input,
        {input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M |
          input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
        ∂((definition73RealAssociatedLebesgueVolume d M).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M))))
      atTop (𝓝 (∫ input,
        {input : Definition73RealAssociatedVariables d M ×
            Definition73FixedPhaseConfiguration d M |
          input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let event : Set X := {input |
    input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let source := nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
  let ordinary := (definition73RealAssociatedLebesgueVolume d M).prod
    (volume : Measure (Definition73FixedPhaseConfiguration d M))
  let weight : ℝ → X → ℝ := fun scale input =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (definition73ScaledLocalResidualProfiles profiles scale)
      (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
  let positive : X → ℝ := fun input => max (Q input) 0
  let negative : X → ℝ := fun input => max (-Q input) 0
  change Tendsto (fun scale : ℝ =>
    ∫ input, event.indicator Q input * weight scale input ∂ordinary)
    atTop (𝓝 (∫ input, event.indicator Q input ∂source))
  have continuousPositive : Continuous positive := continuousQ.max continuous_const
  have continuousNegative : Continuous negative := continuousQ.neg.max continuous_const
  have compactPositive : HasCompactSupport positive :=
    compactQ.comp_left (g := fun value : ℝ => max value 0) (by simp)
  have compactNegative : HasCompactSupport negative :=
    compactQ.comp_left (g := fun value : ℝ => max (-value) 0) (by simp)
  have eventMeasurable : MeasurableSet event :=
    (measurableSet_definition73RealAssociatedTimeDomain layers tau).preimage
      (measurable_snd.comp measurable_fst)
  have sharpSplit (input : X) :
      event.indicator Q input =
        event.indicator positive input - event.indicator negative input := by
    by_cases member : input ∈ event
    · simp only [Set.indicator_of_mem member]
      exact (max_zero_sub_max_neg_zero_eq_self (Q input)).symm
    · simp only [Set.indicator_of_notMem member, sub_self]
  have sourcePositiveL1 : Integrable (event.indicator positive) source :=
    (integrable_nonfullFixedRegularJointMeasure_compact schedule
      hpath presentations epsilon positive
      continuousPositive compactPositive).indicator eventMeasurable
  have sourceNegativeL1 : Integrable (event.indicator negative) source :=
    (integrable_nonfullFixedRegularJointMeasure_compact schedule
      hpath presentations epsilon negative
      continuousNegative compactNegative).indicator eventMeasurable
  have sourceSplit : (∫ input, event.indicator Q input ∂source) =
      (∫ input, event.indicator positive input ∂source) -
        (∫ input, event.indicator negative input ∂source) := by
    calc
      _ = ∫ input,
          event.indicator positive input - event.indicator negative input ∂source :=
        integral_congr_ae (Filter.Eventually.of_forall sharpSplit)
      _ = _ := integral_sub sourcePositiveL1 sourceNegativeL1
  have weightedSharpL1 (test : X → ℝ) (continuousTest : Continuous test)
      (compactTest : HasCompactSupport test) (scale : ℝ) (positiveScale : 0 < scale) :
      Integrable (fun input => event.indicator test input * weight scale input) ordinary := by
    have uncut : Integrable (fun input => test input * weight scale input) ordinary :=
      integrable_scaledProfileFluxProduct_nonfull_joint schedule
        hpath presentations he test continuousTest compactTest
        profiles nonnegative unitMass positiveScale
    apply (uncut.indicator eventMeasurable).congr
    apply Filter.Eventually.of_forall
    intro input
    by_cases member : input ∈ event <;> simp [Set.indicator, member]
  have positiveLimit :=
    tendsto_nonnegative_compact_sharp_domain_of_boundary_null
      schedule hpath presentations layers tau hd he boundaryNull positive
      continuousPositive compactPositive (fun input => le_max_right (Q input) 0)
      profiles nonnegative compactProfiles unitMass
  have negativeLimit :=
    tendsto_nonnegative_compact_sharp_domain_of_boundary_null
      schedule hpath presentations layers tau hd he boundaryNull negative
      continuousNegative compactNegative (fun input => le_max_right (-Q input) 0)
      profiles nonnegative compactProfiles unitMass
  change Tendsto (fun scale : ℝ =>
    ∫ input, event.indicator positive input * weight scale input ∂ordinary)
    atTop (𝓝 (∫ input, event.indicator positive input ∂source)) at positiveLimit
  change Tendsto (fun scale : ℝ =>
    ∫ input, event.indicator negative input * weight scale input ∂ordinary)
    atTop (𝓝 (∫ input, event.indicator negative input ∂source)) at negativeLimit
  have differenceLimit := positiveLimit.sub negativeLimit
  rw [← sourceSplit] at differenceLimit
  apply differenceLimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positiveScale
  have positiveL1 := weightedSharpL1 positive continuousPositive compactPositive scale positiveScale
  have negativeL1 := weightedSharpL1 negative continuousNegative compactNegative scale positiveScale
  calc
    _ = ∫ input,
        event.indicator positive input * weight scale input -
          event.indicator negative input * weight scale input ∂ordinary :=
      (integral_sub positiveL1 negativeL1).symm
    _ = ∫ input, event.indicator Q input * weight scale input ∂ordinary := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro input
      dsimp only
      rw [sharpSplit input, sub_mul]


end

end Boltzmann.Molecule.NonfullSharpDomainProfileLimit
