import Boltzmann.Molecule.Definition73NonfullSharpDomainCutoffLimits
import Boltzmann.Molecule.Definition73TwoSidedIntegralLimitSqueeze
import Boltzmann.Molecule.Definition93ActualThirtyThreeANonfullTimeBoundary
import Boltzmann.Molecule.Definition73NonfullJointProfileLimit

/-!
# The original sharp-D joint profile limit for actual whole33A



Locked Definition7.3/Remark7.4, printed64--65, and Proposition9.3(1),
printed78--79. Original star/time variables and ALL fixed parameters stay
in the same joint test. Continuous lower and upper time cutoffs enclose
the literal strict-D indicator. Their profile limits are already proved;
actual original frontier nullity makes their source limits agree.
The two-index squeeze gives one profile-scale limit, not an exchange of
limits and not a probability normalization of the source.

This result keeps the nonnegative continuous compact test and original
nonnegative compact unit-mass profile scope. It does not identify an
arbitrary physical indicator, noncompact test or every prescribed fiber.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeASharpDomainProfileLimit

open Classical MeasureTheory Filter Set
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open scoped Topology

noncomputable section

/-- A single common profile scale converges with the SAME sharp original
time domain and all original fixed parameters retained. -/
theorem tendsto_nonnegative_compact_sharp_domain
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (nonnegativeQ : ∀ input, 0 ≤ Q input)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    Tendsto (fun scale : ℝ =>
      ∫ input,
        {input : Definition73RealAssociatedVariables d data.incidence ×
            Definition73FixedPhaseConfiguration d data.incidence |
          input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73GlueFixedPhase d data.incidence input.2 input.1.1, input.1.2)).toReal
        ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))))
      atTop (𝓝 (∫ input,
        {input : Definition73RealAssociatedVariables d data.incidence ×
            Definition73FixedPhaseConfiguration d data.incidence |
          input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  let M := data.incidence
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let D := definition73RealAssociatedTimeDomain data.layers tau
  let event : Set X := {input | input.1.2 ∈ D}
  let source := nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
  let ordinary := (definition73RealAssociatedLebesgueVolume d M).prod
    (volume : Measure (Definition73FixedPhaseConfiguration d M))
  let weight : ℝ → X → ℝ := fun scale input =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (definition73ScaledLocalResidualProfiles profiles scale)
      (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
  let lower : ℕ → X → ℝ := fun n input =>
    definition73WholeRealDomainCutoff data.layers tau n input.1.2 * Q input
  let upper : ℕ → X → ℝ := fun n input =>
    (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1)) D input.1.2 : ℝ) * Q input
  have timeContinuous : Continuous (fun input : X => input.1.2) :=
    continuous_snd.comp continuous_fst
  have eventMeasurable : MeasurableSet event :=
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      timeContinuous.measurable
  have lowerContinuous (n : ℕ) : Continuous (lower n) :=
    ((continuous_definition73WholeRealDomainCutoff data.layers tau n).comp
      timeContinuous).mul continuousQ
  have upperContinuous (n : ℕ) : Continuous (upper n) :=
    ((NNReal.continuous_coe.comp
      (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1)) D).continuous).comp
      timeContinuous).mul continuousQ
  have lowerCompact (n : ℕ) : HasCompactSupport (lower n) := compactQ.mul_left
  have upperCompact (n : ℕ) : HasCompactSupport (upper n) := compactQ.mul_left
  have boundary := ActualThirtyThreeANonfullTimeBoundary.nonfull_time_frontier_preimage_eq_zero
    data wellFormed regular shape seven presentations schedule tau hd he
  obtain ⟨_sharpSourceL1, lowerCutoff, upperCutoff⟩ :=
    NonfullSharpDomainCutoffLimits.integrable_and_tendsto_lower_upper_cutoff
      schedule wellFormed.linePathWellFormed presentations epsilon data.layers tau
      Q continuousQ compactQ nonnegativeQ boundary
  have lowerLimit (n : ℕ) : Tendsto
      (fun scale : ℝ => ∫ input, lower n input * weight scale input ∂ordinary)
      atTop (𝓝 (∫ input, lower n input ∂source)) :=
    tendsto_integral_scaledProfileFluxProduct_nonfull_joint_compact schedule
      wellFormed.linePathWellFormed presentations hd he (lower n) (lowerContinuous n)
      (lowerCompact n) profiles nonnegative compactProfiles unitMass
  have upperLimit (n : ℕ) : Tendsto
      (fun scale : ℝ => ∫ input, upper n input * weight scale input ∂ordinary)
      atTop (𝓝 (∫ input, upper n input ∂source)) :=
    tendsto_integral_scaledProfileFluxProduct_nonfull_joint_compact schedule
      wellFormed.linePathWellFormed presentations hd he (upper n) (upperContinuous n)
      (upperCompact n) profiles nonnegative compactProfiles unitMass
  have pointwise (n : ℕ) (input : X) :
      lower n input ≤ event.indicator Q input ∧ event.indicator Q input ≤ upper n input := by
    by_cases member : input ∈ event
    · have memberD : input.1.2 ∈ D := member
      rw [Set.indicator_of_mem member]
      constructor
      · exact mul_le_of_le_one_left (nonnegativeQ input)
          (definition73WholeRealDomainCutoff_mem_Icc data.layers tau n input.1.2).2
      · change Q input ≤ (thickenedIndicator _ D input.1.2 : ℝ) * Q input
        rw [thickenedIndicator_one _ D memberD]
        simp
    · have outside : input.1.2 ∉ D := member
      rw [Set.indicator_of_notMem member]
      constructor
      · change definition73WholeRealDomainCutoff data.layers tau n input.1.2 * Q input ≤ 0
        rw [definition73WholeRealDomainCutoff_eq_zero data.layers tau n input.1.2 outside,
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
        wellFormed.linePathWellFormed presentations he Q continuousQ compactQ
        profiles nonnegative unitMass positiveScale
    have sharpL1 : Integrable (fun input => event.indicator Q input * weight scale input) ordinary := by
      apply (uncutL1.indicator eventMeasurable).congr
      apply Filter.Eventually.of_forall
      intro input
      by_cases member : input ∈ event <;> simp [Set.indicator, member]
    have lowerL1 : Integrable (fun input => lower n input * weight scale input) ordinary :=
      integrable_scaledProfileFluxProduct_nonfull_joint schedule
        wellFormed.linePathWellFormed presentations he (lower n) (lowerContinuous n)
        (lowerCompact n) profiles nonnegative unitMass positiveScale
    have upperL1 : Integrable (fun input => upper n input * weight scale input) ordinary :=
      integrable_scaledProfileFluxProduct_nonfull_joint schedule
        wellFormed.linePathWellFormed presentations he (upper n) (upperContinuous n)
        (upperCompact n) profiles nonnegative unitMass positiveScale
    have weightNonnegative (input : X) : 0 ≤ weight scale input := ENNReal.toReal_nonneg
    exact ⟨integral_mono lowerL1 sharpL1 (fun input =>
        mul_le_mul_of_nonneg_right (pointwise n input).1 (weightNonnegative input)),
      integral_mono sharpL1 upperL1 (fun input =>
        mul_le_mul_of_nonneg_right (pointwise n input).2 (weightNonnegative input))⟩
  exact TwoSidedIntegralLimitSqueeze.tendsto_of_cutoff_squeeze
    lowerLimit upperLimit bounds lowerCutoff upperCutoff

end

end Boltzmann.Molecule.ActualThirtyThreeASharpDomainProfileLimit
