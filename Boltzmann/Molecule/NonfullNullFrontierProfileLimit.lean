module

public import Boltzmann.Molecule.Definition73NonfullJointProfileLimit
public import Boltzmann.Molecule.Definition73TwoSidedIntegralLimitSqueeze
public import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Null-frontier event profile limits for the actual nonfull joint source


Locked Definition 7.3 and Remark 7.4, printed64--65. The event is a
measurable subset of the EXISTING joint carrier of original star phases,
signed clocks and ALL fixed phases. Its frontier is null for that same
regular joint measure, not for ambient volume or an assumed source.

Thickened indicators of the event and its complement give continuous
upper and lower cutoffs. Both are multiplied by the SAME nonnegative
continuous compact test. Actual compact-test integrability supplies all
source domination and positive-scale L1; the two-index squeeze keeps the
cutoff limit separate from the original common real profile scale.

There is no finite-total-source, profile-measurability, supplied L1 or
source-law premise. This is not arbitrary Borel profile convergence,
an ambient essential-norm trace, or a prescribed fixed-fiber identity.
Geometric consumers must derive the stated actual frontier nullity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonfullNullFrontierProfileLimit

open Classical MeasureTheory Filter Set
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open scoped Topology

noncomputable section

/-- An actual source-null frontier permits a measurable event indicator
in the original nonnegative compact joint profile limit. All ordinary
positive-scale integrability and source domination are derived. -/
theorem tendsto_nonnegative_compact_indicator_of_null_frontier
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (event : Set (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M))
    (measurableEvent : MeasurableSet event)
    (boundaryNull :
      nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
        (frontier event) = 0)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (nonnegativeQ : ∀ input, 0 ≤ Q input)
    (profiles : M.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
    (nonnegative : ∀ atom point, 0 ≤ profiles atom point)
    (compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
    (unitMass : ∀ atom, ∫ point, profiles atom point = 1) :
    Tendsto (fun scale : ℝ =>
      ∫ input, event.indicator Q input *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (definition73ScaledLocalResidualProfiles profiles scale)
          (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
        ∂((definition73RealAssociatedLebesgueVolume d M).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d M))))
      atTop (𝓝 (∫ input, event.indicator Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon)) := by
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let source := nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
  let ordinary := (definition73RealAssociatedLebesgueVolume d M).prod
    (volume : Measure (Definition73FixedPhaseConfiguration d M))
  let weight : ℝ → X → ℝ := fun scale input =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (definition73ScaledLocalResidualProfiles profiles scale)
      (definition73GlueFixedPhase d M input.2 input.1.1, input.1.2)).toReal
  let outer : Set X → ℕ → X → ℝ := fun A n input =>
    (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1)) A input : ℝ)
  let lower : ℕ → X → ℝ := fun n input => (1 - outer eventᶜ n input) * Q input
  let upper : ℕ → X → ℝ := fun n input => outer event n input * Q input
  have outerContinuous (A : Set X) (n : ℕ) : Continuous (outer A n) :=
    NNReal.continuous_coe.comp
      (thickenedIndicator (by positivity : 0 < 1 / ((n : ℝ) + 1)) A).continuous
  have outerBounds (A : Set X) (n : ℕ) (input : X) :
      0 ≤ outer A n input ∧ outer A n input ≤ 1 := by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    dsimp only [outer]
    exact_mod_cast thickenedIndicator_le_one
      (by positivity : 0 < 1 / ((n : ℝ) + 1)) A input
  have outerOne (A : Set X) (n : ℕ) (input : X) (member : input ∈ A) :
      outer A n input = 1 := by
    simp only [outer, thickenedIndicator_one _ _ member, NNReal.coe_one]
  have outerLimit (A : Set X) (input : X) (outside : input ∉ frontier A) :
      Tendsto (fun n : ℕ => outer A n input) atTop
        (𝓝 (A.indicator (fun _ => (1 : ℝ)) input)) := by
    have closureMember : input ∈ closure A ↔ input ∈ A := by
      constructor
      · intro member
        by_contra notMember
        apply outside
        rw [frontier]
        exact ⟨member, fun interiorMember => notMember (interior_subset interiorMember)⟩
      · intro member
        exact subset_closure member
    have sequence := thickenedIndicator_tendsto_indicator_closure
      (fun n => by positivity : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat A
    have realLimit : Tendsto (fun n : ℕ => outer A n input) atTop
        (𝓝 (((closure A).indicator (fun _ => (1 : NNReal)) input : NNReal) : ℝ)) :=
      NNReal.continuous_coe.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mp sequence input)
    have target : (((closure A).indicator (fun _ => (1 : NNReal)) input : NNReal) : ℝ) =
        A.indicator (fun _ => (1 : ℝ)) input := by
      by_cases member : input ∈ A
      · simp only [Set.indicator_of_mem member,
          Set.indicator_of_mem (closureMember.mpr member), NNReal.coe_one]
      · have notClosure : input ∉ closure A := fun h => member (closureMember.mp h)
        simp only [Set.indicator_of_notMem member,
          Set.indicator_of_notMem notClosure, NNReal.coe_zero]
    rw [target] at realLimit
    exact realLimit
  have lowerContinuous (n : ℕ) : Continuous (lower n) :=
    (continuous_const.sub (outerContinuous eventᶜ n)).mul continuousQ
  have upperContinuous (n : ℕ) : Continuous (upper n) :=
    (outerContinuous event n).mul continuousQ
  have lowerCompact (n : ℕ) : HasCompactSupport (lower n) := compactQ.mul_left
  have upperCompact (n : ℕ) : HasCompactSupport (upper n) := compactQ.mul_left
  have lowerBounds (n : ℕ) (input : X) :
      0 ≤ lower n input ∧ lower n input ≤ Q input :=
    ⟨mul_nonneg (sub_nonneg.mpr (outerBounds eventᶜ n input).2) (nonnegativeQ input),
      mul_le_of_le_one_left (nonnegativeQ input)
        (sub_le_self 1 (outerBounds eventᶜ n input).1)⟩
  have upperBounds (n : ℕ) (input : X) :
      0 ≤ upper n input ∧ upper n input ≤ Q input :=
    ⟨mul_nonneg (outerBounds event n input).1 (nonnegativeQ input),
      mul_le_of_le_one_left (nonnegativeQ input) (outerBounds event n input).2⟩
  have sourceL1 : Integrable Q source :=
    integrable_nonfullFixedRegularJointMeasure_compact
      schedule hpath presentations epsilon Q continuousQ compactQ
  have avoid : ∀ᵐ input ∂source, input ∉ frontier event :=
    measure_eq_zero_iff_ae_notMem.mp boundaryNull
  have lowerCutoff : Tendsto (fun n : ℕ => ∫ input, lower n input ∂source)
      atTop (𝓝 (∫ input, event.indicator Q input ∂source)) := by
    apply tendsto_integral_of_dominated_convergence Q
    · exact fun n => (lowerContinuous n).aestronglyMeasurable
    · exact sourceL1
    · intro n
      exact Filter.Eventually.of_forall fun input => by
        rw [Real.norm_of_nonneg (lowerBounds n input).1]
        exact (lowerBounds n input).2
    · filter_upwards [avoid] with input outside
      have outsideCompl : input ∉ frontier eventᶜ := by
        simpa only [frontier_compl] using outside
      have limit : Tendsto (fun n : ℕ => lower n input) atTop
          (𝓝 ((1 - eventᶜ.indicator (fun _ => (1 : ℝ)) input) * Q input)) :=
        (tendsto_const_nhds.sub
          (outerLimit eventᶜ input outsideCompl)).mul_const (Q input)
      have target : (1 - eventᶜ.indicator (fun _ => (1 : ℝ)) input) * Q input =
          event.indicator Q input := by
        by_cases member : input ∈ event <;> simp [Set.indicator, member]
      rw [target] at limit
      exact limit
  have upperCutoff : Tendsto (fun n : ℕ => ∫ input, upper n input ∂source)
      atTop (𝓝 (∫ input, event.indicator Q input ∂source)) := by
    apply tendsto_integral_of_dominated_convergence Q
    · exact fun n => (upperContinuous n).aestronglyMeasurable
    · exact sourceL1
    · intro n
      exact Filter.Eventually.of_forall fun input => by
        rw [Real.norm_of_nonneg (upperBounds n input).1]
        exact (upperBounds n input).2
    · filter_upwards [avoid] with input outside
      have limit : Tendsto (fun n : ℕ => upper n input) atTop
          (𝓝 (event.indicator (fun _ => (1 : ℝ)) input * Q input)) :=
        (outerLimit event input outside).mul_const (Q input)
      have target : event.indicator (fun _ => (1 : ℝ)) input * Q input =
          event.indicator Q input := by
        by_cases member : input ∈ event <;> simp [Set.indicator, member]
      rw [target] at limit
      exact limit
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
    · rw [Set.indicator_of_mem member]
      refine ⟨(lowerBounds n input).2, ?_⟩
      change Q input ≤ outer event n input * Q input
      rw [outerOne event n input member, one_mul]
    · rw [Set.indicator_of_notMem member]
      refine ⟨?_, (upperBounds n input).1⟩
      change (1 - outer eventᶜ n input) * Q input ≤ 0
      rw [outerOne eventᶜ n input member, sub_self, zero_mul]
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
      apply (uncutL1.indicator measurableEvent).congr
      apply Filter.Eventually.of_forall
      intro input
      by_cases member : input ∈ event <;> simp [Set.indicator, member]
    have lowerL1 : Integrable (fun input => lower n input * weight scale input) ordinary :=
      integrable_scaledProfileFluxProduct_nonfull_joint schedule
        hpath presentations he (lower n) (lowerContinuous n) (lowerCompact n)
        profiles nonnegative unitMass positiveScale
    have upperL1 : Integrable (fun input => upper n input * weight scale input) ordinary :=
      integrable_scaledProfileFluxProduct_nonfull_joint schedule
        hpath presentations he (upper n) (upperContinuous n) (upperCompact n)
        profiles nonnegative unitMass positiveScale
    have weightNonnegative (input : X) : 0 ≤ weight scale input := ENNReal.toReal_nonneg
    exact ⟨integral_mono lowerL1 sharpL1 (fun input =>
        mul_le_mul_of_nonneg_right (pointwise n input).1 (weightNonnegative input)),
      integral_mono sharpL1 upperL1 (fun input =>
        mul_le_mul_of_nonneg_right (pointwise n input).2 (weightNonnegative input))⟩
  exact TwoSidedIntegralLimitSqueeze.tendsto_of_cutoff_squeeze
    lowerLimit upperLimit bounds lowerCutoff upperCutoff

end

end Boltzmann.Molecule.NonfullNullFrontierProfileLimit
