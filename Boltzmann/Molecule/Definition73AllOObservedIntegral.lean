module

public import Boltzmann.Molecule.Definition73AllOLiteralAE

/-!
# Observed literal regular integrals under actual all-O deletion

Locked source: arXiv:2408.07818v3, Definitions 3.11 and 8.10, equations
(7.5)--(7.8) and the deletion stage of Proposition 8.13, printed pages
28--29 and 64--73. Original full-real coordinates, all bottom ends, whole D,
minus shifts and epsilon factors are retained. Actual source regularity
comes from the constructed measure's proved support. Independent target
labels/factors use actual measure domination, not ambient-null substitution.
Observations are explicitly pulled back from the actual retained variables;
an arbitrary deleted-clock observable is not claimed to descend.
Regular-only scope: no unrestricted Delta, fixed-end cutting, physical
acceptance or full numbered closure. See docs/ALL_O_OBSERVED_INPUT_C539.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

private theorem observedLowest {source target : MoleculeData}
    (deletion : AllODeletion source target) (lowest : 1 ≤ source.layers.bounds.ellLo) :
    1 ≤ target.layers.bounds.ellLo := by
  simpa only [← deletion.bounds_eq] using lowest

private theorem inputNonnegative
    {data : MoleculeData} {d : ℕ} (wellFormed : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo) (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d) {epsilon : ℝ}
    (factor : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (positive : 0 < epsilon) (input : Definition73RealAssociatedVariables d data.incidence) :
    0 ≤ definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowest labels tau fA factor) input := by
  rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight]
  split_ifs
  · exact definition73LiteralEquation78BottomWeight_nonneg lowest labels tau fA factor positive _
  · exact le_rfl

variable {source target : MoleculeData} {d : ℕ}
  (deletion : AllODeletion source target) (full : source.IsFull)
  (lowest : 1 ≤ source.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
  (first : AdmissibleInitialLinkFactor (d := d) deletion.source_wellFormed labels epsilon)
  (targetLabels : NormalizedLineLabeling target.incidence)
  (second : AdmissibleInitialLinkFactor (d := d) deletion.target_wellFormed targetLabels epsilon)
  (sourceSchedule : source.incidence.Definition73AtomLinearization)
  (targetSchedule : target.incidence.Definition73AtomLinearization)
  (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
  (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)

local notation "TargetLowest" => observedLowest deletion lowest
local notation "TargetFull" => deletion.target_isFull full
local notation "SourceInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input full lowest labels tau fA first)
local notation "TargetInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input TargetFull TargetLowest targetLabels tau fA second)
local notation "Transport" => deletion.definition73FullRealAssociatedStateTransport full
local notation "SourceMeasure" => sourceSchedule.definition73FullRegularAssociatedMeasure full
  (MoleculeData.WellFormed.linePathWellFormed deletion.source_wellFormed) sourcePresentations epsilon
local notation "TargetMeasure" => targetSchedule.definition73FullRegularAssociatedMeasure TargetFull
  (MoleculeData.WellFormed.linePathWellFormed deletion.target_wellFormed) targetPresentations epsilon

/-- Any measurable nonnegative observation on the ACTUAL terminal variables
has original literal lower-integral domination. Source and target factors
and labels need not be transported choices;infinite values are allowed. -/
theorem definition73FullRegularObservedLIntegral_arbitraryTargetFactor_le
    (positive : 0 < epsilon)
    (observable : Definition73RealAssociatedVariables d target.incidence → ℝ≥0∞)
    (measurableObservable : Measurable observable) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral full
        deletion.source_wellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => observable (Transport input) * ENNReal.ofReal (SourceInput input)) ≤
      targetSchedule.definition73FullRegularAssociatedLIntegral TargetFull
        deletion.target_wellFormed.linePathWellFormed targetPresentations epsilon
        (fun input => observable input * ENNReal.ofReal (TargetInput input)) := by
  have inputs := deletion.definition73FullLiteralInput_arbitraryTargetFactor_ae_le
    full lowest labels tau fA epsilon first sourceSchedule sourcePresentations
    targetLabels second targetSchedule targetPresentations positive
  have measurableInput : Measurable TargetInput :=
    measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullLiteralEquation78Input TargetFull TargetLowest targetLabels tau fA second)
  have measureBound := deletion.definition73FullRegularAssociatedMeasure_map_stateTransport_le
    (d := d) full sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon
  have measurableTransport := deletion.measurable_definition73FullRealAssociatedStateTransport full d
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
  rw [deletion.definition73AssociatedEpsilonFactor_eq_of_full d full epsilon]
  apply mul_le_mul_right
  calc
    _ ≤ ∫⁻ input, observable (Transport input) * ENNReal.ofReal (TargetInput (Transport input))
        ∂SourceMeasure := by
      apply lintegral_mono_ae
      filter_upwards [inputs] with input hle
      exact mul_le_mul le_rfl (ENNReal.ofReal_le_ofReal hle) (by positivity) (by positivity)
    _ = ∫⁻ input, observable input * ENNReal.ofReal (TargetInput input)
        ∂(SourceMeasure).map Transport :=
      (lintegral_map (measurableObservable.mul (ENNReal.measurable_ofReal.comp measurableInput))
        measurableTransport).symm
    _ ≤ _ := lintegral_mono' measureBound le_rfl

/-- For any measurable SIGNED terminal observation,target observed-Q L1
implies source observed-Q L1 through the actual deletion map. This uses
norm domination of complete inputs,not an assumed source integrability. -/
theorem integrable_definition73ObservedLiteralInput_of_target
    (positive : 0 < epsilon)
    (observable : Definition73RealAssociatedVariables d target.incidence → ℝ)
    (measurableObservable : Measurable observable)
    (targetL1 : Integrable (fun input => observable input * TargetInput input) TargetMeasure) :
    Integrable (fun input => observable (Transport input) * SourceInput input) SourceMeasure := by
  have measureBound := deletion.definition73FullRegularAssociatedMeasure_map_stateTransport_le
    (d := d) full sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon
  have measurableTransport := deletion.measurable_definition73FullRealAssociatedStateTransport full d
  have mappedL1 := targetL1.mono_measure measureBound
  have pulledL1 := (integrable_map_measure mappedL1.aestronglyMeasurable
    measurableTransport.aemeasurable).mp mappedL1
  have measurableInput : Measurable SourceInput :=
    measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullLiteralEquation78Input full lowest labels tau fA first)
  apply pulledL1.mono ((measurableObservable.comp measurableTransport).mul
    measurableInput).aestronglyMeasurable
  have inputs := deletion.definition73FullLiteralInput_arbitraryTargetFactor_ae_le
    full lowest labels tau fA epsilon first sourceSchedule sourcePresentations
    targetLabels second targetSchedule targetPresentations positive
  filter_upwards [inputs] with input hle
  change |observable (Transport input) * SourceInput input| ≤
    |observable (Transport input) * TargetInput (Transport input)|
  rw [abs_mul, abs_mul,
    abs_of_nonneg (inputNonnegative deletion.source_wellFormed full lowest labels tau fA first positive input),
    abs_of_nonneg (inputNonnegative deletion.target_wellFormed TargetFull TargetLowest targetLabels
      tau fA second positive (Transport input))]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- Nonnegativity need hold only under the ACTUAL terminal measure.
Target product L1 first supplies source product L1;both genuine real
functionals then satisfy domination with the original epsilon prefactor. -/
theorem integrable_and_definition73FullRegularObservedIntegral_le
    (positive : 0 < epsilon)
    (observable : Definition73RealAssociatedVariables d target.incidence → ℝ)
    (measurableObservable : Measurable observable)
    (nonnegative : 0 ≤ᵐ[TargetMeasure] observable)
    (targetL1 : Integrable (fun input => observable input * TargetInput input) TargetMeasure) :
    Integrable (fun input => observable (Transport input) * SourceInput input) SourceMeasure ∧
      sourceSchedule.definition73FullRegularAssociatedIntegral full
          deletion.source_wellFormed.linePathWellFormed sourcePresentations epsilon
          (fun input => observable (Transport input) * SourceInput input) ≤
        targetSchedule.definition73FullRegularAssociatedIntegral TargetFull
          deletion.target_wellFormed.linePathWellFormed targetPresentations epsilon
          (fun input => observable input * TargetInput input) := by
  have sourceL1 := deletion.integrable_definition73ObservedLiteralInput_of_target
    full lowest labels tau fA epsilon first targetLabels second sourceSchedule targetSchedule
    sourcePresentations targetPresentations positive observable measurableObservable targetL1
  refine ⟨sourceL1, ?_⟩
  have measureBound := deletion.definition73FullRegularAssociatedMeasure_map_stateTransport_le
    (d := d) full sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon
  have measurableTransport := deletion.measurable_definition73FullRealAssociatedStateTransport full d
  have mappedL1 := targetL1.mono_measure measureBound
  have pulledL1 := (integrable_map_measure mappedL1.aestronglyMeasurable
    measurableTransport.aemeasurable).mp mappedL1
  have pulledNonnegative := ae_of_ae_map measurableTransport.aemeasurable
    (nonnegative.filter_mono (ae_mono measureBound))
  have inputs := deletion.definition73FullLiteralInput_arbitraryTargetFactor_ae_le
    full lowest labels tau fA epsilon first sourceSchedule sourcePresentations
    targetLabels second targetSchedule targetPresentations positive
  have observedBound : (fun input => observable (Transport input) * SourceInput input) ≤ᵐ[SourceMeasure]
      (fun input => observable input * TargetInput input) ∘ Transport := by
    filter_upwards [inputs, pulledNonnegative] with input hle hnonneg
    exact mul_le_mul_of_nonneg_left hle hnonneg
  have targetNonnegative : 0 ≤ᵐ[TargetMeasure]
      (fun input => observable input * TargetInput input) := by
    filter_upwards [nonnegative] with input hnonneg
    exact mul_nonneg hnonneg (inputNonnegative deletion.target_wellFormed TargetFull TargetLowest
      targetLabels tau fA second positive input)
  have firstBound := integral_mono_ae sourceL1 pulledL1 observedBound
  have secondBound := integral_mono_measure measureBound targetNonnegative targetL1
  have mappedIntegral := integral_map measurableTransport.aemeasurable mappedL1.aestronglyMeasurable
  have actualBound := firstBound.trans (mappedIntegral.symm.trans_le secondBound)
  unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
  rw [deletion.definition73AssociatedEpsilonFactor_eq_of_full d full epsilon]
  exact mul_le_mul_of_nonneg_left actualBound (le_of_lt (zpow_pos positive _))

end

end Boltzmann.Molecule.AllODeletion
