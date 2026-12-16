module

public import Boltzmann.Molecule.Definition73AllOFullRegularMeasure
public import Boltzmann.Molecule.Definition73ActualLiteralAE
public import Boltzmann.Molecule.Definition73AllODeletionLiteralBottomWeight
public import Boltzmann.Molecule.Definition73ScheduledJointSupport

/-!
# Actual complete-input domination through all-O deletion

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

noncomputable section

private theorem deletedLowest {source target : MoleculeData}
    (deletion : AllODeletion source target) (lowest : 1 ≤ source.layers.bounds.ellLo) :
    1 ≤ target.layers.bounds.ellLo := by
  simpa only [← deletion.bounds_eq] using lowest

private theorem literalNonnegative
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

local notation "TargetLowest" => deletedLowest deletion lowest
local notation "TargetFull" => deletion.target_isFull full
local notation "MappedLabels" => deletion.transportNormalizedLineLabeling labels
local notation "MappedFactor" => deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon first
local notation "SourceInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input full lowest labels tau fA first)
local notation "MappedInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input TargetFull TargetLowest MappedLabels tau fA MappedFactor)
local notation "Transport" => deletion.definition73FullRealAssociatedStateTransport full

/-- On a genuine SOURCE regular state inside its whole D,the complete
original literal input is exactly retained. Bottom transport is proved only
using regularity,not asserted for arbitrary phase assignments. -/
theorem definition73FullLiteralInput_stateTransport_of_regular_mem_domain
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (input : Definition73RealAssociatedVariables d source.incidence)
    (regular : ∀ atom, definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input ∈
      (presentations atom).definition73RegularContactStateSet epsilon)
    (intime : input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau) :
    MappedInput (Transport input) = SourceInput input := by
  let state := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input
  have targetTime : (Transport input).2 ∈
      definition73RealAssociatedTimeDomain target.layers tau :=
    deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain tau state intime
  rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight,
    definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight,
    ite_eq_left intime, ite_eq_left targetTime,
    deletion.definition73FullRealAssociatedStateTransport_allEdge,
    deletion.definition73BottomPhaseRestriction_stateTransport_of_regular
      presentations epsilon state regular]
  exact deletion.definition73LiteralEquation78BottomWeight_bottomPhaseMeasurableEquiv
    lowest labels tau fA epsilon first (definition73BottomEndPhaseRestriction state.1)

variable (sourceSchedule : source.incidence.Definition73AtomLinearization)
  (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)

local notation "SourceMeasure" => sourceSchedule.definition73FullRegularAssociatedMeasure full
  (MoleculeData.WellFormed.linePathWellFormed deletion.source_wellFormed) sourcePresentations epsilon

/-- The original COMPLETE literal input is dominated under its ACTUAL
regular measure by the constructed terminal input pulled back along the
genuine all-O map. Source regularity is derived from measure support. -/
theorem definition73FullLiteralInput_stateTransport_ae_le
    (positive : 0 < epsilon) :
    SourceInput ≤ᵐ[SourceMeasure] MappedInput ∘ Transport := by
  have support := sourceSchedule.ae_definition73ScheduledRegularJointMeasure_contact
    (d := d) deletion.source_wellFormed.linePathWellFormed sourcePresentations epsilon
  rw [← sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge
    full deletion.source_wellFormed.linePathWellFormed sourcePresentations epsilon] at support
  have original := ae_of_ae_map
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).measurable.aemeasurable support
  filter_upwards [original] with input regular
  by_cases intime : input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau
  · exact le_of_eq (deletion.definition73FullLiteralInput_stateTransport_of_regular_mem_domain
      full lowest labels tau fA epsilon first sourcePresentations input regular intime).symm
  · have sourceZero : SourceInput input = 0 := by
      rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight, ite_eq_right intime]
    rw [sourceZero]
    exact literalNonnegative deletion.target_wellFormed TargetFull TargetLowest MappedLabels
      tau fA MappedFactor positive (Transport input)

/-- Independent terminal labels and factors preserve the actual source-AE
input bound. Target AE equality transfers through PROVED measure domination,
not through an arbitrary ambient-volume null-set argument. -/
theorem definition73FullLiteralInput_arbitraryTargetFactor_ae_le
    (targetLabels : NormalizedLineLabeling target.incidence)
    (second : AdmissibleInitialLinkFactor (d := d) deletion.target_wellFormed
      targetLabels epsilon)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (positive : 0 < epsilon) :
    SourceInput ≤ᵐ[SourceMeasure]
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input TargetFull TargetLowest targetLabels tau fA second))
          ∘ Transport := by
  have targetAE := targetSchedule.definition73RealTimeZeroExtension_literalEquation78_label_factor_ae_eq
    TargetFull TargetLowest MappedLabels targetLabels tau fA MappedFactor second positive targetPresentations
  have bound := deletion.definition73FullRegularAssociatedMeasure_map_stateTransport_le
    (d := d) full sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon
  have pullAE := ae_of_ae_map
    (deletion.measurable_definition73FullRealAssociatedStateTransport full d).aemeasurable
      (targetAE.filter_mono (ae_mono bound))
  have inputs := deletion.definition73FullLiteralInput_stateTransport_ae_le
    full lowest labels tau fA epsilon first sourceSchedule sourcePresentations positive
  filter_upwards [pullAE, inputs] with input heq hle
  exact hle.trans_eq heq

end

end Boltzmann.Molecule.AllODeletion
