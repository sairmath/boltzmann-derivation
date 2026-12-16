module

public import Boltzmann.Molecule.Definition73AllODeletionLiteralCoordinates
public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral

/-!
# Actual complete O-deletion on original full-real regular measures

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

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The actual all-edge O-deletion, expressed in the original full real
associated coordinates on both sides. No deleted time is clamped or replaced. -/
def definition73FullRealAssociatedStateTransport
    (deletion : AllODeletion source target) (hfull : source.IsFull)
    (input : Definition73RealAssociatedVariables d source.incidence) :
    Definition73RealAssociatedVariables d target.incidence :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (deletion.target_isFull hfull)).symm
    (deletion.definition73RealAssociatedStateTransport
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input))

/-- Both genuine coordinate charts and the actual deletion are measurable. -/
theorem measurable_definition73FullRealAssociatedStateTransport
    (deletion : AllODeletion source target) (hfull : source.IsFull) (d : ℕ) :
    Measurable (deletion.definition73FullRealAssociatedStateTransport (d := d) hfull) :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (deletion.target_isFull hfull)).symm.measurable.comp
    ((deletion.measurable_definition73RealAssociatedStateTransport d).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable)

/-- The constructed original-carrier regular measure decreases under the
actual O-deletion. Target fullness and both measure/chart bridges are proved. -/
theorem definition73FullRegularAssociatedMeasure_map_stateTransport_le
    (deletion : AllODeletion source target) (hfull : source.IsFull)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    (sourceSchedule.definition73FullRegularAssociatedMeasure (d := d) hfull
      deletion.source_wellFormed.linePathWellFormed sourcePresentations epsilon).map
        (deletion.definition73FullRealAssociatedStateTransport hfull) ≤
    targetSchedule.definition73FullRegularAssociatedMeasure (deletion.target_isFull hfull)
      deletion.target_wellFormed.linePathWellFormed targetPresentations epsilon := by
  have bound := deletion.definition73ScheduledRegularJointMeasure_map_stateTransport_le
    (d := d) sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon
  rw [← sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge hfull
      deletion.source_wellFormed.linePathWellFormed sourcePresentations epsilon,
    ← targetSchedule.definition73FullRegularAssociatedMeasure_map_allEdge
      (deletion.target_isFull hfull) deletion.target_wellFormed.linePathWellFormed
      targetPresentations epsilon] at bound
  have mapped := Measure.map_mono bound
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (deletion.target_isFull hfull)).symm.measurable
  rw [MeasurableEquiv.map_symm_map] at mapped
  rw [Measure.map_map (deletion.measurable_definition73RealAssociatedStateTransport d)
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable,
    Measure.map_map
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (deletion.target_isFull hfull)).symm.measurable
      ((deletion.measurable_definition73RealAssociatedStateTransport d).comp
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).measurable)] at mapped
  exact mapped

/-- The entire strict layer/parent-time domain is preserved in the
original full real coordinates, and so is the restricted measure bound. -/
theorem definition73FullRegularAssociatedMeasure_restrict_domain_map_stateTransport_le
    (deletion : AllODeletion source target) (hfull : source.IsFull)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :
    ((sourceSchedule.definition73FullRegularAssociatedMeasure (d := d) hfull
        deletion.source_wellFormed.linePathWellFormed sourcePresentations epsilon).restrict
      {input | input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau}).map
        (deletion.definition73FullRealAssociatedStateTransport hfull) ≤
      (targetSchedule.definition73FullRegularAssociatedMeasure (deletion.target_isFull hfull)
        deletion.target_wellFormed.linePathWellFormed targetPresentations epsilon).restrict
        {input | input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
  have htransport := deletion.measurable_definition73FullRealAssociatedStateTransport hfull d
  have targetMeasurable : MeasurableSet
      {input : Definition73RealAssociatedVariables d target.incidence |
        input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain target.layers tau).preimage measurable_snd
  have inclusion :
      {input : Definition73RealAssociatedVariables d source.incidence |
        input.2 ∈ definition73RealAssociatedTimeDomain source.layers tau} ⊆
      deletion.definition73FullRealAssociatedStateTransport hfull ⁻¹'
        {input | input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
    intro input hinput
    exact deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain
      tau (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input) hinput
  have first := Measure.map_mono (Measure.restrict_mono_set
    (sourceSchedule.definition73FullRegularAssociatedMeasure hfull
      deletion.source_wellFormed.linePathWellFormed sourcePresentations epsilon) inclusion) htransport
  rw [← Measure.restrict_map htransport targetMeasurable] at first
  exact first.trans (Measure.restrict_mono_measure
    (deletion.definition73FullRegularAssociatedMeasure_map_stateTransport_le hfull
      sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon) _)

/-- The original full-real deletion map decodes to the SAME actual recursive
all-edge state,including its literal retained signed clock. -/
theorem definition73FullRealAssociatedStateTransport_allEdge
    (deletion : AllODeletion source target) (full : source.IsFull)
    (input : Definition73RealAssociatedVariables d source.incidence) :
    definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
        (deletion.target_isFull full)
        (deletion.definition73FullRealAssociatedStateTransport full input) =
      deletion.definition73RealAssociatedStateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input) :=
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
    (deletion.target_isFull full)).apply_symm_apply _

end

end Boltzmann.Molecule.AllODeletion
