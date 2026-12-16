module

public import Boltzmann.Molecule.Definition73ODeletionRegularJointDomination
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Actual all-O deletion: regular joint-measure domination

Locked source: arXiv:2408.07818v3, Definitions 3.10--3.11, 7.3 and 8.10,
Proposition 7.5 and Proposition 8.13, printed pages 28--29, 64--67 and
70--72. The operation order deletes all O-atoms before cutting.

The existing actual recursive state map is measurable and pushes the
original scheduled regular joint measure below the final one. At each
genuine deletion step, intermediate schedules and branch presentations
are constructed from actual well-formedness, not supplied as additional
existence or comparison premises. The zero-step case uses the proved
schedule/presentation independence on the same original molecule.

The whole strict time-domain version follows the actual retained clocks
through every step. All real epsilon values, all dimensions, empty lines
and the zero-step C-molecule case remain. There is no fullness, positive
epsilon, target regularity or target-domain hypothesis.

These are regular-only measures integrating all bottom phases, not the
unrestricted Delta operator, fixed-end disintegration, a cutting
factorization or full Proposition 8.18. No physical acceptance is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The actual recursive all-O state map is measurable, including the zero-step case. -/
theorem measurable_definition73RealAssociatedStateTransport
    (deletion : AllODeletion source target) (d : ℕ) :
    Measurable (deletion.definition73RealAssociatedStateTransport (d := d)) := by
  induction deletion with
  | done _ _ _ => exact measurable_id
  | step first rest ih =>
      exact ih.comp (first.measurable_definition73RealAssociatedStateTransport d)

/-- Domination follows the actual deletion trace. Intermediate schedules
and branch presentations are constructed from their genuine well-formed data. -/
theorem definition73ScheduledRegularJointMeasure_map_stateTransport_le
    (deletion : AllODeletion source target)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    (sourceSchedule.definition73ScheduledRegularJointMeasure (d := d)
        sourcePresentations epsilon).map deletion.definition73RealAssociatedStateTransport ≤
      targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon := by
  induction deletion with
  | done data hwell _ =>
      change (sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon).map
        id ≤ targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon
      rw [Measure.map_id, sourceSchedule.definition73ScheduledRegularJointMeasure_eq_of_choices
        targetSchedule hwell.linePathWellFormed sourcePresentations targetPresentations epsilon]
  | step first rest ih =>
      let intermediateSchedule := first.targetWellFormed.parentAcyclic.definition73AtomLinearization
      let intermediatePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have firstBound := first.definition73ScheduledRegularJointMeasure_map_stateTransport_le
        (d := d) sourceSchedule intermediateSchedule sourcePresentations intermediatePresentations epsilon
      have restBound := ih intermediateSchedule targetSchedule
        intermediatePresentations targetPresentations
      have mapped := Measure.map_mono firstBound
        (rest.measurable_definition73RealAssociatedStateTransport d)
      rw [Measure.map_map (rest.measurable_definition73RealAssociatedStateTransport d)
        (first.measurable_definition73RealAssociatedStateTransport d)] at mapped
      exact mapped.trans restBound

/-- Each side retains its own whole strict time domain throughout the actual
all-O sequence; no target-domain premise is needed. -/
theorem definition73ScheduledRegularJointMeasure_restrict_domain_map_stateTransport_le
    (deletion : AllODeletion source target)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :
    ((sourceSchedule.definition73ScheduledRegularJointMeasure (d := d)
        sourcePresentations epsilon).restrict
      {state | state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau}).map
        deletion.definition73RealAssociatedStateTransport ≤
      (targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
  have htransport := deletion.measurable_definition73RealAssociatedStateTransport d
  have targetMeasurable : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain target.layers tau).preimage measurable_snd
  have inclusion :
      {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau} ⊆
      deletion.definition73RealAssociatedStateTransport ⁻¹'
        {state | state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
    intro state hstate
    exact deletion.definition73RealAssociatedStateTransport_mem_realAssociatedTimeDomain tau state hstate
  have first := Measure.map_mono (Measure.restrict_mono_set
    (sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon) inclusion)
    htransport
  rw [← Measure.restrict_map htransport targetMeasurable] at first
  exact first.trans (Measure.restrict_mono_measure
    (deletion.definition73ScheduledRegularJointMeasure_map_stateTransport_le
      sourceSchedule targetSchedule sourcePresentations targetPresentations epsilon) _)

end

end Boltzmann.Molecule.AllODeletion
