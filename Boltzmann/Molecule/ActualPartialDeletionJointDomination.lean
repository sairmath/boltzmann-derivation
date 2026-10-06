module

public import Boltzmann.Molecule.ActualODeletionPrefix
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Actual partial deletion prefixes preserve regular joint domination

Definition 8.10 and Proposition 8.18 allow a finite deletion prefix to stop
before all O atoms have been removed. Reuse the existing literal certified
ODeletionPrefix, its stateTransport and its measurable actual surgeries.
Intermediate schedules and presentations are constructed from well-formedness.
The true original regular joint law is mapped below the true target law,
also on the original and target full strict clock domains. There is no
terminal all-C assumption, replacement by ambient-survivor edges, or supplied
per-step measure inequality.

The last theorem is the SAME target-observable lower-integral consumer of
this actual measure inequality. Literal Q_M transport and splitting events
that depend on deleted clocks remain distinct inputs for the full operation
consumer; this file does not discard those clocks from arbitrary events.
No new trace datatype or generic Delta theory is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The existing actual partial prefix, with arbitrary remaining O atoms,
maps the original regular joint measure below the final regular law. -/
theorem map_regularJointMeasure_le
    (trace : ODeletionPrefix source target)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) :
    (sourceSchedule.definition73ScheduledRegularJointMeasure (d := d)
      sourcePresentations epsilon).map trace.stateTransport ≤
      targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon := by
  induction trace with
  | done data wellFormed =>
      change (sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon).map
        id ≤ targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon
      rw [Measure.map_id, sourceSchedule.definition73ScheduledRegularJointMeasure_eq_of_choices
        targetSchedule wellFormed.linePathWellFormed sourcePresentations targetPresentations epsilon]
  | step first rest ih =>
      let middleSchedule := first.targetWellFormed.parentAcyclic.definition73AtomLinearization
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have firstBound := first.definition73ScheduledRegularJointMeasure_map_stateTransport_le
        (d := d) sourceSchedule middleSchedule sourcePresentations middlePresentations epsilon
      have restBound := ih middleSchedule targetSchedule middlePresentations targetPresentations
      have mapped := Measure.map_mono firstBound (rest.measurable_stateTransport (d := d))
      rw [Measure.map_map (rest.measurable_stateTransport (d := d))
        (first.measurable_definition73RealAssociatedStateTransport d)] at mapped
      exact mapped.trans restBound

/-- Each actual retained-clock map preserves its own original layer domain;
no caller-supplied domain descent or terminal-C condition is used. -/
theorem stateTransport_mem_realTimeDomain
    (trace : ODeletionPrefix source target) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (member : state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau) :
    (trace.stateTransport state).2 ∈ definition73RealAssociatedTimeDomain target.layers tau := by
  induction trace with
  | done _ _ => exact member
  | step first rest ih =>
      exact ih (first.definition73RealAssociatedStateTransport state)
        (first.definition73RealAtomTimesTransport_mem_realAssociatedTimeDomain tau state.2 member)

/-- Actual joint domination retains both full signed-clock domains after
any finite deletion prefix, even when the target still contains O atoms. -/
theorem map_restrict_realTimeDomain_le
    (trace : ODeletionPrefix source target)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :
    ((sourceSchedule.definition73ScheduledRegularJointMeasure (d := d)
      sourcePresentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau}).map
          trace.stateTransport ≤
      (targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
  have measurableTransport := trace.measurable_stateTransport (d := d)
  have measurableTarget : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} :=
    (measurableSet_definition73RealAssociatedTimeDomain target.layers tau).preimage measurable_snd
  have inclusion :
      {state : Definition73AllEdgeRealAssociatedVariables d source.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau} ⊆
      trace.stateTransport ⁻¹'
        {state | state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
    intro state member
    exact trace.stateTransport_mem_realTimeDomain tau state member
  have first := Measure.map_mono (Measure.restrict_mono_set
    (sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon) inclusion)
    measurableTransport
  rw [← Measure.restrict_map measurableTransport measurableTarget] at first
  exact first.trans (Measure.restrict_mono_measure
    (trace.map_regularJointMeasure_le sourceSchedule targetSchedule
      sourcePresentations targetPresentations epsilon) _)

/-- The SAME measurable target test, pulled through the literal composed
surgery, is bounded using the proved actual joint law and full clock domains.
Infinite lower-integral values are retained; no L1 or boundedness is assumed. -/
theorem lintegral_stateTransport_realTimeDomain_le
    (trace : ODeletionPrefix source target)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    (∫⁻ state, Q (trace.stateTransport state)
      ∂(sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau}) ≤
      ∫⁻ state, Q state
        ∂(targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon).restrict
          {state | state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau} := by
  rw [← lintegral_map measurableQ (trace.measurable_stateTransport (d := d))]
  exact lintegral_mono' (trace.map_restrict_realTimeDomain_le sourceSchedule targetSchedule
    sourcePresentations targetPresentations epsilon tau) le_rfl

end

end Boltzmann.Molecule.ODeletionPrefix
