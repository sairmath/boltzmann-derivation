module

public import Boltzmann.Molecule.ActualODeletionClockBlock
public import Boltzmann.Molecule.ActualODeletionPrefix
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Exact clock restoration after an actual finite O-deletion prefix

Use the existing certified ODeletionPrefix, including its identity case
and prefixes whose target still contains O atoms. At each actual surgery,
the one-step clock-block observable reconstructs the entire previous test.
The resulting nested observable retains every deleted original clock and
all earlier/future dependence. It is not replaced by a product of independent
clock laws or by a test which simply forgets deleted coordinates.

Intermediate genuine schedules and presentations are constructed from
the certified intermediate molecule's well-formedness. The original and
final choices may be arbitrary; the identity case uses the existing actual
regular-construction choice independence. The induction consumes the proved
one-deletion integral equality, with no per-step source or mass premise.
This is the deletion-prefix part of the actual regular-source operation
chain, not a complete cutting/splitting sequence or unrestricted Delta law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualODeletionPrefixClockBlock

open Classical MeasureTheory ProbabilityTheory
open ActualODeletionZeroExpansion ActualODeletionClockBlock HistoricalClockProduct
open scoped ENNReal ProbabilityTheory

noncomputable section

private def oneStepObservable {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞) :
    Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞ :=
  let chart := (definition73AtomOutputHistoryMeasurableEquiv
    deletion.sourceWellFormed.linePathWellFormed presentations).trans
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv
  fun state => clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
    presentations {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount
    le_rfl (fun history => Q (chart.symm history)) (chart (zeroExpansion deletion state))

private theorem measurable_oneStepObservable {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    Measurable (oneStepObservable deletion schedule presentations epsilon Q) := by
  let chart : Definition73AllEdgeRealAssociatedVariables d source.incidence ≃ᵐ
      Definition73GrowingHistoryPrefix d source.incidence source.incidence.atomCount :=
    (definition73AtomOutputHistoryMeasurableEquiv
      deletion.sourceWellFormed.linePathWellFormed presentations).trans
        schedule.definition73GrowingHistoryTerminalMeasurableEquiv
  have htest : Measurable (fun history => Q (chart.symm history)) :=
    hQ.comp chart.symm.measurable
  have hblock := measurable_clockBlockObservable schedule
    deletion.sourceWellFormed.linePathWellFormed presentations
    {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount le_rfl htest
  exact hblock.comp (chart.measurable.comp (measurable_zeroExpansion deletion))

/-- Literal ordered restoration on the EXISTING certified deletion prefix.
The first removed clock is integrated inside the continuation passed to the
rest of the prefix. Every original observable coordinate remains available.
No new trace type or caller-supplied intermediate family is introduced. -/
def restoredObservable {d : ℕ} :
    {source target : MoleculeData} → ODeletionPrefix source target →
      source.incidence.Definition73AtomLinearization →
      source.incidence.Definition73AtomBranchPresentationFamily → ℝ →
      (Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞) →
      Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞
  | _, _, .done _ _, _, _, _, Q => Q
  | _, _, .step first rest, schedule, presentations, epsilon, Q =>
      restoredObservable rest
        first.targetWellFormed.parentAcyclic.definition73AtomLinearization
        first.targetWellFormed.definition73AtomBranchPresentationFamily epsilon
        (oneStepObservable first schedule presentations epsilon Q)

/-- Every restored full continuation is measurable, by the actual one-step
clock-block theorem and structural recursion on the certified prefix. -/
theorem measurable_restoredObservable {source target : MoleculeData} {d : ℕ}
    (trace : ODeletionPrefix source target)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    Measurable (restoredObservable trace sourceSchedule sourcePresentations epsilon Q) := by
  induction trace with
  | done _ _ => exact hQ
  | step first rest ih =>
      let middleSchedule := first.targetWellFormed.parentAcyclic.definition73AtomLinearization
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      exact ih middleSchedule middlePresentations
        (measurable_oneStepObservable first sourceSchedule sourcePresentations epsilon hQ)

/-- The SAME original full Q-integral equals the genuine final target
regular-source integral of the literal nested clock restoration. Intermediate
choices, one-step source equalities and measurable continuations are produced
internally; the prefix may be empty or leave arbitrary O atoms in its target. -/
theorem lintegral_actualRegular_eq_restoredObservable
    {source target : MoleculeData} {d : ℕ}
    (trace : ODeletionPrefix source target)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state
      ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon) =
      ∫⁻ state, restoredObservable trace sourceSchedule sourcePresentations epsilon Q state
        ∂targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon := by
  induction trace with
  | done data wellFormed =>
      change (∫⁻ state, Q state
        ∂sourceSchedule.definition73ScheduledRegularJointMeasure sourcePresentations epsilon) =
        ∫⁻ state, Q state
          ∂targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon
      rw [sourceSchedule.definition73ScheduledRegularJointMeasure_eq_of_choices
        targetSchedule wellFormed.linePathWellFormed sourcePresentations targetPresentations epsilon]
  | step first rest ih =>
      let middleSchedule := first.targetWellFormed.parentAcyclic.definition73AtomLinearization
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have firstEquality := lintegral_actualRegular_eq_target_clockBlock first
        sourceSchedule middleSchedule sourcePresentations middlePresentations epsilon hQ
      have middleMeasurable :
          Measurable (oneStepObservable first sourceSchedule sourcePresentations epsilon Q) :=
        measurable_oneStepObservable first sourceSchedule sourcePresentations epsilon hQ
      have restEquality := ih middleSchedule targetSchedule middlePresentations targetPresentations
        middleMeasurable
      exact firstEquality.trans restEquality

end

end Boltzmann.Molecule.ActualODeletionPrefixClockBlock
