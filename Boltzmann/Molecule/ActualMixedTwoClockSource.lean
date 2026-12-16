module

public import Boltzmann.Molecule.ActualMixedTwoNoExtra
public import Boltzmann.Molecule.ActualDeletedComplementSource
public import Boltzmann.Molecule.ActualSingletonClockReadback

/-!
# Original source of an actual elementary-two O cut

For THIS co-singleton cut, the elementary-two nonserial condition rules
out newly empty replacement edges. The existing deleted/complement source
identity therefore has no additional phase integral. Its original singleton
clock block is the actual overlap clock at the same incoming pair.

All original phases, signed clocks, empty spectators and the complete Q
remain. This is a necessary source-facing step toward native mixed-two
insertion; the identification with the independently defined fixed child
kernel is not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReviewerP814MixedTwoClockSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedComplementSource ActualODeletionZeroExpansion
open ActualSingletonClockReadback HistoricalClockProduct OverlapClockKernel
open scoped ENNReal ProbabilityTheory

noncomputable section
attribute [local instance] Classical.propDecidable Fintype.ofFinite

/-- The actual original source is the actual free-complement source followed
by one original signed overlap clock. The absence of extra phase coordinates
comes from the actual fixed-output shape, not a supplied cardinality or law. -/
theorem lintegral_original_eq_complement_time
    {source target : MoleculeData} {d : ℕ} (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsTwo
        Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let expanded := fun state : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true).incidence =>
      zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, fun _ => 0))
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, ∫⁻ time,
        Q ((expanded state).1,
          Function.update (expanded state).2 deletion.site.atom time)
          ∂overlapClockKernel d
            (epsilon, (presentations deletion.site.atom).incomingPhasePair
              (expanded state).1)
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
  intro expanded
  let Extra := {edge : target.incidence.Edge //
    (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
      target.incidence.edgeForm edge = EdgeForm.emptyEnd}
  obtain ⟨first, second⟩ :=
    ReviewerP814MixedTwoNoExtra.replacement_not_empty deletion shape
  letI : IsEmpty Extra := ⟨by
    intro edge
    rcases edge.property.1 with same | same
    · exact first (same ▸ edge.property.2)
    · exact second (same ▸ edge.property.2)⟩
  let chart := (definition73AtomOutputHistoryMeasurableEquiv (d := d)
    deletion.sourceWellFormed.linePathWellFormed presentations).trans
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv
  let restored := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
    clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
      presentations {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount
      le_rfl (fun history => Q (chart.symm history)) (chart (zeroExpansion deletion state))
  have sourceLaw := lintegral_original_eq_complement_clock_product deletion
    schedule targetSchedule scheduleA presentations targetPresentations pA epsilon hQ
  change (∫⁻ state, Q state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫⁻ extra : Extra → PhasePoint d, ∫⁻ state,
      restored (deletedWholeStateEquiv deletion d (state, extra))
        ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon
        ∂(Measure.pi fun _ : Extra => (volume : Measure (PhasePoint d))) at sourceLaw
  rw [Measure.pi_of_empty (fun _ : Extra => (volume : Measure (PhasePoint d)))
    (fun _ => 0), lintegral_dirac] at sourceLaw
  calc
    _ = ∫⁻ state, restored (deletedWholeStateEquiv deletion d (state, fun _ => 0))
        ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := sourceLaw
    _ = _ := by
      apply lintegral_congr
      intro state
      exact clockBlockObservable_singleton_state schedule
        deletion.sourceWellFormed.linePathWellFormed presentations deletion.site.atom
        epsilon (expanded state) Q hQ

end
end Boltzmann.Molecule.ReviewerP814MixedTwoClockSource
