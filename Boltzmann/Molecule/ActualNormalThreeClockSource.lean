module

public import Boltzmann.Molecule.ActualNormalThreeComplementSource
public import Boltzmann.Molecule.ActualSingletonClockReadback

/-!
# The actual normal-three source with an explicit original signed clock

The genuine original source first splits into one partner phase volume and
the original complement-free source. Its singleton historical clock block
is then evaluated as the actual overlap clock at the SAME original incoming
pair. The complete observable keeps all phases and all other signed clocks;
the deleted atom's clock alone is restored to the integrated time.
No source, mass, alignment, clock-domain or contact premise is introduced.
This removes the opaque clock-block observable, not the remaining native
angular identification or the complete ordered-word problem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalThreeClockSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalThreeComplementSource ActualSingletonClockReadback
open ActualDeletedComplementSource ActualODeletionZeroExpansion HistoricalClockProduct
open OverlapClockKernel
open scoped ENNReal ProbabilityTheory

noncomputable section
attribute [local instance] Classical.propDecidable Fintype.ofFinite

/-- The original complete source equals one actual partner phase volume,
the original complement-free source, and the original incoming-pair clock
kernel. THIS actual fixed-output shape supplies the singleton geometry;
the full Q retains every deleted-clock event and every remaining coordinate.
The clock's radial measure and one flux are retained, never normalized away. -/
theorem lintegral_original_eq_one_phase_time
    {source target : MoleculeData} {d : ℕ} (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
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
    let expanded := fun (phase : PhasePoint d)
      (state : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) true).incidence) =>
      zeroExpansion deletion (deletedWholeStateEquiv deletion d (state, fun _ => phase))
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ phase : PhasePoint d, ∫⁻ state, ∫⁻ time,
        Q ((expanded phase state).1,
          Function.update (expanded phase state).2 deletion.site.atom time)
          ∂overlapClockKernel d
            (epsilon, (presentations deletion.site.atom).incomingPhasePair
              (expanded phase state).1)
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon ∂volume := by
  intro expanded
  let chart := (definition73AtomOutputHistoryMeasurableEquiv (d := d)
    deletion.sourceWellFormed.linePathWellFormed presentations).trans
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv
  have sourceLaw := lintegral_original_eq_one_phase_clock deletion shape schedule
    targetSchedule scheduleA presentations targetPresentations pA epsilon hQ
  calc
    _ = ∫⁻ phase : PhasePoint d, ∫⁻ state,
        clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
          presentations {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount
          le_rfl (fun history => Q (chart.symm history)) (chart (expanded phase state))
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon ∂volume := sourceLaw
    _ = _ := by
      apply lintegral_congr
      intro phase
      apply lintegral_congr
      intro state
      exact clockBlockObservable_singleton_state schedule
        deletion.sourceWellFormed.linePathWellFormed presentations deletion.site.atom
        epsilon (expanded phase state) Q hQ

end

end Boltzmann.Molecule.ActualNormalThreeClockSource
