module

public import Boltzmann.Molecule.ActualDeletedFreeSourceProduct
public import Boltzmann.Molecule.ActualAllSelectedSource
public import Boltzmann.Molecule.ActualODeletionClockBlock
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport

/-!
# The actual deleted molecule is the original complement source plus empty phases

For the actual cut selecting every atom except the removed O site, the target
selection is proved universal. Its actual all-selected free source is the
whole target source, by the complete regular-extension and volume laws.
Composing with the genuine deletion/free product gives the ORIGINAL free-cut
source and every literal new empty phase. Finally the original historical
clock block restores the complete original observable, including deleted-clock
events. No cut/free source identification, mass, event descent, fixed-phase
alignment or exactly-one-empty condition is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedComplementSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedCutAtomPortEquiv ActualDeletedFullSelection ActualAllSelectedState
open ActualDeletedFreeState ActualDeletedFreeSourceProduct ActualODeletionZeroExpansion
open HistoricalClockProduct
open scoped ENNReal ProbabilityTheory

noncomputable section
attribute [local instance] Classical.propDecidable Fintype.ofFinite

private def allSelectedStateOfEq (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ) (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wf selection true).incidence ≃ᵐ
      Definition73AllEdgeRealAssociatedVariables d data.incidence := by
  subst selection
  exact allSelectedFreeStateEquiv data wf d

private theorem lintegral_allSelected_of_eq (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (same : selection = Finset.univ) {d : ℕ}
    (scheduleA : (generalCutOutputData data wf selection true).incidence.Definition73AtomLinearization)
    (scheduleM : data.incidence.Definition73AtomLinearization)
    (pA : (generalCutOutputData data wf selection true).incidence.Definition73AtomBranchPresentationFamily)
    (pM : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    ∫⁻ state, Q state ∂scheduleM.definition73ScheduledRegularJointMeasure pM epsilon =
      ∫⁻ state, Q (allSelectedStateOfEq data wf selection same d state)
        ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon := by
  subst selection
  exact ActualAllSelectedSource.lintegral_joint_eq_allSelectedFree
    data wf scheduleA scheduleM pA pM epsilon Q hQ

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "B" => MoleculeData.incidence (generalCutOutputData target deletion.targetWellFormed
  (targetSelection deletion S) true)
local notation "Extra" => {edge : target.incidence.Edge //
  (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
    target.incidence.edgeForm edge = EdgeForm.emptyEnd}

/-- Literal whole-target state chart, from the ORIGINAL complement-cut state
and every actual newly empty replacement phase. All clocks and old/fixed/empty
coordinates are retained; universality is proved, not an input equality. -/
def deletedWholeStateEquiv (d : ℕ) :
    (Definition73AllEdgeRealAssociatedVariables d A × (Extra → PhasePoint d)) ≃ᵐ
      Definition73AllEdgeRealAssociatedVariables d target.incidence :=
  (deletedFreeStateEquiv deletion S (Finset.notMem_erase _ _) d).trans
    (allSelectedStateOfEq target deletion.targetWellFormed (targetSelection deletion S)
      (targetSelection_erase_site_eq_univ deletion) d)

/-- Genuine whole deleted source equals the old actual complement-free source
times literal Extra phase volume. The same complete Q is evaluated under the
actual state chart; zero, one and two new empty phases are all permitted. -/
theorem lintegral_target_eq_complement_product {d : ℕ}
    (scheduleA : (A).Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (pA : (A).Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    ∫⁻ state, Q state
        ∂targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon =
      ∫⁻ extra : Extra → PhasePoint d, ∫⁻ state,
        Q (deletedWholeStateEquiv deletion d (state, extra))
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon
          ∂(Measure.pi fun _ : Extra => (volume : Measure (PhasePoint d))) := by
  let wfB := generalCutOutputData_wellFormed target deletion.targetWellFormed
    (targetSelection deletion S) true
  let scheduleB := wfB.parentAcyclic.definition73AtomLinearization
  let pB := wfB.definition73AtomBranchPresentationFamily
  let chart := allSelectedStateOfEq target deletion.targetWellFormed
    (targetSelection deletion S) (targetSelection_erase_site_eq_univ deletion) d
  calc
    _ = ∫⁻ state, Q (chart state)
        ∂scheduleB.definition73ScheduledRegularJointMeasure pB epsilon :=
      lintegral_allSelected_of_eq target deletion.targetWellFormed
        (targetSelection deletion S) (targetSelection_erase_site_eq_univ deletion)
        scheduleB targetSchedule pB targetPresentations epsilon Q hQ
    _ = _ := lintegral_joint_eq_extra_source deletion S (Finset.notMem_erase _ _)
      scheduleA scheduleB pA pB epsilon (fun state => Q (chart state))
      (hQ.comp chart.measurable)

/-- Actual original source, not a supplied target functional: restore its
deleted signed clock with the historical radial-time/ONE-flux block, then
integrate against the actual original complement-free source and Extra volume.
No future continuation or surviving measure is normalized. -/
theorem lintegral_original_eq_complement_clock_product {d : ℕ}
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (scheduleA : (A).Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (pA : (A).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let chart := (definition73AtomOutputHistoryMeasurableEquiv
      deletion.sourceWellFormed.linePathWellFormed presentations).trans
        schedule.definition73GrowingHistoryTerminalMeasurableEquiv
    let restored := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
      clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
        presentations {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount
        le_rfl (fun history => Q (chart.symm history)) (chart (zeroExpansion deletion state))
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ extra : Extra → PhasePoint d, ∫⁻ state,
        restored (deletedWholeStateEquiv deletion d (state, extra))
          ∂scheduleA.definition73ScheduledRegularJointMeasure pA epsilon
          ∂(Measure.pi fun _ : Extra => (volume : Measure (PhasePoint d))) := by
  intro chart restored
  have hrestored : Measurable restored :=
    (measurable_clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
      presentations {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount
      le_rfl (hQ.comp chart.symm.measurable)).comp
        (chart.measurable.comp (measurable_zeroExpansion deletion))
  calc
    _ = ∫⁻ state, restored state
        ∂targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon :=
      ActualODeletionClockBlock.lintegral_actualRegular_eq_target_clockBlock
        deletion schedule targetSchedule presentations targetPresentations epsilon hQ
    _ = _ := lintegral_target_eq_complement_product deletion scheduleA targetSchedule
      pA targetPresentations epsilon restored hrestored

end

end Boltzmann.Molecule.ActualDeletedComplementSource
