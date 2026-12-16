module

public import Boltzmann.Molecule.ActualODeletionReducedSource
public import Boltzmann.Molecule.Definition73ClockBlockPrefixReconstruction
public import Boltzmann.Molecule.Definition73GrowingRegularIntegral

/-!
# The original O-deletion source with its actual deleted clock restored

The original full source is reconstructed by the existing selected-clock
theorem. Its independently reduced measure is then replaced by the ACTUAL
deleted molecule's raw kernel using the proved one-deletion equality, not
an input assumption. The target state is expanded at reference clock zero,
and the existing original clock block restores precisely the removed O
clock with its genuine historical radial-time/one-flux law.

The same arbitrary complete original-state observable is used throughout;
earlier and future dependence, signed clocks, fixed phases, empty ends and
epsilon are retained. The all-bottom theorem uses the certified scalar-one
bottom reindexing to give the actual target regular joint source. No kernel
mass is normalized or replaced by ordinary clock volume. General fixed-end
cut composition, physical indicator acceptance and (9.77) remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualODeletionClockBlock

open Classical MeasureTheory ProbabilityTheory
open ActualODeletionZeroExpansion ActualODeletionReducedSource ReducedOverlapPrefix
open HistoricalClockProduct ClockBlockPrefixReconstruction
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- Exact original raw source at EVERY bottom input, expressed using the
genuine deleted raw source and the original selected clock-block operator.
The full continuation Q may depend on every original edge and clock. -/
theorem lintegral_actualRawBoundary_eq_target_clockBlock
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d source.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let chart := (definition73AtomOutputHistoryMeasurableEquiv
      deletion.sourceWellFormed.linePathWellFormed presentations).trans
        schedule.definition73GrowingHistoryTerminalMeasurableEquiv
    (∫⁻ state, Q state ∂schedule.definition73RawBottomBoundaryKernel
      presentations epsilon bottom) =
      ∫⁻ state, clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
        presentations {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount
        le_rfl (fun history => Q (chart.symm history)) (chart (zeroExpansion deletion state))
        ∂targetSchedule.definition73RawBottomBoundaryKernel targetPresentations epsilon
          (deletion.definition73BottomPhaseMeasurableEquiv d bottom) := by
  let chart : Definition73AllEdgeRealAssociatedVariables d source.incidence ≃ᵐ
      Definition73GrowingHistoryPrefix d source.incidence source.incidence.atomCount :=
    (definition73AtomOutputHistoryMeasurableEquiv
      deletion.sourceWellFormed.linePathWellFormed presentations).trans
        schedule.definition73GrowingHistoryTerminalMeasurableEquiv
  let selected : Finset (Fin source.incidence.atomCount) := {schedule.indexOf deletion.site.atom}
  let test : Definition73GrowingHistoryPrefix d source.incidence source.incidence.atomCount →
      ℝ≥0∞ := fun history => Q (chart.symm history)
  let observable := clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
    presentations selected epsilon source.incidence.atomCount le_rfl test
  have htest : Measurable test := hQ.comp chart.symm.measurable
  have hobservable : Measurable observable := measurable_clockBlockObservable schedule
    deletion.sourceWellFormed.linePathWellFormed presentations selected epsilon
      source.incidence.atomCount le_rfl htest
  have selectedKind : ∀ index ∈ selected,
      source.incidence.atomKind (schedule.atomAt index) = .O := by
    intro index member
    obtain rfl := Finset.mem_singleton.mp member
    simpa only [schedule.atomAt_indexOf] using deletion.site.isO
  have originalMap :
      (schedule.definition73GrowingHistoryPrefixKernel
        deletion.sourceWellFormed.linePathWellFormed presentations epsilon
        source.incidence.atomCount le_rfl bottom).map chart.symm =
        schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom := by
    have mapped := congrArg
      (fun kernel : Kernel (Definition73BottomEndPhaseConfiguration d source.incidence)
        (Definition73AllEdgeRealAssociatedVariables d source.incidence) => kernel bottom)
      (schedule.definition73GrowingHistoryPrefixKernel_terminal_map_state
        deletion.sourceWellFormed.linePathWellFormed presentations epsilon)
    change ((schedule.definition73GrowingHistoryPrefixKernel
      deletion.sourceWellFormed.linePathWellFormed presentations epsilon
      source.incidence.atomCount le_rfl).map chart.symm) bottom = _ at mapped
    rw [Kernel.map_apply _ chart.symm.measurable] at mapped
    exact mapped
  have reducedMap :
      (reducedPrefixKernel schedule deletion.sourceWellFormed.linePathWellFormed presentations
        selected epsilon source.incidence.atomCount le_rfl bottom).map chart.symm =
      (targetSchedule.definition73RawBottomBoundaryKernel targetPresentations epsilon
        (deletion.definition73BottomPhaseMeasurableEquiv d bottom)).map (zeroExpansion deletion) :=
    map_reducedPrefixKernel_eq_target deletion schedule targetSchedule presentations
      targetPresentations epsilon bottom
  change (∫⁻ state, Q state ∂schedule.definition73RawBottomBoundaryKernel
    presentations epsilon bottom) =
      ∫⁻ state, observable (chart (zeroExpansion deletion state))
        ∂targetSchedule.definition73RawBottomBoundaryKernel targetPresentations epsilon
          (deletion.definition73BottomPhaseMeasurableEquiv d bottom)
  calc
    _ = ∫⁻ history, test history
        ∂schedule.definition73GrowingHistoryPrefixKernel
          deletion.sourceWellFormed.linePathWellFormed presentations epsilon
          source.incidence.atomCount le_rfl bottom := by
      rw [← originalMap, lintegral_map hQ chart.symm.measurable]
    _ = ∫⁻ history, observable history
        ∂reducedPrefixKernel schedule deletion.sourceWellFormed.linePathWellFormed presentations
          selected epsilon source.incidence.atomCount le_rfl bottom :=
      lintegral_actualPrefix_eq_reduced_clockBlock schedule
        deletion.sourceWellFormed.linePathWellFormed presentations selected selectedKind
        epsilon source.incidence.atomCount le_rfl bottom htest
    _ = ∫⁻ state, observable (chart state)
        ∂(reducedPrefixKernel schedule deletion.sourceWellFormed.linePathWellFormed presentations
          selected epsilon source.incidence.atomCount le_rfl bottom).map chart.symm := by
      rw [lintegral_map (f := fun state => observable (chart state))
        (hobservable.comp chart.measurable) chart.symm.measurable]
      simp only [MeasurableEquiv.apply_symm_apply]
    _ = _ := by
      rw [reducedMap, lintegral_map (f := fun state => observable (chart state))
        (hobservable.comp chart.measurable)
        (measurable_zeroExpansion deletion)]

/-- The complete original regular source equals the actual TARGET regular
source with the original removed clock block restored. The certified bottom
bijection contributes scalar one and retains every empty/fixed bottom end. -/
theorem lintegral_actualRegular_eq_target_clockBlock
    {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target)
    (schedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let chart := (definition73AtomOutputHistoryMeasurableEquiv
      deletion.sourceWellFormed.linePathWellFormed presentations).trans
        schedule.definition73GrowingHistoryTerminalMeasurableEquiv
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ state, clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
        presentations {schedule.indexOf deletion.site.atom} epsilon source.incidence.atomCount
        le_rfl (fun history => Q (chart.symm history)) (chart (zeroExpansion deletion state))
        ∂targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon := by
  let chart : Definition73AllEdgeRealAssociatedVariables d source.incidence ≃ᵐ
      Definition73GrowingHistoryPrefix d source.incidence source.incidence.atomCount :=
    (definition73AtomOutputHistoryMeasurableEquiv
      deletion.sourceWellFormed.linePathWellFormed presentations).trans
        schedule.definition73GrowingHistoryTerminalMeasurableEquiv
  let selected : Finset (Fin source.incidence.atomCount) := {schedule.indexOf deletion.site.atom}
  let test : Definition73GrowingHistoryPrefix d source.incidence source.incidence.atomCount →
      ℝ≥0∞ := fun history => Q (chart.symm history)
  let observable := clockBlockObservable schedule deletion.sourceWellFormed.linePathWellFormed
    presentations selected epsilon source.incidence.atomCount le_rfl test
  let targetTest : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞ :=
    fun state => observable (chart (zeroExpansion deletion state))
  have htest : Measurable test := hQ.comp chart.symm.measurable
  have hobservable : Measurable observable := measurable_clockBlockObservable schedule
    deletion.sourceWellFormed.linePathWellFormed presentations selected epsilon
      source.incidence.atomCount le_rfl htest
  have htargetTest : Measurable targetTest :=
    hobservable.comp (chart.measurable.comp (measurable_zeroExpansion deletion))
  change (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure
      presentations epsilon) =
    ∫⁻ state, targetTest state
      ∂targetSchedule.definition73ScheduledRegularJointMeasure targetPresentations epsilon
  rw [schedule.lintegral_definition73ScheduledRegularJointMeasure presentations epsilon hQ,
    targetSchedule.lintegral_definition73ScheduledRegularJointMeasure
      targetPresentations epsilon htargetTest]
  calc
    _ = ∫⁻ bottom, ∫⁻ state, targetTest state
        ∂targetSchedule.definition73RawBottomBoundaryKernel targetPresentations epsilon
          (deletion.definition73BottomPhaseMeasurableEquiv d bottom)
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d source.incidence)) := by
      apply lintegral_congr
      intro bottom
      exact lintegral_actualRawBoundary_eq_target_clockBlock deletion schedule targetSchedule
        presentations targetPresentations epsilon bottom hQ
    _ = _ := by
      have sameSource : Fintype.ofFinite source.incidence.BottomEnd =
          Subtype.fintype source.incidence.IsBottomEnd := Subsingleton.elim _ _
      have sameTarget : Fintype.ofFinite target.incidence.BottomEnd =
          Subtype.fintype target.incidence.IsBottomEnd := Subsingleton.elim _ _
      rw [sameSource, sameTarget]
      exact (deletion.measurePreserving_definition73BottomPhaseMeasurableEquiv d).lintegral_comp
          (htargetTest.lintegral_kernel
            (κ := targetSchedule.definition73RawBottomBoundaryKernel targetPresentations epsilon))

end

end Boltzmann.Molecule.ActualODeletionClockBlock
