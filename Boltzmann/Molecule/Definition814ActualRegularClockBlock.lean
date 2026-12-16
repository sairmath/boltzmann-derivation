module

public import Boltzmann.Molecule.Definition73ClockBlockPrefixReconstruction
public import Boltzmann.Molecule.Definition73GrowingRegularIntegral

/-!
# The existing regular joint measure reconstructed with its selected clocks

The source is the EXISTING scheduled regular joint measure on the original
all-edge real phase/time variables. Its original bottom-volume construction
is retained. At each bottom input, the proved terminal-prefix reconstruction
uses the independently reduced prefix and the literal history-dependent
clock block, restoring each selected signed clock in its original slot.

The SAME arbitrary original-state observable is evaluated through the two
EXISTING inverse measurable history charts. No new decoder or source law is
chosen. The expanded integral keeps all original bottom correlations, all
unselected C/O outputs and times, and every selected radial/flux law once
per original atom. The consumed-mask corollary derives O-kind from that mask.

No source phase marginal is replaced by native volume. All real radii,
natural dimensions, empty selected sets and empty atom carriers are allowed.
This is an exact identity for the constructed regular measure, not an
unrestricted Delta, physical-indicator or general fixed-end cut assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRegularClockBlock

open Classical MeasureTheory ProbabilityTheory
open SelectedClockRestoration ReducedOverlapPrefix SelectedClockPrefix
open HistoricalClockProduct ClockBlockPrefixReconstruction
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-- The original regular source equals bottom volume, independently reduced
terminal history, and its actual selected clock block, under the SAME Q and
the exact original inverse coordinate charts. -/
theorem lintegral_actualRegular_eq_reduced_clockBlock
    (selected : Finset (Fin M.atomCount))
    (selectedKind : ∀ index ∈ selected, M.atomKind (schedule.atomAt index) = .O)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ bottom, ∫⁻ history, ∫⁻ clocks,
        Q ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
            (restoreClocks (selectedBefore selected M.atomCount le_rfl) clocks history)))
        ∂clockBlockKernel schedule hpath presentations selected epsilon M.atomCount le_rfl history
        ∂reducedPrefixKernel schedule hpath presentations selected epsilon M.atomCount le_rfl bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  rw [schedule.lintegral_definition73ScheduledRegularJointMeasure_eq_growing
    hpath presentations epsilon hQ]
  apply lintegral_congr
  intro bottom
  have htest : Measurable (fun history : Definition73GrowingHistoryPrefix d M M.atomCount =>
      Q ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history))) :=
    hQ.comp ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable.comp
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable)
  simpa only [clockBlockObservable] using
    lintegral_actualPrefix_eq_reduced_clockBlock schedule hpath presentations selected selectedKind
      epsilon M.atomCount le_rfl bottom htest

/-- The actual consumed branch mask selects DISTINCT original atom indices.
Their O-kind is proved from the original branch data, with no additional
kind or source-equivalence hypothesis on the supplied cut selection. -/
theorem lintegral_actualRegular_eq_consumed_clockBlock
    (selection : Finset M.Atom) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let selected := actualSelectedOverlapIndices schedule hpath presentations selection
    (∫⁻ state, Q state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ bottom, ∫⁻ history, ∫⁻ clocks,
        Q ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
            (restoreClocks (selectedBefore selected M.atomCount le_rfl) clocks history)))
        ∂clockBlockKernel schedule hpath presentations selected epsilon M.atomCount le_rfl history
        ∂reducedPrefixKernel schedule hpath presentations selected epsilon M.atomCount le_rfl bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  exact lintegral_actualRegular_eq_reduced_clockBlock schedule hpath presentations
    (actualSelectedOverlapIndices schedule hpath presentations selection)
    (fun index member => kind_of_mem_actualSelectedOverlapIndices
      schedule hpath presentations selection index member) epsilon hQ

end

end Boltzmann.Molecule.ActualRegularClockBlock
