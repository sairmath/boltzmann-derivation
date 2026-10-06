module

public import Boltzmann.Molecule.Definition814CompressedPrefixIntertwining
public import Boltzmann.Molecule.Definition814ActualRegularClockBlock

/-!
# The original regular source through compressed phases and original clocks

The independently constructed compressed prefix retains every original
bottom phase, every unconsumed original branch and every original time slot.
Its proved decoder image is the independently reduced prefix, not a supplied
source-equivalence premise. Applying that image identity to the measurable
complete clock-block observable gives the original regular source integral.

The selected clock law is evaluated at the SAME decoded correlated history
as the complete test. Each selected original O atom contributes its one
radial/flux law and signed clock; no remaining C/O factor is discarded.
Both existing inverse history charts and the original bottom volume remain.
The raw boundary corollary is pointwise at every original bottom input.

These equalities concern the existing constructed regular measure. They do
not substitute native independent root marginals, assert unrestricted Delta,
or close physical acceptance or the mixed fixed-end Proposition 8.14 law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRegularCompressedClockBlock

open Classical MeasureTheory ProbabilityTheory
open SelectedClockRestoration ReducedOverlapPrefix SelectedClockPrefix HistoricalClockProduct
open CompressedPrefixCoordinates CompressedPrefixKernel CompressedPrefixIntertwining
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-- The complete measurable clock-block test transports under the proved
decoder image. No marginal independence or finite test integral is needed. -/
theorem lintegral_reduced_clockBlock_eq_compressed
    (selection : Finset M.Atom) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {Q : Definition73GrowingHistoryPrefix d M count → ℝ≥0∞} (hQ : Measurable Q) :
    let selected := actualSelectedOverlapIndices schedule hpath presentations selection
    (∫⁻ history, clockBlockObservable schedule hpath presentations selected epsilon count bound Q
      history ∂reducedPrefixKernel schedule hpath presentations selected epsilon count bound bottom) =
      ∫⁻ compressed, clockBlockObservable schedule hpath presentations selected epsilon count bound Q
        (decodeCompressedPrefix schedule hpath presentations selection count bound compressed)
        ∂compressedPrefixKernel (d := d) schedule hpath presentations selection epsilon count bound bottom := by
  dsimp only
  rw [← map_compressedPrefix_decode_eq_reduced
    schedule hpath presentations selection epsilon count bound bottom]
  exact lintegral_map
    (measurable_clockBlockObservable schedule hpath presentations
      (actualSelectedOverlapIndices schedule hpath presentations selection) epsilon count bound hQ)
    (measurable_decodeCompressedPrefix schedule hpath presentations selection count bound)

/-- SAME original all-edge test, original bottom volume, independently
compressed phase law and the true clock law at its decoded history. -/
theorem lintegral_actualRegular_eq_compressed_clockBlock
    (selection : Finset M.Atom) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let selected := actualSelectedOverlapIndices schedule hpath presentations selection
    (∫⁻ state, Q state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ bottom, ∫⁻ compressed, ∫⁻ clocks,
        Q ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
            (restoreClocks (selectedBefore selected M.atomCount le_rfl) clocks
              (decodeCompressedPrefix schedule hpath presentations selection
                M.atomCount le_rfl compressed))))
        ∂clockBlockKernel schedule hpath presentations selected epsilon M.atomCount le_rfl
          (decodeCompressedPrefix schedule hpath presentations selection M.atomCount le_rfl compressed)
        ∂compressedPrefixKernel (d := d) schedule hpath presentations selection epsilon M.atomCount le_rfl bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  dsimp only
  rw [ActualRegularClockBlock.lintegral_actualRegular_eq_consumed_clockBlock
    schedule hpath presentations selection epsilon hQ]
  apply lintegral_congr
  intro bottom
  have htest : Measurable (fun history : Definition73GrowingHistoryPrefix d M M.atomCount =>
      Q ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history))) :=
    hQ.comp ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable.comp
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable)
  simpa only [clockBlockObservable] using
    lintegral_reduced_clockBlock_eq_compressed schedule hpath presentations
      selection epsilon M.atomCount le_rfl bottom htest

/-- The exact original raw boundary fiber at EVERY bottom input also
retains the full decoded-history-dependent clock block and both charts.
This is not a pointwise original fixed-top disintegration claim. -/
theorem lintegral_actualRawBoundary_eq_compressed_clockBlock
    (selection : Finset M.Atom) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let selected := actualSelectedOverlapIndices schedule hpath presentations selection
    (∫⁻ state, Q state
      ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom) =
      ∫⁻ compressed, ∫⁻ clocks,
        Q ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
            (restoreClocks (selectedBefore selected M.atomCount le_rfl) clocks
              (decodeCompressedPrefix schedule hpath presentations selection
                M.atomCount le_rfl compressed))))
        ∂clockBlockKernel schedule hpath presentations selected epsilon M.atomCount le_rfl
          (decodeCompressedPrefix schedule hpath presentations selection M.atomCount le_rfl compressed)
        ∂compressedPrefixKernel (d := d) schedule hpath presentations selection epsilon
          M.atomCount le_rfl bottom := by
  dsimp only
  have hreader :=
    (definition73AtomOutputHistoryMeasurableEquiv (d := d) hpath presentations).symm.measurable.comp
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable
  have hmap := congrArg
    (fun kernel : Kernel (Definition73BottomEndPhaseConfiguration d M)
      (Definition73AllEdgeRealAssociatedVariables d M) => kernel bottom)
    (schedule.definition73GrowingHistoryPrefixKernel_terminal_map_state
      hpath presentations epsilon)
  rw [Kernel.map_apply _ hreader] at hmap
  rw [← hmap, lintegral_map hQ hreader]
  have htest : Measurable (fun history : Definition73GrowingHistoryPrefix d M M.atomCount =>
      Q ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history))) :=
    hQ.comp hreader
  refine (ClockBlockPrefixReconstruction.lintegral_actualPrefix_eq_consumed_clockBlock
    schedule hpath presentations selection epsilon M.atomCount le_rfl bottom htest).trans ?_
  simpa only [clockBlockObservable] using
    lintegral_reduced_clockBlock_eq_compressed schedule hpath presentations
      selection epsilon M.atomCount le_rfl bottom htest

end

end Boltzmann.Molecule.ActualRegularCompressedClockBlock
