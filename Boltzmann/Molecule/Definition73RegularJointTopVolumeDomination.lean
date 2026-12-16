module

public import Boltzmann.Molecule.Definition73TerminalGrowingLiveTopPhase
public import Boltzmann.Molecule.Definition73GrowingLiveVolumeDomination
public import Boltzmann.Molecule.Definition73ScheduledJointPrefixDomination

/-!
# Actual regular-joint top phases are dominated by ordinary line volume

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5 and 7.3,
Remark 7.4(1) and Proposition 7.5, printed pages 26--27 and 64--67.
The actual terminal growing-live reader is the original top-end phase
tuple, not an independently aligned phase copy. Reading the actual full
joint law through its complete prefix and then through this terminal
reader therefore bounds its top-phase image by ordinary phase volume on
ALL original particle lines.

The actual future-prefix domination and the independently proved stopped
live-volume bound supply both measure inequalities. The two finite
enumerations of the SAME original bottom carrier are explicitly identified
in ordinary product volume. No input domination, independence, restored
future mass, probability normalization or replacement measure is assumed.

Restriction to ANY original state event can only decrease this image
measure. No measurability of that event is needed for the inequality.
Every original line and empty end remains. These are virtual top phases:
an actual trajectory's value at a terminal collision is incoming, so no
physical endpoint identity is inferred here without its separate strict
endpoint-exclusion proof. No prescribed dynamics or Proposition 7.5 is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

/-- The top-phase image of the actual regular joint measure restricted to
ANY original event is below ordinary volume on all original particle lines.
The terminal reader and both input measure bounds are derived. -/
theorem definition73ScheduledRegularJointMeasure_restrict_map_top_le_volume
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (event : Set (Definition73AllEdgeRealAssociatedVariables d M)) :
    ((schedule.definition73ScheduledRegularJointMeasure (d := d)
      presentations epsilon).restrict event).map
        (fun state line ↦ state.1 (hpath.lineEnds.topEndOf line).1) ≤
      (volume : Measure (Definition73LinePhaseConfiguration d M)) := by
  let prefixRead := schedule.definition73GrowingHistoryPrefixProjection
    (Nat.le_refl M.atomCount) ∘ definition73AtomOutputHistoryMeasurableEquiv
      (d := d) hpath presentations
  let liveRead := schedule.definition73GrowingLivePhaseReader
    (d := d) hpath presentations M.atomCount (Nat.le_refl M.atomCount)
  have prefixMeasurable : Measurable prefixRead :=
    (schedule.measurable_definition73GrowingHistoryPrefixProjection
      (Nat.le_refl M.atomCount)).comp
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable
  have liveMeasurable : Measurable liveRead :=
    schedule.measurable_definition73GrowingLivePhaseReader
      hpath presentations M.atomCount (Nat.le_refl M.atomCount)
  have topMeasurable : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
        fun line ↦ state.1 (hpath.lineEnds.topEndOf line).1) := by
    fun_prop
  have composition : liveRead ∘ prefixRead =
      fun state line ↦ state.1 (hpath.lineEnds.topEndOf line).1 := by
    funext state
    exact schedule.definition73GrowingLivePhaseReader_terminal_of_state
      hpath presentations state
  have bottomVolume :
      (letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd
       (volume : Measure (Definition73BottomEndPhaseConfiguration d M))) =
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    have same : Fintype.ofFinite M.BottomEnd =
        Subtype.fintype M.IsBottomEnd := Subsingleton.elim _ _
    exact congrArg (fun enumeration : Fintype M.BottomEnd ↦
      (show Measure (Definition73BottomEndPhaseConfiguration d M) from
      @volume (Definition73BottomEndPhaseConfiguration d M)
        (@MeasureSpace.pi M.BottomEnd enumeration (fun _ ↦ PhasePoint d)
          (fun _ ↦ inferInstance)))) same
  have prefixBound := schedule.definition73ScheduledRegularJointMeasure_map_prefix_le
    (d := d) hpath presentations epsilon (Nat.le_refl M.atomCount)
  rw [bottomVolume] at prefixBound
  have terminalBound := Measure.map_mono prefixBound liveMeasurable
  rw [Measure.map_map liveMeasurable prefixMeasurable, composition] at terminalBound
  exact (Measure.map_mono Measure.restrict_le_self topMeasurable).trans
    (terminalBound.trans
      (schedule.definition73GrowingHistoryPrefixKernel_live_le_volume
        hpath presentations hd he M.atomCount (Nat.le_refl M.atomCount)))

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
