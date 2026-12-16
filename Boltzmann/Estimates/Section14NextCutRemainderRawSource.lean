module

public import Boltzmann.Estimates.Section14NextCutInitialPins
public import Boltzmann.Estimates.Section14FirstCutStandardRawSource

/-!
# The next actual ALL-fixed remainder consumes its full backward raw source

At EACH concrete first-R ALL-fixed native input, the SAME selected-C draw
chooses the next standard copied tuple. Its complete pending pins are
derived in1228; inherited C avoidance comes from the first actual cut.
The full H(phi,k) prefix exchange preserves every preceding ordered pair
and signed clock. Its native terminal chart then gives the independently
constructed next backwardRegularStateKernel. This is the actual raw
source needed before recovering the original physical14.28 observable.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutRemainderRawSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFixedLineEmbedding
open Section14FirstCutAllFixedSource Section14FirstCutFrozenLines
open Section14FirstCutInitialPins Section14FirstCutHistoryCoordinates Section14FirstCutCollisionLive
open Section14FirstCutBackwardSource Section14FirstCutStandardRawSource Section14NextCutInitialPins
open BackwardPrefixSuccessor BackwardPrefixJoint RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The complete original preceding history maps to the actual next
remainder raw law under the SAME selected-C source. Both geometric and
pending-pin inputs are proved for this concrete source before any test. -/
theorem ae_next_cut_standard_remainder_raw_source
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextSchedule : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.Definition73AtomLinearization)
    (nextLast : Fin (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 =
      (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomCount)
    (presentations : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.Definition73AtomBranchPresentationFamily)
    (selectedC : (generalCutOutputData data wf {schedule.atomAt last} false).incidence.atomKind
      (nextSchedule.atomAt nextLast) = .C)
    (epsilon : ℝ)
    (fixed : Definition73FixedPhaseConfiguration d
      (generalCutOutputData data wf {schedule.atomAt last} false).incidence)
    (other : Section14FirstCutComplementVolume.OtherPhase data wf schedule last d) :
    let source := generalCutOutputData data wf {schedule.atomAt last} false
    let sourceWf := generalCutOutputData_wellFormed data wf {schedule.atomAt last} false
    let target := generalCutOutputData source sourceWf {nextSchedule.atomAt nextLast} false
    let targetWf := generalCutOutputData_wellFormed source sourceWf {nextSchedule.atomAt nextLast} false
    let targetSchedule := terminalOutputSchedule source sourceWf nextSchedule nextLast false
    let targetP := terminalFixedPresentations source sourceWf nextSchedule nextLast presentations
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)
    let copied := fun step => firstCutStandardFixed source sourceWf nextSchedule nextLast nextTerminal
      presentations fixed top step
    let sourceBound : target.incidence.atomCount ≤ source.incidence.atomCount := by
      have size := terminalFixed_atomCount source sourceWf nextSchedule nextLast nextTerminal
      have bound := nextLast.isLt
      change target.incidence.atomCount = nextLast.val at size
      change nextLast.val < source.incidence.atomCount at bound
      omega
    ∀ᵐ step ∂actualReverseLiveKernel nextSchedule sourceWf.linePathWellFormed presentations nextLast epsilon top,
      (backwardPrefixKernel nextSchedule sourceWf.linePathWellFormed presentations epsilon
        target.incidence.atomCount sourceBound step.2).map
          (fun history => firstCutRawState source sourceWf nextSchedule nextLast presentations
            (copied step, history)) =
        backwardRegularStateKernel targetSchedule targetWf.linePathWellFormed targetP epsilon
          (firstCutLive source sourceWf nextSchedule nextLast (copied step) step.2) := by
  dsimp only
  filter_upwards [ae_next_cut_standard_pending_pins data wf schedule last hlast fixedAreTop
    nextSchedule nextLast nextTerminal presentations selectedC epsilon fixed other] with step pins
  let source := generalCutOutputData data wf {schedule.atomAt last} false
  let sourceWf := generalCutOutputData_wellFormed data wf {schedule.atomAt last} false
  let target := generalCutOutputData source sourceWf {nextSchedule.atomAt nextLast} false
  let targetWf := generalCutOutputData_wellFormed source sourceWf {nextSchedule.atomAt nextLast} false
  let targetSchedule := terminalOutputSchedule source sourceWf nextSchedule nextLast false
  let targetP := terminalFixedPresentations source sourceWf nextSchedule nextLast presentations
  let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)
  let copied := firstCutStandardFixed source sourceWf nextSchedule nextLast nextTerminal presentations fixed top step
  have sourceBound : target.incidence.atomCount ≤ source.incidence.atomCount := by
    have size := terminalFixed_atomCount source sourceWf nextSchedule nextLast nextTerminal
    have bound := nextLast.isLt
    change target.incidence.atomCount = nextLast.val at size
    change nextLast.val < source.incidence.atomCount at bound
    omega
  have prefixLaw := first_cut_backward_prefix_source_of_inherited source sourceWf nextSchedule nextLast nextTerminal
    selectedC (actual_collision_port_avoids_fixed_bottom data wf schedule last hlast fixedAreTop)
    presentations epsilon target.incidence.atomCount sourceBound le_rfl copied step.2 (pins _)
  have hhistory : Measurable
      (fun history : Definition73GrowingHistoryPrefix d source.incidence target.incidence.atomCount =>
        firstCutHistory source sourceWf nextSchedule nextLast target.incidence.atomCount (copied, history)) :=
    (measurable_firstCutHistory source sourceWf nextSchedule nextLast target.incidence.atomCount).comp
      (measurable_const.prodMk measurable_id)
  rw [backwardRegularStateKernel_apply, ← prefixLaw]
  rw [Measure.map_map (terminalStateMeasurableEquiv targetSchedule targetWf.linePathWellFormed targetP).measurable
    hhistory]
  rfl

end
end Boltzmann.Molecule.Section14NextCutRemainderRawSource
