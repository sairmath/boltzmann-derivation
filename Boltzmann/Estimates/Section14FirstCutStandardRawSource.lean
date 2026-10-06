module

public import Boltzmann.Estimates.Section14FirstCutBackwardSource
public import Boltzmann.Molecule.Definition73RegularJointBackwardAssembly

/-!
# The selected-step standard tuple in the genuine remainder raw source

The actual selected free state supplies the SAME copied tuple before
any test. Its proved pending pins instantiate the full-history source
exchange, and the native remainder terminal chart reconstructs the whole
raw state. The target is the existing backwardRegularStateKernel, not a
kernel defined by transport. This feeds the original-root physical14.28
cut comparison; recovering its full physical Q remains a separate step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutStandardRawSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFixedLineEmbedding
open Section14FirstCutHistoryCoordinates Section14FirstCutCollisionLive
open Section14FirstCutInitialPins Section14FirstCutBackwardSource
open RegularJointBackwardAssembly

noncomputable section

variable {d : ℕ}
variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "fixedP" => terminalFixedPresentations data wf schedule last

/-- Literal remainder native terminal chart after H(phi), chosen before
any source or test; every original ordered pair and clock survives H. -/
def firstCutRawState
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (pair : Definition73FixedPhaseConfiguration d (Fixed) ×
      Definition73GrowingHistoryPrefix d data.incidence (Fixed).atomCount) :
    Definition73AllEdgeRealAssociatedVariables d (Fixed) :=
  terminalStateMeasurableEquiv fixedSchedule fixedPath (fixedP presentations)
    (firstCutHistory data wf schedule last (Fixed).atomCount pair)

/-- Joint measurable reader, including the supplied copied tuple. -/
theorem measurable_firstCutRawState
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    Measurable (firstCutRawState (d := d) data wf schedule last presentations) :=
  (terminalStateMeasurableEquiv fixedSchedule fixedPath (fixedP presentations)).measurable.comp
    (measurable_firstCutHistory data wf schedule last (Fixed).atomCount)

include hlast fixedAreTop selectedC

/-- The actual standard copied tuple from EACH selected-step output sends
the original entire preceding history to the genuine remainder raw law. -/
theorem first_cut_standard_remainder_raw_source
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence) :
    let fixed := firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step
    let sourceBound : (Fixed).atomCount ≤ data.incidence.atomCount := by
      have size := terminalFixed_atomCount data wf schedule last hlast
      have _bound := last.isLt
      omega
    (BackwardPrefixJoint.backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon
      (Fixed).atomCount sourceBound step.2).map
        (fun history => firstCutRawState data wf schedule last presentations (fixed, history)) =
      backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon
        (firstCutLive data wf schedule last fixed step.2) := by
  dsimp only
  let fixed := firstCutStandardFixed data wf schedule last hlast presentations originalFixed top step
  have sourceBound : (Fixed).atomCount ≤ data.incidence.atomCount := by
    have size := terminalFixed_atomCount data wf schedule last hlast
    have _bound := last.isLt
    omega
  have pins := first_cut_standard_pending_pins data wf schedule last hlast fixedAreTop
    presentations originalFixed top step (Fixed).atomCount
  have source := first_cut_backward_prefix_source data wf schedule last hlast fixedAreTop selectedC
    presentations epsilon (Fixed).atomCount sourceBound le_rfl fixed step.2 pins
  have hhistory : Measurable (fun history : Definition73GrowingHistoryPrefix d data.incidence (Fixed).atomCount =>
      firstCutHistory data wf schedule last (Fixed).atomCount (fixed, history)) :=
    (measurable_firstCutHistory data wf schedule last (Fixed).atomCount).comp
      (measurable_const.prodMk measurable_id)
  rw [backwardRegularStateKernel_apply, ← source]
  rw [Measure.map_map (terminalStateMeasurableEquiv fixedSchedule fixedPath (fixedP presentations)).measurable hhistory]
  rfl

end
end Boltzmann.Molecule.Section14FirstCutStandardRawSource
