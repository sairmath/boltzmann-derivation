module

public import Boltzmann.Molecule.Definition814TerminalFixedSourceReconstruction

/-!
# Pointwise retained-history recovery after actual spectator reconstruction

Restricting an extended history recovers EVERY target history. This direction
needs no spectator-support condition: the literal line embedding retains all
target coordinates, and both operations leave every event and signed clock
unchanged. The source top used for omitted lines is arbitrary.

For the actual terminal singleton all-C cut, the independently established
fixed-output count equality merely transports the same event indices in each
direction. Thus actual fixed-history restriction is a pointwise left inverse
to actual fixed-history extension, not only an almost-everywhere inverse.
No measure identity, positivity, fullness or fixed-end classification is
assumed or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFixedHistoryInverse

open Classical
open LiveLineRestriction BackwardPrefixRestriction BackwardSpectatorReconstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFixedLineEmbedding
open TerminalFixedBackwardKernel TerminalFixedSourceReconstruction

noncomputable section

/-- Every target history is recovered pointwise, for every supplied source
top; no support condition is needed in this direction of the inverse. -/
theorem historyRestrict_historyExtend
    {M N : RawIncidence} {d : ℕ} (embedding : N.Line ↪ M.Line)
    (sourcePath : M.LinePathWellFormed) (targetPath : N.LinePathWellFormed)
    (count : ℕ) (top : Definition73LinePhaseConfiguration d M)
    (history : Definition73GrowingHistoryPrefix d N count) :
    historyRestrict embedding sourcePath targetPath count
      (historyExtend embedding sourcePath targetPath count top history) = history := by
  apply Prod.ext
  · change (definition73BottomEndToLinePhaseMeasurableEquiv targetPath.lineEnds d).symm
      (lineRestrict embedding
        (definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d
          ((definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d).symm
            (lineExtend embedding top
              (definition73BottomEndToLinePhaseMeasurableEquiv targetPath.lineEnds d
                history.1))))) = history.1
    rw [(definition73BottomEndToLinePhaseMeasurableEquiv sourcePath.lineEnds d).apply_symm_apply,
      lineRestrict_lineExtend,
      (definition73BottomEndToLinePhaseMeasurableEquiv targetPath.lineEnds d).symm_apply_apply]
  · rfl

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

/-- The actual fixed-output full history is recovered pointwise after
extension to the original strict prefix. Equal-count casts change no event,
clock or numerical index, including the zero-length prefix. -/
theorem terminalFixedHistoryRestrict_extend
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (history : Definition73GrowingHistoryPrefix d (Fixed) (Fixed).atomCount) :
    terminalFixedHistoryRestrict data wellFormed schedule last hlast allC
      (terminalFixedHistoryExtend data wellFormed schedule last hlast allC top history) =
        history := by
  unfold terminalFixedHistoryRestrict terminalFixedHistoryExtend
  rw [historyRestrict_historyExtend]
  apply Prod.ext
  · rfl
  · funext position
    rfl

end
end Boltzmann.Molecule.TerminalFixedHistoryInverse
