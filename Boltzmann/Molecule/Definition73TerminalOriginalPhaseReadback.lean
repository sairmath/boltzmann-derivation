module

public import Boltzmann.Molecule.Definition73GrowingRegularIntegral
public import Boltzmann.Molecule.Definition73GrowingHistoryTruncation
public import Boltzmann.Molecule.Definition73SelectedClockRestoration

/-!
# Original phase readback through the existing terminal history charts

An arbitrary complete growing history is read through the two EXISTING
inverse coordinate charts. The outgoing pair at an original schedule slot
is exactly its stored ordered pair. The incoming pair is the actual causal
reader on the literal earlier truncation of that SAME history.

Restoring arbitrary signed clocks preserves the entire original edge-phase
function, while the original atom times remain the supplied history times.
These are unconditional coordinate identities: no compressed law, contact,
source measure, fullness, positive dimension, or copy equation is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalOriginalPhaseReadback

open Classical MeasureTheory SelectedClockRestoration

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)

/-- Merely name the composition of the two existing inverse charts; no
second edge-address decoder or independently chosen state is introduced. -/
def terminalOriginalState (history : Definition73GrowingHistoryPrefix d M M.atomCount) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
    (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history)

/-- The entire ordered outgoing pair at the SAME original schedule index. -/
theorem terminalOriginalState_outgoing (index : Fin M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount) :
    (presentations (schedule.atomAt index)).outgoingPhasePair
        (terminalOriginalState schedule hpath presentations history).1 =
      (history.2 index).1 := by
  have coordinates := definition73AtomOutputHistoryMeasurableEquiv_symm_coordinates
    hpath presentations (schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history)
  have pair := congrArg
    (fun full : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) =>
      (full.2 (schedule.atomAt index)).1) coordinates
  change (presentations (schedule.atomAt index)).outgoingPhasePair
      (terminalOriginalState schedule hpath presentations history).1 =
    ((schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history).2
      (schedule.atomAt index)).1 at pair
  simpa only [schedule.definition73GrowingHistoryTerminalMeasurableEquiv_symm_apply,
    schedule.indexOf_atomAt] using pair

/-- Incoming phases are read from literal prior shared coordinates; no
new independent input or default future completion occurs. -/
theorem terminalOriginalState_incoming (index : Fin M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount) :
    (presentations (schedule.atomAt index)).incomingPhasePair
        (terminalOriginalState schedule hpath presentations history).1 =
      schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
        (definition73GrowingHistoryPhaseProjection index.val
          (definition73GrowingHistoryTruncation (Nat.le_of_lt index.isLt) history)) := by
  unfold terminalOriginalState
  rw [schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix]
  apply congrArg (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index)
  apply Prod.ext
  · rfl
  · funext position
    change (history.2 (schedule.indexOf (schedule.atomAt
        ⟨position.val, Nat.lt_trans position.isLt index.isLt⟩))).1 =
      (history.2 ⟨position.val, Nat.lt_of_lt_of_le position.isLt
        (Nat.le_of_lt index.isLt)⟩).1
    rw [schedule.indexOf_atomAt]

/-- Arbitrary clock replacement leaves ALL original edge phases intact,
not only the consumed coordinates. No equality of complete states is claimed. -/
theorem terminalOriginalState_restoreClocks_phases
    (clockSelection : Finset (Fin M.atomCount)) (clocks : clockSelection → ℝ)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount) :
    (terminalOriginalState schedule hpath presentations
      (restoreClocks clockSelection clocks history)).1 =
      (terminalOriginalState schedule hpath presentations history).1 := rfl

/-- Original times are read at their original atom index, without a sign
change or replacing them by a reference clock during coordinate recovery. -/
theorem terminalOriginalState_time
    (history : Definition73GrowingHistoryPrefix d M M.atomCount) (atom : M.Atom) :
    (terminalOriginalState schedule hpath presentations history).2 atom =
      (history.2 (schedule.indexOf atom)).2 := rfl

end

end Boltzmann.Molecule.TerminalOriginalPhaseReadback
