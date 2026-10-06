module

public import Boltzmann.Molecule.Definition73TerminalRawChartIntegration
public import Boltzmann.Molecule.Definition73TerminalOriginalPhaseReadback

/-!
# Actual terminal append readback at all original coordinates

The existing terminal raw chart reads its last ordered outgoing pair and
signed clock from the literal appended output. Its incoming pair reads the
actual live configuration of the SAME preceding history. Every original
bottom, including empty-line spectators, remains the preceding bottom.

These are pointwise coordinate identities for arbitrary histories, not
contact-support assertions or assumptions about a cut-source measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalRawAppendReadback

open Classical
open TerminalFixedTopRawSurface TerminalRawChartIntegration
open TerminalOriginalPhaseReadback

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
  (last : index.val + 1 = M.atomCount)

/-- Every original bottom phase is kept, with no omitted spectator block. -/
theorem terminalRawChart_append_bottom
    (past : Definition73GrowingHistoryPrefix d M index.val)
    (output : Definition73LocalPhaseTimeOutput d) :
    definition73BottomEndPhaseRestriction
      (terminalRawChart schedule hpath presentations index last
        (definition73GrowingHistoryAppend index.val (past, output))).1 = past.1 :=
  congrArg Prod.fst (terminalRawChart_coordinates schedule hpath presentations index last
    (definition73GrowingHistoryAppend index.val (past, output)))

/-- The complete ordered outgoing pair and signed clock at the last
actual atom are precisely the appended values. -/
theorem terminalRawChart_append_output
    (past : Definition73GrowingHistoryPrefix d M index.val)
    (output : Definition73LocalPhaseTimeOutput d) :
    let state := terminalRawChart schedule hpath presentations index last
      (definition73GrowingHistoryAppend index.val (past, output))
    ((presentations (schedule.atomAt index)).outgoingPhasePair state.1,
      state.2 (schedule.atomAt index)) = output := by
  have coordinates := terminalRawChart_coordinates schedule hpath presentations index last
    (definition73GrowingHistoryAppend index.val (past, output))
  have atLast := congrArg (fun full : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) => full.2 (schedule.atomAt index)) coordinates
  have sameIndex : Fin.cast last.symm (schedule.indexOf (schedule.atomAt index)) =
      Fin.last index.val := by
    apply Fin.ext
    change (schedule.indexOf (schedule.atomAt index)).val = index.val
    exact congrArg Fin.val (schedule.indexOf_atomAt index)
  dsimp only at atLast
  rw [sameIndex] at atLast
  simpa only [definition73AtomOutputHistoryMeasurableEquiv_apply,
    RawIncidence.Definition73AtomBranchPresentation.kernelOutputCoordinates,
    definition73GrowingHistoryAppend, Fin.snoc_last] using atLast

/-- The last incoming pair is the preceding actual live pair. No
compatibility, support, positivity or measure hypothesis is needed. -/
theorem terminalRawChart_append_incoming
    (past : Definition73GrowingHistoryPrefix d M index.val)
    (output : Definition73LocalPhaseTimeOutput d) :
    (presentations (schedule.atomAt index)).incomingPhasePair
      (terminalRawChart schedule hpath presentations index last
        (definition73GrowingHistoryAppend index.val (past, output))).1 =
      let live := schedule.definition73GrowingLivePhaseReader hpath presentations index.val
        (Nat.le_of_lt index.isLt) past
      (live (M.lineOfEdge (M.portEdge (presentations (schedule.atomAt index)).bottomFirst)),
        live (M.lineOfEdge (M.portEdge (presentations (schedule.atomAt index)).bottomSecond))) := by
  let next := definition73GrowingHistoryAppend index.val (past, output)
  let full : Definition73GrowingHistoryPrefix d M M.atomCount :=
    (next.1, fun position => next.2 (Fin.cast last.symm position))
  have truncation : definition73GrowingHistoryTruncation (Nat.le_of_lt index.isLt) full = past := by
    apply Prod.ext
    · rfl
    · funext earlier
      change Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d)
        past.2 output earlier.castSucc = past.2 earlier
      exact Fin.snoc_castSucc (α := fun _ => Definition73LocalPhaseTimeOutput d)
        output past.2 earlier
  rw [terminalRawChart_eq_explicit_count_transport]
  change (presentations (schedule.atomAt index)).incomingPhasePair
    (terminalOriginalState schedule hpath presentations full).1 = _
  rw [terminalOriginalState_incoming, truncation]
  exact schedule.definition73CausalHistoryIncomingPhasePair_eq_growingLive
    hpath presentations index past

end

end Boltzmann.Molecule.TerminalRawAppendReadback
