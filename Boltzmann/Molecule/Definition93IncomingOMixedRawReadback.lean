module

public import Boltzmann.Molecule.Definition93IncomingOMixedActualPairReadback
public import Boltzmann.Molecule.Definition73BackwardPrefixReadback
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback

/-!
# Exact original raw readback of the incoming mixed two-contact decoder



Locked arXiv:2408.07818v3, Definition 7.3 and Proposition 9.3(1),
printed pages 64--65 and complete printed pages 78--79.

The decoder is the complete terminal history in the native incoming
mixed pair-source formula: its supplied original top phases are
F.top0, F.top1, G.top1, and the bond is F.bottom(slot)=G.top0.
The recovered G top pair is (bottomF[slot],z7), at the same original
shared line. Both original incoming pairs, outgoing pairs and signed
clocks are read pointwise from this exact decoder.

The intended fixed boundary F.top0/G.bottom1 is not retagged. This
coordinate result needs no fixed shape or atom kind and does not identify
G.bottom1 with G.top1 on arbitrary proposed histories. The latter needs
actual O contact support in a later source consumer. No radius, dimension
positivity, contact, source law, alignment, L1 or AE premise is added.
Both bond slots and arbitrary proposed backward pairs/clocks are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedRawReadback

open Classical
open IncomingOMixedTopChart IncomingOMixedActualPairReadback OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixReadback LiveLineJointReversal
open TerminalFixedTopRawSurface TerminalRawChartIntegration TerminalRawAppendReadback
open TerminalOriginalPhaseReadback

noncomputable section

private theorem two_step_raw_readback
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (two : M.atomCount = 2)
    (top : Definition73LinePhaseConfiguration d M)
    (lastTop bottomF bottomG : PhasePoint d × PhasePoint d) (timeF timeG : ℝ) :
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
      lastOwners.2 bottomF.2
    let bottom := Function.update (Function.update previous firstOwners.1 bottomG.1)
      firstOwners.2 bottomG.2
    let firstTop := actualTopOutputPair schedule presentations first previous
    let state := terminalRawChart schedule hpath presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0 (backwardZeroHistory hpath bottom, (firstTop, timeG)),
          (lastTop, timeF)))
    (presentations (schedule.atomAt first)).incomingPhasePair state.1 = bottomG ∧
      ((presentations (schedule.atomAt first)).outgoingPhasePair state.1,
        state.2 (schedule.atomAt first)) = (firstTop, timeG) ∧
      (presentations (schedule.atomAt last)).incomingPhasePair state.1 = bottomF ∧
      ((presentations (schedule.atomAt last)).outgoingPhasePair state.1,
        state.2 (schedule.atomAt last)) = (lastTop, timeF) := by
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
    lastOwners.2 bottomF.2
  let bottom := Function.update (Function.update previous firstOwners.1 bottomG.1)
    firstOwners.2 bottomG.2
  let firstTop := actualTopOutputPair schedule presentations first previous
  let zero := backwardZeroHistory hpath bottom
  let past := definition73GrowingHistoryAppend 0 (zero, (firstTop, timeG))
  let next := definition73GrowingHistoryAppend 1 (past, (lastTop, timeF))
  let state := terminalRawChart schedule hpath presentations last two.symm next
  let full : Definition73GrowingHistoryPrefix d M M.atomCount :=
    (next.1, fun index => next.2 (Fin.cast two index))
  have stateRead : state = terminalOriginalState schedule hpath presentations full :=
    terminalRawChart_eq_explicit_count_transport schedule hpath presentations last two.symm next
  have zeroTruncation : definition73GrowingHistoryTruncation (Nat.le_of_lt first.isLt) full =
      zero := by
    apply Prod.ext
    · rfl
    · funext index
      exact Fin.elim0 index
  have incomingFirst := terminalOriginalState_incoming schedule hpath presentations first full
  rw [zeroTruncation, schedule.definition73CausalHistoryIncomingPhasePair_eq_growingLive]
    at incomingFirst
  change (presentations (schedule.atomAt first)).incomingPhasePair
      (terminalOriginalState schedule hpath presentations full).1 =
    (schedule.definition73GrowingLivePhaseReader hpath presentations 0 (by omega)
        (backwardZeroHistory hpath bottom) firstOwners.1,
      schedule.definition73GrowingLivePhaseReader hpath presentations 0 (by omega)
        (backwardZeroHistory hpath bottom) firstOwners.2) at incomingFirst
  rw [actualZeroLive_backwardZeroHistory] at incomingFirst
  have inputFirst : (presentations (schedule.atomAt first)).incomingPhasePair state.1 = bottomG := by
    rw [stateRead]
    exact incomingFirst.trans (update_pair firstOwners.1 firstOwners.2
      (actualBottomOwnerPair_distinct schedule hpath presentations first) previous bottomG)
  have outputFirst := congrArg
    (fun coordinates : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) => coordinates.2 (schedule.atomAt first))
    (terminalRawChart_coordinates schedule hpath presentations last two.symm next)
  change ((presentations (schedule.atomAt first)).outgoingPhasePair state.1,
      state.2 (schedule.atomAt first)) =
    next.2 (Fin.cast two (schedule.indexOf (schedule.atomAt first))) at outputFirst
  have firstCast : Fin.cast two first = (0 : Fin 2) := by
    apply Fin.ext
    rfl
  rw [schedule.indexOf_atomAt, firstCast] at outputFirst
  have firstOutput : ((presentations (schedule.atomAt first)).outgoingPhasePair state.1,
      state.2 (schedule.atomAt first)) = (firstTop, timeG) := by
    simpa only [next, past, definition73GrowingHistoryAppend, Fin.snoc_apply_zero, Fin.snoc_zero]
      using outputFirst
  have pastLive : schedule.definition73GrowingLivePhaseReader hpath presentations 1
      (by omega) past = previous := by
    have step := schedule.definition73GrowingLivePhaseReader_append hpath presentations first
      zero (firstTop, timeG)
    change schedule.definition73GrowingLivePhaseReader hpath presentations 1 (by omega) past =
      restoreOwnerPair firstOwners.1 firstOwners.2 previous
        (schedule.definition73GrowingLivePhaseReader hpath presentations 0 (by omega)
          (backwardZeroHistory hpath bottom)) at step
    rw [actualZeroLive_backwardZeroHistory] at step
    exact step.trans (restoreOwnerPair_of_update firstOwners.1 firstOwners.2 previous bottomG)
  have incomingLast := terminalRawChart_append_incoming schedule hpath presentations last
    two.symm past (lastTop, timeF)
  change (presentations (schedule.atomAt last)).incomingPhasePair state.1 =
    actualTopOutputPair schedule presentations last
      (schedule.definition73GrowingLivePhaseReader hpath presentations 1 (by omega) past)
      at incomingLast
  rw [pastLive] at incomingLast
  have inputLast : (presentations (schedule.atomAt last)).incomingPhasePair state.1 = bottomF :=
    incomingLast.trans (update_pair lastOwners.1 lastOwners.2
      (actualBottomOwnerPair_distinct schedule hpath presentations last) top bottomF)
  exact ⟨inputFirst, firstOutput, inputLast,
    terminalRawChart_append_output schedule hpath presentations last two.symm past (lastTop, timeF)⟩

/-- The exact native incoming mixed decoder recovers all four original
ordered phase pairs and both signed clocks for either literal bond slot. -/
theorem terminalRawChart_two_contact_readbacks
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (phases : PhasePoint d × (PhasePoint d × PhasePoint d))
    (bottomF bottomG : PhasePoint d × PhasePoint d) (timeF timeG : ℝ) :
    let hp := wellFormed.linePathWellFormed
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let top := (originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d).symm phases
    let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
      lastOwners.2 bottomF.2
    let state := terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp
            (Function.update (Function.update previous firstOwners.1 bottomG.1)
              firstOwners.2 bottomG.2),
            ((definition73PhasePairAtSlot bottomF slot, phases.2.2), timeG)),
          ((phases.1, phases.2.1), timeF)))
    (presentations F).incomingPhasePair state.1 = bottomF ∧
      (presentations F).outgoingPhasePair state.1 = (phases.1, phases.2.1) ∧
      state.2 F = timeF ∧
      (presentations G).incomingPhasePair state.1 = bottomG ∧
      (presentations G).outgoingPhasePair state.1 =
        (definition73PhasePairAtSlot bottomF slot, phases.2.2) ∧
      state.2 G = timeG := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let top := (originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d).symm phases
  let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
    lastOwners.2 bottomF.2
  let state := terminalRawChart schedule hp presentations last two.symm
    (definition73GrowingHistoryAppend 1
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hp
          (Function.update (Function.update previous firstOwners.1 bottomG.1)
            firstOwners.2 bottomG.2),
          ((definition73PhasePairAtSlot bottomF slot, phases.2.2), timeG)),
        ((phases.1, phases.2.1), timeF)))
  have pairReads := schedule_and_actual_pair_readbacks data wellFormed F G different exhaustive
    presentations slot bond bondForm uniqueBond firstBond secondBond noEmpty schedule phases
  have firstAtom : schedule.atomAt first = G := pairReads.1
  have lastAtom : schedule.atomAt last = F := pairReads.2.1
  have firstRead : actualTopOutputPair schedule presentations first previous =
      (definition73PhasePairAtSlot bottomF slot, phases.2.2) := pairReads.2.2.2 bottomF
  have reads :
      (presentations G).incomingPhasePair state.1 = bottomG ∧
        ((presentations G).outgoingPhasePair state.1, state.2 G) =
          ((definition73PhasePairAtSlot bottomF slot, phases.2.2), timeG) ∧
        (presentations F).incomingPhasePair state.1 = bottomF ∧
        ((presentations F).outgoingPhasePair state.1, state.2 F) =
          ((phases.1, phases.2.1), timeF) := by
    have result := two_step_raw_readback schedule hp presentations two top
      (phases.1, phases.2.1) bottomF bottomG timeF timeG
    dsimp only [first, last, previous, lastOwners, firstOwners] at firstRead firstAtom lastAtom
    have firstInputReader := congrArg
      (fun atom => (presentations atom).incomingPhasePair (d := d)) firstAtom
    have firstOutputReader := congrArg
      (fun atom => (presentations atom).outgoingPhasePair (d := d)) firstAtom
    have lastInputReader := congrArg
      (fun atom => (presentations atom).incomingPhasePair (d := d)) lastAtom
    have lastOutputReader := congrArg
      (fun atom => (presentations atom).outgoingPhasePair (d := d)) lastAtom
    simpa only [firstInputReader, firstOutputReader, lastInputReader, lastOutputReader,
      firstAtom, lastAtom, firstRead] using result
  exact ⟨reads.2.2.1, congrArg Prod.fst reads.2.2.2, congrArg Prod.snd reads.2.2.2,
    reads.1, congrArg Prod.fst reads.2.1, congrArg Prod.snd reads.2.1⟩

end

end Boltzmann.Molecule.IncomingOMixedRawReadback
