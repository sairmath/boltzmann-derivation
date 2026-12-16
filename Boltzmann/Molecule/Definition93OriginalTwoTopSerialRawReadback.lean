module

public import Boltzmann.Molecule.Definition93OriginalTwoTopSerialActualPairSource
public import Boltzmann.Molecule.Definition73BackwardPrefixReadback
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback

/-!
# Original raw coordinates of the serial-bond two-fixed-top decoder

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: the literal coordinate prerequisite for (9.26)--(9.29).

The decoder is exactly the complete terminal history in the actual two-top
source: first restore G below the recovered F pair, then append F.
The bond is F.bottom0=G.top0; supplied fixed ends remain F.top0/G.top1.
Thus the dependent G top pair uses bottomF.1, not bottomF.2. Every
proposed pair and signed clock is allowed. The shared original line and the
untouched G fixed-top line supply the required intermediate live readback;
they are proved from the original geometry, not assumed as alignment.

The original F and G incoming pairs, outgoing pairs and clocks are read
pointwise. No atom kind, radius, positive dimension, contact, support,
integrability, almost-everywhere or source identity premise is added.
No global time reversal, fixed-flag change or analytic gain is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopSerialRawReadback

open Classical
open RetainedFixedTopDisintegration OriginalTwoTopComplementChart
open OriginalTwoTopFixedPairVolume OrientedTwoAtomSchedule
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

/-- The exact original two-fixed-top source decoder reads both ordered
phase pairs and both original signed clocks, for arbitrary proposed
backward outputs. Its dependent G top pair is derived internally. -/
theorem terminalRawChart_two_contact_readbacks
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (fixed : FixedTopPhase d data.incidence) (phase : PhasePoint d)
    (bottomF bottomG : PhasePoint d × PhasePoint d) (timeF timeG : ℝ) :
    let hp := wellFormed.linePathWellFormed
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let fixedF : FixedTopEdge data.incidence :=
      ⟨⟨(presentations F).topEdgeAtSlot 0,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
    let top := (topSplit hp).symm (fixed, fun _ => phase)
    let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
      lastOwners.2 bottomF.2
    let state := terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp
            (Function.update (Function.update previous firstOwners.1 bottomG.1)
              firstOwners.2 bottomG.2),
            ((bottomF.1, fixed fixedG), timeG)),
          ((fixed fixedF, phase), timeF)))
    (presentations F).incomingPhasePair state.1 = bottomF ∧
      (presentations F).outgoingPhasePair state.1 = (fixed fixedF, phase) ∧
      state.2 F = timeF ∧
      (presentations G).incomingPhasePair state.1 = bottomG ∧
      (presentations G).outgoingPhasePair state.1 = (bottomF.1, fixed fixedG) ∧
      state.2 G = timeG := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let fixedF : FixedTopEdge data.incidence :=
    ⟨⟨(presentations F).topEdgeAtSlot 0,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let top := (topSplit hp).symm (fixed, fun _ => phase)
  let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
    lastOwners.2 bottomF.2
  let state := terminalRawChart schedule hp presentations last two.symm
    (definition73GrowingHistoryAppend 1
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hp
          (Function.update (Function.update previous firstOwners.1 bottomG.1)
            firstOwners.2 bottomG.2),
          ((bottomF.1, fixed fixedG), timeG)),
        ((fixed fixedF, phase), timeF)))
  let complement := complementTopLineEquiv data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty
  let fixedLine := data.incidence.lineOfEdge ((presentations G).topEdgeAtSlot 1)
  have scheduleRead := OutgoingTwoAtomSchedule.schedule_indices_and_atoms
    hp schedule G F different.symm (fun original => (exhaustive original).symm)
    presentations 0 (secondBond.trans firstBond.symm)
  have firstAtom : schedule.atomAt first = G := scheduleRead.2.2.1
  have lastAtom : schedule.atomAt last = F := scheduleRead.2.2.2
  have split := (topSplit (d := d) hp).apply_symm_apply
    (fixed, (fun _ : ComplementTopLine hp => phase))
  rw [topSplit_apply] at split
  have fixedRead : top fixedLine = fixed fixedG :=
    congrFun (congrArg Prod.fst split) fixedG
  have ownerFirst : lastOwners.1 = data.incidence.lineOfEdge fixedF.val.val := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomFirst) = _
    rw [lastAtom]
    exact (presentations F).first_serial.2.2
  have ownerSecond : lastOwners.2 = (complement ()).val := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomSecond) = _
    rw [lastAtom]
    exact (presentations F).second_serial.2.2.trans
      (complementTopLineEquiv_val data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond fixed_shape noEmpty).symm
  have fixedLine_ne_first : fixedLine ≠ data.incidence.lineOfEdge fixedF.val.val := by
    intro equal
    have sameTop := congrArg hp.lineEnds.topEndOf equal
    change hp.lineEnds.topEndOf (data.incidence.lineOfEdge fixedG.val.val) =
      hp.lineEnds.topEndOf (data.incidence.lineOfEdge fixedF.val.val) at sameTop
    rw [hp.lineEnds.topEndOf_lineOfEdge fixedG.val,
      hp.lineEnds.topEndOf_lineOfEdge fixedF.val] at sameTop
    have same : (G, (1 : Fin 2)) = (F, (0 : Fin 2)) :=
      RawIncidence.definition73TopEdgeAtSlot_injective hp presentations
        (congrArg Subtype.val sameTop)
    exact different (congrArg Prod.fst same).symm
  have fixedLineFixed : (hp.lineEnds.topEndOf fixedLine).val ∈
      data.incidence.fixedEndEdges := by
    change (hp.lineEnds.topEndOf (data.incidence.lineOfEdge fixedG.val.val)).val ∈ _
    rw [hp.lineEnds.topEndOf_lineOfEdge fixedG.val]
    exact fixedG.property
  have fixedLine_ne_second : fixedLine ≠ (complement ()).val := by
    intro equal
    apply (complement ()).property
    rw [← equal]
    exact fixedLineFixed
  have sharedOwner : firstOwners.1 = lastOwners.1 := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt first)).bottomFirst) =
      data.incidence.lineOfEdge
        (data.incidence.portEdge (presentations (schedule.atomAt last)).bottomFirst)
    rw [firstAtom, lastAtom]
    exact (presentations G).first_serial.2.2.trans
      (congrArg data.incidence.lineOfEdge (secondBond.trans firstBond.symm))
  have remainingOwner : firstOwners.2 = fixedLine := by
    change data.incidence.lineOfEdge
      (data.incidence.portEdge (presentations (schedule.atomAt first)).bottomSecond) = fixedLine
    rw [firstAtom]
    exact (presentations G).second_serial.2.2
  have firstRead : actualTopOutputPair schedule presentations first previous =
      (bottomF.1, fixed fixedG) := by
    change (previous firstOwners.1, previous firstOwners.2) = _
    apply Prod.ext
    · rw [sharedOwner]
      have readFirst := congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1)
        (update_pair lastOwners.1 lastOwners.2
        (actualBottomOwnerPair_distinct schedule hp presentations last) top bottomF)
      exact readFirst
    · rw [remainingOwner]
      exact (update_spectator lastOwners.1 lastOwners.2 top bottomF fixedLine
        (by rw [ownerFirst]; exact fixedLine_ne_first)
        (by rw [ownerSecond]; exact fixedLine_ne_second)).trans fixedRead
  have reads :
      (presentations G).incomingPhasePair state.1 = bottomG ∧
        ((presentations G).outgoingPhasePair state.1, state.2 G) =
          ((bottomF.1, fixed fixedG), timeG) ∧
        (presentations F).incomingPhasePair state.1 = bottomF ∧
        ((presentations F).outgoingPhasePair state.1, state.2 F) =
          ((fixed fixedF, phase), timeF) := by
    have result := two_step_raw_readback schedule hp presentations two top
      (fixed fixedF, phase) bottomF bottomG timeF timeG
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

end Boltzmann.Molecule.OriginalTwoTopSerialRawReadback
