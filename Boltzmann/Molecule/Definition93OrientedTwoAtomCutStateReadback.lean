module

public import Boltzmann.Molecule.Definition93OrientedFirstReversePairReadback
public import Boltzmann.Molecule.Definition93OrientedTwoAtomCutCarriers
public import Boltzmann.Molecule.Definition73BackwardPrefixReadback
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback
public import Boltzmann.Molecule.Definition73SingleAtomRawStateExt
public import Boltzmann.Molecule.Definition91ActualFullOneAtomSource
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance
public import Boltzmann.Molecule.Definition814GeneralCutOutputKernelComposition

/-!
# Literal raw-state readback on the two actual oriented cut outputs

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: a pointwise original-coordinate prerequisite for
the j=2 cutting formula (9.26).

Decode the SAME two-step original history used in the retained-top source,
then apply the actual original cut reader and the actual joint component
reader. The two complete resulting raw states equal their own singleton
bottom seeds, in the genuine bottom-pair charts, followed by the existing
outgoing-pair/time updates. Incoming phases are derived from literal live
restoration, not imposed by contact support or an alignment hypothesis.

Both ordered pairs, both signed clocks and every output bottom coordinate
are retained. The explicit original no-empty geometry supplies the proved
actual two-bottom shapes; no empty component is silently deleted. There is
no C/O restriction, radius, positivity, almost-everywhere or measure premise.
No mixed-fixed source identity or full (9.26) is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedTwoAtomCutStateReadback

open Classical
open RetainedFixedTopDisintegration OrientedOriginalTopComplement OrientedTwoAtomSchedule
open OrientedTopAssemblyReadback OrientedFirstReversePairReadback OrientedTwoAtomCutCarriers
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixReadback LiveLineJointReversal
open TerminalFixedTopRawSurface TerminalRawChartIntegration TerminalRawAppendReadback
open TerminalOriginalPhaseReadback SingleAtomRawStateExt ActualFullOneAtomSource
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputKernelComposition

noncomputable section

private theorem singleton_eq_seed_update
    {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (atom : M.Atom) (onlyAtom : ∀ other : M.Atom, other = atom)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations atom).bottomEdgeAtSlot 0 ∨
        edge = (presentations atom).bottomEdgeAtSlot 1)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (incoming outgoing : PhasePoint d × PhasePoint d) (time : ℝ)
    (inputRead : (presentations atom).incomingPhasePair state.1 = incoming)
    (outputRead : (presentations atom).outgoingPhasePair state.1 = outgoing)
    (timeRead : state.2 atom = time) :
    state = (presentations atom).updateAllEdgePhaseTimeState
      (definition73BottomSeed
        ((bottomPairChart d hpath (presentations atom) bottom_shape).symm incoming))
      (outgoing, time) := by
  let presentation := presentations atom
  let seed := definition73BottomSeed
    ((bottomPairChart d hpath presentation bottom_shape).symm incoming)
  let target := presentation.updateAllEdgePhaseTimeState seed (outgoing, time)
  have targetIncoming : presentation.incomingPhasePair target.1 = incoming := by
    calc
      _ = presentation.incomingPhasePair seed.1 := by
        apply Prod.ext
        · exact presentation.updateOutgoingAllEdgePhase_apply_bottomEnd hpath seed.1 outgoing
            (presentation.bottomEdgeAtSlot 0) ((bottom_shape _).mpr (Or.inl rfl))
        · exact presentation.updateOutgoingAllEdgePhase_apply_bottomEnd hpath seed.1 outgoing
            (presentation.bottomEdgeAtSlot 1) ((bottom_shape _).mpr (Or.inr rfl))
      _ = _ := bottomPairChart_symm_incoming d hpath presentation bottom_shape incoming
  have inputEquality : presentation.incomingPhasePair state.1 =
      presentation.incomingPhasePair target.1 := inputRead.trans targetIncoming.symm
  apply rawState_eq_of_singleAtom hpath presentations atom onlyAtom state target inputEquality
  · exact outputRead.trans
      (presentation.updateAllEdgePhaseTimeState_outgoingPhasePair hpath seed (outgoing, time)).symm
  · exact timeRead.trans
      (presentation.updateAllEdgePhaseTimeState_time_self seed (outgoing, time)).symm
  · intro bottom _empty
    rcases (bottom_shape bottom.val).mp bottom.property with first | second
    · rw [first]
      exact congrArg Prod.fst inputEquality
    · rw [second]
      exact congrArg Prod.snd inputEquality

private theorem two_step_raw_readback
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (two : M.atomCount = 2)
    (top : Definition73LinePhaseConfiguration d M)
    (bottomF bottomG : PhasePoint d × PhasePoint d) (timeF timeG : ℝ) :
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
      lastOwners.2 bottomF.2
    let bottom := Function.update (Function.update previous firstOwners.1 bottomG.1)
      firstOwners.2 bottomG.2
    let firstTop := actualTopOutputPair schedule presentations first previous
    let lastTop := actualTopOutputPair schedule presentations last top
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
  let lastTop := actualTopOutputPair schedule presentations last top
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

/-- The actual joint cut reader of the original two-contact decoder is
exactly the pair of actual singleton bottom-seed/update states. This is a
complete raw-state identity at arbitrary phases and signed clocks, not an
equality restricted to a contact measure or an all-C set. -/
theorem generalCutJointOutputState_two_contact_decoder
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (fixed : FixedTopPhase d data.incidence)
    (topF bottomF bottomG : PhasePoint d × PhasePoint d) (timeF timeG : ℝ) :
    let hp := wellFormed.linePathWellFormed
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let chart := complementTopPairChart data wellFormed F G different exhaustive presentations
      0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty d
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).1⟩,
        ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).2⟩
    let top := (topSplit hp).symm (fixed, chart.symm topF)
    let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
      lastOwners.2 bottomF.2
    let state := terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp
            (Function.update (Function.update previous firstOwners.1 bottomG.1)
              firstOwners.2 bottomG.2),
            ((bottomF.2, fixed fixedG), timeG)),
          (topF, timeF)))
    let wholePresentations := generalCutOriginalBranchPresentationFamily hp
      wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm
      ⟨F, by simp⟩
    let fixedAtom := (generalCutOutputAtomEquiv data wellFormed {F} false).symm
      ⟨G, by simp [Ne.symm different]⟩
    let freeShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true
      freeAtom (freePresentations freeAtom)
    let fixedShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty false
      fixedAtom (fixedPresentations fixedAtom)
    generalCutJointOutputState data wellFormed {F}
        (generalCutOriginalState hp wellFormed.parentAcyclic {F} state) =
      ((freePresentations freeAtom).updateAllEdgePhaseTimeState
        (definition73BottomSeed
          ((bottomPairChart d
            (generalCutOutputData_wellFormed data wellFormed {F} true).linePathWellFormed
            (freePresentations freeAtom) freeShape).symm bottomF)) (topF, timeF),
        (fixedPresentations fixedAtom).updateAllEdgePhaseTimeState
          (definition73BottomSeed
            ((bottomPairChart d
              (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
              (fixedPresentations fixedAtom) fixedShape).symm bottomG))
          ((bottomF.2, fixed fixedG), timeG)) := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let chart := complementTopPairChart data wellFormed F G different exhaustive presentations
    0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty d
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).1⟩,
      ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).2⟩
  let top := (topSplit hp).symm (fixed, chart.symm topF)
  let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
    lastOwners.2 bottomF.2
  let state := terminalRawChart schedule hp presentations last two.symm
    (definition73GrowingHistoryAppend 1
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hp
          (Function.update (Function.update previous firstOwners.1 bottomG.1)
            firstOwners.2 bottomG.2),
          ((bottomF.2, fixed fixedG), timeG)),
        (topF, timeF)))
  let wholePresentations := generalCutOriginalBranchPresentationFamily hp
    wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm
    ⟨F, by simp⟩
  let fixedAtom := (generalCutOutputAtomEquiv data wellFormed {F} false).symm
    ⟨G, by simp [Ne.symm different]⟩
  let freeShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true
    freeAtom (freePresentations freeAtom)
  let fixedShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty false
    fixedAtom (fixedPresentations fixedAtom)
  have scheduleRead := schedule_indices_and_atoms hp schedule F G different exhaustive
    presentations 0 (secondBond.trans firstBond.symm)
  have firstAtom : schedule.atomAt first = G := scheduleRead.2.2.1
  have lastAtom : schedule.atomAt last = F := scheduleRead.2.2.2
  have firstRead : actualTopOutputPair schedule presentations first previous =
      (bottomF.2, fixed fixedG) :=
    actualTopOutputPair_first_after_last_update data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
      schedule fixed topF bottomF
  have lastRead : actualTopOutputPair schedule presentations last top = topF :=
    actualTopOutputPair_assembled_last data wellFormed F G different exhaustive presentations
      0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty schedule firstBond fixed topF
  have reads :
      (presentations G).incomingPhasePair state.1 = bottomG ∧
        ((presentations G).outgoingPhasePair state.1, state.2 G) =
          ((bottomF.2, fixed fixedG), timeG) ∧
        (presentations F).incomingPhasePair state.1 = bottomF ∧
        ((presentations F).outgoingPhasePair state.1, state.2 F) = (topF, timeF) := by
    have result := two_step_raw_readback schedule hp presentations two top bottomF bottomG timeF timeG
    dsimp only [first, last, previous, lastOwners, firstOwners] at firstRead lastRead firstAtom lastAtom
    have firstInputReader := congrArg
      (fun atom => (presentations atom).incomingPhasePair (d := d)) firstAtom
    have firstOutputReader := congrArg
      (fun atom => (presentations atom).outgoingPhasePair (d := d)) firstAtom
    have lastInputReader := congrArg
      (fun atom => (presentations atom).incomingPhasePair (d := d)) lastAtom
    have lastOutputReader := congrArg
      (fun atom => (presentations atom).outgoingPhasePair (d := d)) lastAtom
    simpa only [firstInputReader, firstOutputReader, lastInputReader, lastOutputReader,
      firstAtom, lastAtom, firstRead, lastRead] using result
  have onlyAtom (side : Bool)
      (atom : (generalCutOutputData data wellFormed {F} side).incidence.Atom) :
      ∀ other : (generalCutOutputData data wellFormed {F} side).incidence.Atom, other = atom := by
    have card : Fintype.card (generalCutOutputData data wellFormed {F} side).incidence.Atom = 1 := by
      simpa only [Identity.card] using actual_output_atomCount data wellFormed F G different exhaustive side
    obtain ⟨_sole, allSame⟩ := Fintype.card_eq_one_iff.mp card
    intro other
    exact (allSame other).trans (allSame atom).symm
  have freeDecode : (generalCutOutputAtomEquiv data wellFormed {F} true freeAtom).val = F :=
    congrArg Subtype.val ((generalCutOutputAtomEquiv data wellFormed {F} true).apply_symm_apply
      ⟨F, by simp⟩)
  have fixedDecode : (generalCutOutputAtomEquiv data wellFormed {F} false fixedAtom).val = G :=
    congrArg Subtype.val ((generalCutOutputAtomEquiv data wellFormed {F} false).apply_symm_apply
      ⟨G, by simp [Ne.symm different]⟩)
  have freePairs := actual_output_original_phasePairs data wellFormed {F} bond uniqueBond
    presentations true state freeAtom
  have fixedPairs := actual_output_original_phasePairs data wellFormed {F} bond uniqueBond
    presentations false state fixedAtom
  dsimp only at freePairs fixedPairs
  rw [freeDecode] at freePairs
  rw [fixedDecode] at fixedPairs
  apply Prod.ext
  · exact singleton_eq_seed_update
      (generalCutOutputData_wellFormed data wellFormed {F} true).linePathWellFormed
      freePresentations freeAtom (onlyAtom true freeAtom) freeShape
      (generalCutOutputState data wellFormed {F} true
        (generalCutOriginalState hp wellFormed.parentAcyclic {F} state))
      bottomF topF timeF (freePairs.1.trans reads.2.2.1)
      (freePairs.2.1.trans (congrArg Prod.fst reads.2.2.2))
      (freePairs.2.2.trans (congrArg Prod.snd reads.2.2.2))
  · exact singleton_eq_seed_update
      (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
      fixedPresentations fixedAtom (onlyAtom false fixedAtom) fixedShape
      (generalCutOutputState data wellFormed {F} false
        (generalCutOriginalState hp wellFormed.parentAcyclic {F} state))
      bottomG (bottomF.2, fixed fixedG) timeG (fixedPairs.1.trans reads.1)
      (fixedPairs.2.1.trans (congrArg Prod.fst reads.2.1))
      (fixedPairs.2.2.trans (congrArg Prod.snd reads.2.1))

end

end Boltzmann.Molecule.OrientedTwoAtomCutStateReadback
