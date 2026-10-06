module

public import Boltzmann.Molecule.Definition814AllCCutRawReadback
public import Boltzmann.Molecule.Definition814TerminalFreeFixedBoundary
public import Boltzmann.Molecule.Definition73SingleAtomRawStateExt
public import Boltzmann.Molecule.Definition814TerminalFreeStepBottomReadback
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback

/-!
# Actual terminal free raw output equals the existing local step chart

For a terminal singleton all-C cut, the actual free raw output of an
original terminal append equals the existing free-step decoder. The only
history compatibility premise is the explicit coordinate equality that
the preceding original growing live reader is the supplied step live tuple.
No source measure equality or contact-support assertion is assumed.

The proof keeps the sole actual atom and its original ordered incoming and
outgoing pairs and signed clock. Every empty free bottom is also checked:
it is an inherited empty original top, whose owner is untouched by the last
update. Thus equality of local pairs is not substituted for full raw-state
equality. The empty-bottom lemma itself does not require all-C.

These are pointwise chart identities, not native cut-source composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalFreeRawCutChart

open Classical
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open TerminalCutSchedule TerminalFreeLineEmbedding TerminalFreeFixedBoundary
open AllCCutRawReadback SingleAtomRawStateExt TerminalFreeBackwardKernel
open TerminalFreeStepBottomReadback TerminalRawAppendReadback
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixRestriction LiveLineRestriction
open TerminalFixedTopRawSurface BackwardRawTopReadback

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- At an empty original top the terminal append cannot change the
preceding live coordinate: neither actual owner belongs to an empty line. -/
private theorem terminalRawChart_append_emptyTop
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (last : index.val + 1 = M.atomCount) (line : M.Line)
    (empty : M.edgeForm (hpath.lineEnds.topEndOf line).val = .emptyEnd)
    (past : Definition73GrowingHistoryPrefix d M index.val)
    (output : Definition73LocalPhaseTimeOutput d) :
    (terminalRawChart schedule hpath presentations index last
      (definition73GrowingHistoryAppend index.val (past, output))).1
        (hpath.lineEnds.topEndOf line).val =
      schedule.definition73GrowingLivePhaseReader hpath presentations index.val
        (Nat.le_of_lt index.isLt) past line := by
  have bottomEmpty : M.edgeForm (hpath.lineEnds.bottomEndOf line).val = .emptyEnd := by
    rw [← hpath.lineEnds.topEndOf_eq_bottomEndOf_of_emptyEnd line empty]
    exact empty
  have absent (port : M.Port) (member : port ∈ M.bottomPortsAt (schedule.atomAt index)) :
      line ≠ M.lineOfEdge (M.portEdge port) := by
    intro same
    have atomMember : schedule.atomAt index ∈ M.atomsOnLine line :=
      (M.mem_atomsOnLine line (schedule.atomAt index)).mpr
        ⟨port, ((M.mem_bottomPortsAt (schedule.atomAt index) port).mp member).1, same.symm⟩
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line bottomEmpty] at atomMember
    exact Finset.notMem_empty _ atomMember
  have read := congrFun (terminalRawChart_originalTop schedule hpath presentations index last
    (definition73GrowingHistoryAppend index.val (past, output))) line
  rw [schedule.definition73GrowingLivePhaseReader_append] at read
  simpa only [originalTopReader,
    Function.update_of_ne (absent _ (presentations (schedule.atomAt index)).bottomSecond_mem),
    Function.update_of_ne (absent _ (presentations (schedule.atomAt index)).bottomFirst_mem)] using read

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed selection true)
local notation "freeSchedule" => terminalOutputSchedule data wellFormed schedule last true
local notation "freeIndex" =>
  Fin.cast (Eq.symm (terminalFree_atomCount data wellFormed schedule last)) (0 : Fin 1)

/-- An actual empty free bottom is its inherited empty original top.
Its phase is exactly the supplied preceding live coordinate, not discarded. -/
theorem terminalFree_output_emptyBottom_append
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (past : Definition73GrowingHistoryPrefix d data.incidence last.val)
    (output : Definition73LocalPhaseTimeOutput d)
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (readback : schedule.definition73GrowingLivePhaseReader wellFormed.linePathWellFormed
      presentations last.val (Nat.le_of_lt last.isLt) past = live)
    (bottom : (Free).BottomEnd) (empty : (Free).edgeForm bottom.val = .emptyEnd) :
    (generalCutOutputState data wellFormed selection true
      (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        (terminalRawChart schedule wellFormed.linePathWellFormed presentations last hlast
          (definition73GrowingHistoryAppend last.val (past, output))))).1 bottom.val =
      live (terminalFreeLineEmbedding data wellFormed schedule last hlast
        ((Free).lineOfEdge bottom.val)) := by
  let topEnd : (Free).TopEnd := ⟨bottom.val, (Free).isTopEnd_of_emptyEnd empty⟩
  let owner := terminalFreeLineEmbedding data wellFormed schedule last hlast
    ((Free).lineOfEdge bottom.val)
  have originalEmpty : data.incidence.edgeForm
      (wellFormed.linePathWellFormed.lineEnds.topEndOf owner).val = .emptyEnd :=
    (terminalFreeOriginalTop_form data wellFormed schedule last hlast topEnd).symm.trans empty
  have inherited := terminalFree_output_top data wellFormed schedule last hlast
    (terminalRawChart schedule wellFormed.linePathWellFormed presentations last hlast
      (definition73GrowingHistoryAppend last.val (past, output))) topEnd
  exact inherited.trans ((terminalRawChart_append_emptyTop schedule wellFormed.linePathWellFormed
    presentations last hlast owner originalEmpty past output).trans (congrFun readback owner))

private theorem freeStep_incoming
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence) :
    (terminalFreePresentations data wellFormed schedule last presentations
      ((freeSchedule).atomAt freeIndex)).incomingPhasePair
      (terminalFreeStepState data wellFormed schedule last hlast presentations top step).1 =
        actualTopOutputPair schedule presentations last step.2 := by
  have incoming := terminalRawChart_append_incoming freeSchedule freePath
    (terminalFreePresentations data wellFormed schedule last presentations) freeIndex
    (Eq.symm (terminalFree_atomCount data wellFormed schedule last))
    (backwardZeroHistory freePath
      (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) step.2))
    (actualTopOutputPair schedule presentations last top, step.1)
  rw [terminalFreeStepState_eq_original_append]
  change _ = actualTopOutputPair freeSchedule
    (terminalFreePresentations data wellFormed schedule last presentations) freeIndex
    ((freeSchedule).definition73GrowingLivePhaseReader freePath
      (terminalFreePresentations data wellFormed schedule last presentations) 0
      (Nat.le_of_lt (freeIndex).isLt)
      (backwardZeroHistory freePath
        (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) step.2))) at incoming
  rw [actualZeroLive_backwardZeroHistory] at incoming
  exact incoming.trans (actualTopOutputPair_lineRestrict
    (terminalFreeLineEmbedding data wellFormed schedule last hlast)
    schedule presentations last freeSchedule
    (terminalFreePresentations data wellFormed schedule last presentations) freeIndex
    (terminalFree_owners data wellFormed schedule last hlast presentations) step.2)

/-- The ACTUAL full free raw cut output equals the existing local step
chart. The sole premise on the arbitrary past is its explicit live-coordinate
equality; every actual phase, empty spectator, and signed time is retained. -/
theorem terminalFree_output_eq_stepState
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence)
    (past : Definition73GrowingHistoryPrefix d data.incidence last.val)
    (readback : schedule.definition73GrowingLivePhaseReader wellFormed.linePathWellFormed
      presentations last.val (Nat.le_of_lt last.isLt) past = step.2) :
    generalCutOutputState data wellFormed selection true
      (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
        (terminalRawChart schedule wellFormed.linePathWellFormed presentations last hlast
          (definition73GrowingHistoryAppend last.val
            (past, (actualTopOutputPair schedule presentations last top, step.1))))) =
      terminalFreeStepState data wellFormed schedule last hlast presentations top step := by
  let raw := terminalRawChart schedule wellFormed.linePathWellFormed presentations last hlast
    (definition73GrowingHistoryAppend last.val
      (past, (actualTopOutputPair schedule presentations last top, step.1)))
  let output := generalCutOutputState data wellFormed selection true
    (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic selection raw)
  let decoded := terminalFreeStepState data wellFormed schedule last hlast presentations top step
  let atom := (freeSchedule).atomAt freeIndex
  let freePresentations := terminalFreePresentations data wellFormed schedule last presentations
  have onlyAtom : ∀ other : (Free).Atom, other = atom := by
    intro other
    apply (generalCutOutputAtomEquiv data wellFormed selection true).injective
    apply Subtype.ext
    exact (terminalFree_originalAtom data wellFormed schedule last other).trans
      (terminalFree_originalAtom data wellFormed schedule last atom).symm
  have atomEq := terminalFreeSchedule_originalAtom data wellFormed schedule last freeIndex
  have phasePairs := allC_output_phasePairs data wellFormed selection true allC presentations raw atom
  change (freePresentations atom).incomingPhasePair output.1 =
      (presentations (generalCutOutputAtomEquiv data wellFormed selection true atom).val).incomingPhasePair raw.1 ∧
    (freePresentations atom).outgoingPhasePair output.1 =
      (presentations (generalCutOutputAtomEquiv data wellFormed selection true atom).val).outgoingPhasePair raw.1
    at phasePairs
  rw [atomEq] at phasePairs
  have originalIncoming := terminalRawChart_append_incoming schedule wellFormed.linePathWellFormed
    presentations last hlast past (actualTopOutputPair schedule presentations last top, step.1)
  change (presentations (schedule.atomAt last)).incomingPhasePair raw.1 =
    actualTopOutputPair schedule presentations last
      (schedule.definition73GrowingLivePhaseReader wellFormed.linePathWellFormed presentations
        last.val (Nat.le_of_lt last.isLt) past) at originalIncoming
  rw [readback] at originalIncoming
  have originalOutput := terminalRawChart_append_output schedule wellFormed.linePathWellFormed
    presentations last hlast past (actualTopOutputPair schedule presentations last top, step.1)
  have decodedOutput := congrArg Prod.fst (terminalRawChart_append_output freeSchedule freePath
    freePresentations freeIndex (Eq.symm (terminalFree_atomCount data wellFormed schedule last))
    (backwardZeroHistory freePath
      (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) step.2))
    (actualTopOutputPair schedule presentations last top, step.1))
  have decodedRead : (freePresentations atom).outgoingPhasePair decoded.1 =
      actualTopOutputPair schedule presentations last top := by
    dsimp only [decoded]
    rw [terminalFreeStepState_eq_original_append]
    exact decodedOutput
  apply rawState_eq_of_singleAtom freePath freePresentations atom onlyAtom output decoded
  · exact phasePairs.1.trans (originalIncoming.trans
      (freeStep_incoming data wellFormed schedule last hlast presentations top step).symm)
  · exact phasePairs.2.trans ((congrArg Prod.fst originalOutput).trans decodedRead.symm)
  · calc
      output.2 atom = raw.2 (schedule.atomAt last) := by
        change (generalCutOutputState data wellFormed selection true
          (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic selection raw)).2 atom = _
        rw [generalCutOutputState_time, generalCutOriginalState_time, atomEq]
      _ = step.1 := congrArg Prod.snd originalOutput
      _ = decoded.2 atom :=
        (terminalFreeStepState_time data wellFormed schedule last hlast presentations top step atom).symm
  · intro bottom empty
    exact (terminalFree_output_emptyBottom_append data wellFormed schedule last hlast
      presentations past (actualTopOutputPair schedule presentations last top, step.1) step.2
      readback bottom empty).trans
        (terminalFreeStepState_bottom data wellFormed schedule last hlast presentations top step bottom).symm

end

end Boltzmann.Molecule.TerminalFreeRawCutChart
