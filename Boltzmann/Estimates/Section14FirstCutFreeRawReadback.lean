module

public import Boltzmann.Molecule.Definition814TerminalFreeRawCutChart
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport

/-!
# Actual first-cut free raw output on the original contact diagonal

The existing original regular source supplies its actual affected-bond
phase diagonal. On that SAME original state, the complete free raw output
agrees with the actual selected-step chart, including empty spectators
and the signed clock. This forward cut reader is needed to retain the
original physical Q in 14.28/P6.1/Theorem1; it assumes no source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutFreeRawReadback

open Classical
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open TerminalCutSchedule TerminalFreeLineEmbedding TerminalFreeFixedBoundary
open SingleAtomRawStateExt TerminalFreeBackwardKernel TerminalFreeRawCutChart
open TerminalFreeStepBottomReadback TerminalRawAppendReadback
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixRestriction LiveLineRestriction
open TerminalFixedTopRawSurface BackwardRawTopReadback

noncomputable section

variable {d : ℕ}

private theorem output_phasePairs
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal wellFormed.linePathWellFormed selection d state.1)
    (atom : (generalCutOutputData data wellFormed selection side).incidence.Atom) :
    let output := generalCutOutputState data wellFormed selection side
      (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic selection state)
    let outputPresentations := generalCutOutputBranchPresentationFamily data wellFormed selection side
      (generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection presentations)
    let originalAtom := (generalCutOutputAtomEquiv data wellFormed selection side atom).val
    (outputPresentations atom).incomingPhasePair output.1 =
        (presentations originalAtom).incomingPhasePair state.1 ∧
      (outputPresentations atom).outgoingPhasePair output.1 =
        (presentations originalAtom).outgoingPhasePair state.1 := by
  have outputPairs := generalCutOutput_phasePairs data wellFormed selection side
    (generalCutOriginalBranchPresentationFamily wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection presentations)
    (generalCutOriginalState wellFormed.linePathWellFormed wellFormed.parentAcyclic selection state) atom
  have originalPairs := generalCutOriginalBranchPresentation_phasePairs
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection
    (presentations (generalCutOutputAtomEquiv data wellFormed selection side atom).val) state.1 diagonal
  exact ⟨outputPairs.1.trans originalPairs.1, outputPairs.2.trans originalPairs.2⟩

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
chart. The actual affected-bond diagonal and explicit past live readback
suffice; every actual phase, empty spectator, and signed time is retained. -/
theorem first_cut_free_output_eq_stepState
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence)
    (past : Definition73GrowingHistoryPrefix d data.incidence last.val)
    (readback : schedule.definition73GrowingLivePhaseReader wellFormed.linePathWellFormed
      presentations last.val (Nat.le_of_lt last.isLt) past = step.2)
    (diagonal : RawIncidence.OvSegment.GeneralCutPhaseReader.OriginalAffectedBondDiagonal
      wellFormed.linePathWellFormed selection d
      (terminalRawChart schedule wellFormed.linePathWellFormed presentations last hlast
        (definition73GrowingHistoryAppend last.val
          (past, (actualTopOutputPair schedule presentations last top, step.1)))).1) :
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
  have phasePairs := output_phasePairs data wellFormed selection true presentations raw diagonal atom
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
end Boltzmann.Molecule.Section14FirstCutFreeRawReadback
