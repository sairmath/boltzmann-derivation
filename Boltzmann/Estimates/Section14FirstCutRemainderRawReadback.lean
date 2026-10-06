module

public import Boltzmann.Estimates.Section14FirstCutStandardRawSource
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport

/-!
# Actual first remainder raw output from the original retained history

On the original contact diagonal, the actual remainder raw output has the
SAME original oldHistory events and clocks. Its true fixed bottoms read the
actual copied tuple; other bottoms retain their literal original identity.
The native terminal chart therefore reproduces the complete cut output.
This is only the forward cut readback needed for the SAME physical Q in
14.28/P6.1/Theorem1, without arbitrary reverse reconstruction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutRemainderRawReadback

open Classical
open RawIncidence.OvSegment GeneralCutRaw GeneralCutInheritedEnds
open GeneralCutPhaseReader GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchorFree
open TerminalCutSchedule TerminalFixedLineEmbedding TerminalCutTopCoordinates
open Section14FirstCutHistoryCoordinates Section14FirstCutStandardRawSource
open RegularJointBackwardAssembly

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

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "fixedP" => terminalFixedPresentations data wf schedule last

/-- The tuple from supplied original fixed phases and the SAME actual free
star block reads EVERY actual remainder fixed edge, even off contact. -/
theorem first_cut_actual_copied_fixed_readback
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let free := generalCutOutputState data wf selection true
      (generalCutOriginalState hp ha selection state)
    let remainder := generalCutOutputState data wf selection false
      (generalCutOriginalState hp ha selection state)
    (fun edge : Definition73FixedEdge Fixed =>
      generalCutFixedPhaseFromFree data wf selection d
        (definition73RestrictFixedPhase d data.incidence state.1)
        (definition73RestrictStarPhase d (Free) free.1)
        (generalCutOutputFixedEdge data wf selection false edge)) =
      fun edge : Definition73FixedEdge Fixed => remainder.1 edge.val := by
  dsimp only
  rw [freeStarPhase_actualOutput]
  funext edge
  exact generalCutFixedPhaseFromFree_phaseReader data wf selection d state.1
    (generalCutOutputFixedEdge data wf selection false edge)

/-- The actual entire remainder state equals the already defined native
raw reader of the SAME original strict oldHistory and literal fixed inputs. -/
theorem first_cut_remainder_raw_output
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (diagonal : OriginalAffectedBondDiagonal hp selection d state.1) :
    let sourceBound : (Fixed).atomCount ≤ data.incidence.atomCount := by
      have size := terminalFixed_atomCount data wf schedule last hlast
      have _bound := last.isLt
      omega
    let output := generalCutOutputState data wf selection false
      (generalCutOriginalState hp ha selection state)
    output = firstCutRawState data wf schedule last presentations
      ((fun edge : Definition73FixedEdge Fixed => output.1 edge.val),
        schedule.definition73GrowingHistoryPrefixProjection sourceBound
          (definition73AtomOutputHistoryMeasurableEquiv hp presentations state)) := by
  dsimp only
  let output := generalCutOutputState data wf selection false
    (generalCutOriginalState hp ha selection state)
  let fixed : Definition73FixedPhaseConfiguration d (Fixed) := fun edge => output.1 edge.val
  have sourceBound : (Fixed).atomCount ≤ data.incidence.atomCount := by
    have size := terminalFixed_atomCount data wf schedule last hlast
    have _bound := last.isLt
    omega
  let oldHistory := schedule.definition73GrowingHistoryPrefixProjection sourceBound
    (definition73AtomOutputHistoryMeasurableEquiv hp presentations state)
  apply (terminalStateMeasurableEquiv fixedSchedule fixedPath
    (fixedP presentations)).symm.injective
  change (terminalStateMeasurableEquiv fixedSchedule fixedPath
    (fixedP presentations)).symm output =
      (terminalStateMeasurableEquiv fixedSchedule fixedPath (fixedP presentations)).symm
        (terminalStateMeasurableEquiv fixedSchedule fixedPath (fixedP presentations)
          (firstCutHistory data wf schedule last (Fixed).atomCount (fixed, oldHistory)))
  rw [MeasurableEquiv.symm_apply_apply]
  apply Prod.ext
  · funext bottom
    change output.1 bottom.val =
      (firstCutHistory data wf schedule last (Fixed).atomCount (fixed, oldHistory)).1 bottom
    by_cases member : bottom.val ∈ (Fixed).fixedEndEdges
    · rw [first_cut_history_fixed_bottom_readback data wf schedule last
        (Fixed).atomCount fixed oldHistory bottom member]
    · obtain ⟨original, _, inherited⟩ := nonfixed_remainder_bottom_inherited
        data wf schedule last bottom member
      rw [first_cut_history_inherited_bottom_readback data wf schedule last
        (Fixed).atomCount fixed oldHistory bottom member original inherited]
      let r := generalCutOutputRealization data wf selection false
      have edgeDecode : (r.edgeEquiv.symm bottom.val).val =
          (r.bottomEndEquiv.symm bottom).val.val := by
        have mapped := r.bottomEndEquiv_edge (r.bottomEndEquiv.symm bottom)
        rw [Equiv.apply_symm_apply] at mapped
        rw [mapped, Equiv.symm_apply_apply]
      change generalCutPhaseReader hp ha selection d state.1
        (r.edgeEquiv.symm bottom.val).val = state.1 original.val
      rw [edgeDecode, inherited]
      exact generalCutPhaseReader_named_untouched hp ha selection d state.1
        (generalCutEndUntouched hp selection
          ⟨original.val, ((data.incidence.isBottomEnd_iff original.val).mp original.property).1⟩)
  · funext position
    let originalIndex : Fin data.incidence.atomCount := ⟨position.val, by
      have size := terminalFixed_atomCount data wf schedule last hlast
      have bound := position.isLt
      omega⟩
    have atomEq : (generalCutOutputAtomEquiv data wf selection false
        ((fixedSchedule).atomAt position)).val = schedule.atomAt originalIndex :=
      terminalFixedSchedule_originalAtom data wf schedule last hlast position
    change ((fixedP presentations ((fixedSchedule).atomAt position)).outgoingPhasePair output.1,
        output.2 ((fixedSchedule).atomAt position)) =
      ((presentations (schedule.atomAt originalIndex)).outgoingPhasePair state.1,
        state.2 (schedule.atomAt originalIndex))
    apply Prod.ext
    · have outgoing := (output_phasePairs data wf selection false presentations state diagonal
        ((fixedSchedule).atomAt position)).2
      change (fixedP presentations ((fixedSchedule).atomAt position)).outgoingPhasePair output.1 =
        (presentations (generalCutOutputAtomEquiv data wf selection false
          ((fixedSchedule).atomAt position)).val).outgoingPhasePair state.1 at outgoing
      rw [atomEq] at outgoing
      exact outgoing
    · change (generalCutOutputState data wf selection false
        (generalCutOriginalState hp ha selection state)).2 ((fixedSchedule).atomAt position) = _
      rw [generalCutOutputState_time, generalCutOriginalState_time, atomEq]

end
end Boltzmann.Molecule.Section14FirstCutRemainderRawReadback
