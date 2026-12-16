module

public import Boltzmann.Estimates.Section14NextCutOtherVolume
public import Boltzmann.Estimates.Section14FirstCutAllFixedSource
public import Boltzmann.Molecule.Definition814TerminalFreeNativeStep

/-!
# SAME actual free native input for the continued ALL-fixed source

The source's full fixed tuple pins its native fixed lines; its unpinned
coordinates use the proved ALL-fixed Other split. The next FREE input is
therefore the SAME actual restricted top for EACH OWN next Other tuple,
with the SAME signed selected clock. This supplies the next native source
consumer of physical14.28/P6.1/Theorem1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14NextCutFreeNativeInput

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalOutputComplementTop
open TerminalOutputTopVolume TerminalFreeLineEmbedding TerminalFreeFixedBoundary TerminalFreeTopSplit
open TerminalFreeNativeStep TerminalFreeBackwardKernel TerminalFixedTopRawSurface
open TerminalCutSchedule LiveLineRestriction BackwardSpectatorReconstruction
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixRestriction
open Section14FirstCutComplementLines Section14FirstCutComplementVolume Section14FirstCutAllFixedSource
open Section14NextCutAllFixedSource Section14NextCutOtherVolume

noncomputable section

private theorem free_step_of_native_top
    (sourceData : MoleculeData) (sourceWf : sourceData.WellFormed)
    (sourceSchedule : sourceData.incidence.Definition73AtomLinearization) (sourceLast : Fin sourceData.incidence.atomCount)
    (sourceTerminal : sourceLast.val + 1 = sourceData.incidence.atomCount)
    (sourcePresentations : sourceData.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ}
    (fixed : FixedTopPhase d sourceData.incidence) (freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (generalCutOutputData_wellFormed sourceData sourceWf {sourceSchedule.atomAt sourceLast} true)))
    (top : Definition73LinePhaseConfiguration d sourceData.incidence)
    (restricted : lineRestrict (terminalFreeLineEmbedding sourceData sourceWf sourceSchedule sourceLast sourceTerminal) top =
      (topSplit (MoleculeData.WellFormed.linePathWellFormed (generalCutOutputData_wellFormed sourceData sourceWf {sourceSchedule.atomAt sourceLast} true))).symm (terminalFreeFixedTop sourceData sourceWf sourceSchedule sourceLast sourceTerminal fixed, freeOther))
    (small : Definition73LinePhaseConfiguration d (MoleculeData.incidence (generalCutOutputData sourceData sourceWf {sourceSchedule.atomAt sourceLast} true))) (clock : ℝ) :
    terminalFreeNativeStepState sourceData sourceWf sourceSchedule sourceLast sourceTerminal sourcePresentations fixed freeOther (clock, small) =
      terminalFreeStepState sourceData sourceWf sourceSchedule sourceLast sourceTerminal sourcePresentations top
        (clock, lineExtend (terminalFreeLineEmbedding sourceData sourceWf sourceSchedule sourceLast sourceTerminal) top small) := by
  have pairRead :
      actualTopOutputPair (M := (MoleculeData.incidence (generalCutOutputData sourceData sourceWf {sourceSchedule.atomAt sourceLast} true))) (d := d) (terminalOutputSchedule sourceData sourceWf sourceSchedule sourceLast true) (terminalFreePresentations sourceData sourceWf sourceSchedule sourceLast sourcePresentations) (Fin.cast (Eq.symm (terminalFree_atomCount sourceData sourceWf sourceSchedule sourceLast)) (0 : Fin 1))
        ((topSplit (d := d) (MoleculeData.WellFormed.linePathWellFormed (generalCutOutputData_wellFormed sourceData sourceWf {sourceSchedule.atomAt sourceLast} true))).symm
          (terminalFreeFixedTop sourceData sourceWf sourceSchedule sourceLast sourceTerminal fixed, freeOther)) =
      actualTopOutputPair (M := sourceData.incidence) (d := d) sourceSchedule sourcePresentations sourceLast top := by
    rw [← restricted]
    exact actualTopOutputPair_lineRestrict (M := sourceData.incidence) (N := (MoleculeData.incidence (generalCutOutputData sourceData sourceWf {sourceSchedule.atomAt sourceLast} true))) (d := d)
      (terminalFreeLineEmbedding sourceData sourceWf sourceSchedule sourceLast sourceTerminal) sourceSchedule sourcePresentations sourceLast (terminalOutputSchedule sourceData sourceWf sourceSchedule sourceLast true) (terminalFreePresentations sourceData sourceWf sourceSchedule sourceLast sourcePresentations) (Fin.cast (Eq.symm (terminalFree_atomCount sourceData sourceWf sourceSchedule sourceLast)) (0 : Fin 1))
      (terminalFree_owners sourceData sourceWf sourceSchedule sourceLast sourceTerminal sourcePresentations) top
  rw [terminalFreeStepState_eq_original_append]
  rw [lineRestrict_lineExtend (M := sourceData.incidence) (N := (MoleculeData.incidence (generalCutOutputData sourceData sourceWf {sourceSchedule.atomAt sourceLast} true))) (d := d) (terminalFreeLineEmbedding sourceData sourceWf sourceSchedule sourceLast sourceTerminal) top small]
  change terminalRawChart (M := (MoleculeData.incidence (generalCutOutputData sourceData sourceWf {sourceSchedule.atomAt sourceLast} true))) (d := d) (terminalOutputSchedule sourceData sourceWf sourceSchedule sourceLast true) (MoleculeData.WellFormed.linePathWellFormed (generalCutOutputData_wellFormed sourceData sourceWf {sourceSchedule.atomAt sourceLast} true)) (terminalFreePresentations sourceData sourceWf sourceSchedule sourceLast sourcePresentations) (Fin.cast (Eq.symm (terminalFree_atomCount sourceData sourceWf sourceSchedule sourceLast)) (0 : Fin 1))
      (Eq.symm (terminalFree_atomCount sourceData sourceWf sourceSchedule sourceLast))
      (definition73GrowingHistoryAppend (M := (MoleculeData.incidence (generalCutOutputData sourceData sourceWf {sourceSchedule.atomAt sourceLast} true))) (d := d) 0
        (backwardZeroHistory (M := (MoleculeData.incidence (generalCutOutputData sourceData sourceWf {sourceSchedule.atomAt sourceLast} true))) (d := d) (MoleculeData.WellFormed.linePathWellFormed (generalCutOutputData_wellFormed sourceData sourceWf {sourceSchedule.atomAt sourceLast} true)) small,
          (actualTopOutputPair (M := (MoleculeData.incidence (generalCutOutputData sourceData sourceWf {sourceSchedule.atomAt sourceLast} true))) (d := d) (terminalOutputSchedule sourceData sourceWf sourceSchedule sourceLast true) (terminalFreePresentations sourceData sourceWf sourceSchedule sourceLast sourcePresentations) (Fin.cast (Eq.symm (terminalFree_atomCount sourceData sourceWf sourceSchedule sourceLast)) (0 : Fin 1))
            ((topSplit (d := d) (MoleculeData.WellFormed.linePathWellFormed (generalCutOutputData_wellFormed sourceData sourceWf {sourceSchedule.atomAt sourceLast} true))).symm
              (terminalFreeFixedTop sourceData sourceWf sourceSchedule sourceLast sourceTerminal fixed, freeOther)), clock))) = _
  rw [pairRead]

private abbrev firstR (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount) :=
  generalCutOutputData data wf {schedule.atomAt last} false

private abbrev firstRWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount) :=
  generalCutOutputData_wellFormed data wf {schedule.atomAt last} false

private abbrev nextRWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount) :=
  generalCutOutputData_wellFormed (firstR data wf schedule last) (firstRWf data wf schedule last)
    {nextSchedule.atomAt nextLast} false

private abbrev nextFreeWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount) :=
  generalCutOutputData_wellFormed (firstR data wf schedule last) (firstRWf data wf schedule last)
    {nextSchedule.atomAt nextLast} true

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
  (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
  (nextLast : Fin (firstR data wf schedule last).incidence.atomCount)

variable {d : ℕ}

/-- Restrict the actual ALL-fixed source input to its literal fixed TOPs. -/
def sourceFixedTopInput (fixed : Definition73FixedPhaseConfiguration d (MoleculeData.incidence (firstR data wf schedule last))) : FixedTopPhase d (MoleculeData.incidence (firstR data wf schedule last)) :=
  fun edge => fixed ⟨edge.val.val, edge.property⟩

private theorem source_top_fixed_readback
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (fixed : Definition73FixedPhaseConfiguration d (MoleculeData.incidence (firstR data wf schedule last)))
    (other : OtherPhase data wf schedule last d) (edge : Definition73FixedEdge (MoleculeData.incidence (firstR data wf schedule last))) :
    (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)
      ((MoleculeData.incidence (firstR data wf schedule last)).lineOfEdge edge.val) = fixed edge := by
  have read := allFixedSplit_apply data wf schedule last hlast fixedAreTop
    ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other))
  rw [MeasurableEquiv.apply_symm_apply] at read
  exact (congrArg (fun pair => pair.1 edge) read).symm

private theorem source_top_other_readback
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (fixed : Definition73FixedPhaseConfiguration d (MoleculeData.incidence (firstR data wf schedule last)))
    (other : OtherPhase data wf schedule last d) (line : OtherLine data wf schedule last) :
    (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other) line.val = other line := by
  have read := allFixedSplit_apply data wf schedule last hlast fixedAreTop
    ((allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other))
  rw [MeasurableEquiv.apply_symm_apply] at read
  exact (congrArg (fun pair => pair.2 line) read).symm

/-- The next free top is independent of EACH supplied OWN retained Other
coordinate, using the actual source full fixed tuple and true free volume. -/
theorem next_free_native_top_readback
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextTerminal : nextLast.val + 1 = (MoleculeData.incidence (firstR data wf schedule last)).atomCount)
    (selectedC : (MoleculeData.incidence (firstR data wf schedule last)).atomKind (nextSchedule.atomAt nextLast) = .C)
    (fixed : Definition73FixedPhaseConfiguration d (MoleculeData.incidence (firstR data wf schedule last)))
    (freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)))
    (fixedOther : NextOtherPhase data wf schedule last nextSchedule nextLast d) :
    lineRestrict (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal)
      ((allFixedSplit data wf schedule last hlast fixedAreTop).symm
        (fixed, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, fixedOther))) =
      (topSplit (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))).symm
        (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal
          (sourceFixedTopInput data wf schedule last fixed), freeOther) := by
  apply (topSplit (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast))).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · simp only [topSplit_apply]
    funext edge
    change (allFixedSplit data wf schedule last hlast fixedAreTop).symm
      (fixed, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, fixedOther))
      ((terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) {nextSchedule.atomAt nextLast} true)).lineOfEdge edge.val.val)) = _
    have owner := (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.lineOfEdge_topEndOf ((terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) {nextSchedule.atomAt nextLast} true)).lineOfEdge edge.val.val))
    have read := source_top_fixed_readback data wf schedule last hlast fixedAreTop fixed
      ((nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, fixedOther))
      ⟨(terminalFreeFixedTopEdge (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal edge).val.val,
        (terminalFreeFixedTopEdge (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal edge).property⟩
    change (allFixedSplit data wf schedule last hlast fixedAreTop).symm
      (fixed, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, fixedOther))
      ((MoleculeData.incidence (firstR data wf schedule last)).lineOfEdge ((MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf ((terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) {nextSchedule.atomAt nextLast} true)).lineOfEdge edge.val.val))).val) = _ at read
    rw [owner] at read
    exact read
  · simp only [topSplit_apply]
    funext output
    obtain ⟨line, rfl⟩ :=
      (nextFreeOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC).surjective output
    let allocated : AllocatedOriginalComplementTop (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom) true :=
      ⟨⟨line.val.val, by
        intro fixedTop
        exact line.val.property ⟨⟨((MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.topEndOf line.val.val).val, fixedTop⟩,
          (MoleculeData.WellFormed.linePathWellFormed (firstRWf data wf schedule last)).lineEnds.lineOfEdge_topEndOf line.val.val⟩⟩, decide_eq_true line.property⟩
    have owner : (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) (nextFreeOtherLineEquiv data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC line).val = line.val.val := by
      unfold nextFreeOtherLineEquiv
      change (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) (inheritedOutputComplementLine (firstR data wf schedule last) (firstRWf data wf schedule last) ({nextSchedule.atomAt nextLast} : Finset (MoleculeData.incidence (firstR data wf schedule last)).Atom) true allocated).val = _
      exact terminalFree_inheritedComplement_owner (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal allocated
    have read := source_top_other_readback data wf schedule last hlast fixedAreTop fixed
      ((nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, fixedOther)) line.val
    have phase := next_other_free_readback data wf schedule last nextSchedule nextLast hlast fixedAreTop
      nextTerminal selectedC ((nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, fixedOther)) line
    rw [MeasurableEquiv.apply_symm_apply] at phase
    exact (congrArg ((allFixedSplit data wf schedule last hlast fixedAreTop).symm
      (fixed, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, fixedOther))) owner).trans (read.trans phase.symm)

/-- The complete actual native free decoder uses the SAME selected step
for EACH OWN retained Other tuple, with its signed clock unchanged. -/
theorem next_free_native_step_readback
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (nextTerminal : nextLast.val + 1 = (MoleculeData.incidence (firstR data wf schedule last)).atomCount)
    (selectedC : (MoleculeData.incidence (firstR data wf schedule last)).atomKind (nextSchedule.atomAt nextLast) = .C)
    (presentations : (MoleculeData.incidence (firstR data wf schedule last)).Definition73AtomBranchPresentationFamily)
    (fixed : Definition73FixedPhaseConfiguration d (MoleculeData.incidence (firstR data wf schedule last)))
    (freeOther : ComplementTopPhase d (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last nextSchedule nextLast)))
    (fixedOther : NextOtherPhase data wf schedule last nextSchedule nextLast d)
    (small : Definition73LinePhaseConfiguration d (MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) {nextSchedule.atomAt nextLast} true))) (clock : ℝ) :
    let top := (allFixedSplit data wf schedule last hlast fixedAreTop).symm
      (fixed, (nextOtherSplit data wf schedule last nextSchedule nextLast hlast fixedAreTop nextTerminal selectedC d).symm (freeOther, fixedOther))
    terminalFreeNativeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations
        (sourceFixedTopInput data wf schedule last fixed) freeOther (clock, small) =
      terminalFreeStepState (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations
        top (clock, lineExtend (terminalFreeLineEmbedding (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal) top small) := by
  dsimp only
  exact free_step_of_native_top (firstR data wf schedule last) (firstRWf data wf schedule last) nextSchedule nextLast nextTerminal presentations
    (sourceFixedTopInput data wf schedule last fixed) freeOther _
    (next_free_native_top_readback data wf schedule last nextSchedule nextLast hlast fixedAreTop
      nextTerminal selectedC fixed freeOther fixedOther) small clock

end
end Boltzmann.Molecule.Section14NextCutFreeNativeInput
