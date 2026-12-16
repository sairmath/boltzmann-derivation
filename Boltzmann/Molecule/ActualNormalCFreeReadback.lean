module

public import Boltzmann.Molecule.ActualNormalCFreeRawAngular
public import Boltzmann.Molecule.ActualNormalCFreeBottom
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport

/-!
# Complete actual free raw-cut readback of the bottom-C restoration

The complete bottom/output/time chart identifies the actual free raw cut
reader with the supplied free raw state. Bottoms use C2258, including empty
lines; previous ordered outputs and real clocks use C2252's SAME schedule
indices and C2253's literal history extension. No reader/alignment equation
is supplied as a premise.

The sole support condition is the EXISTING OriginalAffectedBondDiagonal
of the reconstructed ORIGINAL raw state. Genuine all-atom regular contact
implies it by the existing mixed-C/O support theorem. Nothing here asserts
that an original-source AE predicate holds on an unrelated angular product:
that separate transfer must use the proved C2257 full source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCFreeReadback

open Classical
open RawIncidence.OvSegment GeneralCutPhaseReader GeneralCutOriginalFactors
open GeneralCutRegularContactSupport
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualNormalCSourceReadback ActualNormalCPhaseSplit ActualNormalCLastStep
open ActualNormalCBottomAngular ActualNormalCFreeRawAngular ActualNormalCFreeBottom
open BackwardSpectatorReconstruction RegularJointBackwardAssembly TerminalFixedLine

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed source wf S true)

/-- The ACTUAL original-to-whole-cut-to-free raw reader, not a history
chart substituted for the cut operation. -/
def actualFreeReader {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d (M)) :
    Definition73AllEdgeRealAssociatedVariables d (Free) :=
  generalCutOutputState source wf S true
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S state)

/-- Both ordered outgoing phases and the same signed clock are read at
the literal original atom. Only the existing affected-bond predicate is used. -/
theorem actualFreeReader_outputCoordinates {d : ℕ}
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d (M))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d state.1)
    (atom : (Free).Atom) :
    (freePresentations source wf site presentations atom).kernelOutputCoordinates
      (actualFreeReader source wf site state) =
      (presentations (generalCutOutputAtomEquiv source wf S true atom).val).kernelOutputCoordinates
        state := by
  apply Prod.ext
  · exact (generalCutOutput_phasePairs source wf S true
      (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic S
        presentations)
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S state) atom).2.trans
        (generalCutOriginalBranchPresentation_phasePairs wf.linePathWellFormed wf.parentAcyclic S
          (presentations (generalCutOutputAtomEquiv source wf S true atom).val)
          state.1 diagonal).2
  · rfl

/-- The complete original raw decoder retains the SAME free bottom phase
under the literal old-line embedding. No support condition is needed here. -/
theorem rawStepDecode_retainedBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (output : Definition73LocalPhaseTimeOutput d) (line : (Free).Line) :
    (rawStepDecode source wf site full kind shape schedule last presentations phase history output).1
      (wf.linePathWellFormed.lineEnds.bottomEndOf (outputOldLine source wf S true line)).val =
      history.1 ((freePath).lineEnds.bottomEndOf line) := by
  let originalBottom := wf.linePathWellFormed.lineEnds.bottomEndOf
    (freeLineEmbedding source wf site full kind shape line)
  have read := congrArg
    (fun tuple : Definition73BottomEndPhaseConfiguration d (M) ×
        ((M).Atom → Definition73LocalPhaseTimeOutput d) => tuple.1 originalBottom)
    (terminalDecode_history source wf site schedule last presentations
      (definition73GrowingHistoryAppend (Free).atomCount
        ((reconstructPrefix source wf site full kind shape schedule presentations phase history).2,
          output)))
  change (rawStepDecode source wf site full kind shape schedule last presentations phase history output).1
      originalBottom.val =
    (reconstructPrefix source wf site full kind shape schedule presentations phase history).2.1
      originalBottom at read
  have retained :
      (reconstructPrefix source wf site full kind shape schedule presentations phase history).2.1
        originalBottom = history.1 ((freePath).lineEnds.bottomEndOf line) := by
    have evaluate {N : RawIncidence} (ends : N.LineEndWellFormed)
        (bottom : Definition73BottomEndPhaseConfiguration d N) (owner : N.Line) :
        definition73BottomEndToLinePhaseMeasurableEquiv ends d bottom owner =
          bottom (ends.bottomEndOf owner) := by
      have read := MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : N.Line => PhasePoint d) ends.lineEquivBottomEnd.symm bottom
        (ends.lineEquivBottomEnd owner)
      rw [Equiv.symm_apply_apply] at read
      exact read
    change (reconstructPrefix source wf site full kind shape schedule presentations phase history).2.1
        (wf.linePathWellFormed.lineEnds.bottomEndOf
          (freeLineEmbedding source wf site full kind shape line)) = _
    rw [← evaluate wf.linePathWellFormed.lineEnds
      (reconstructPrefix source wf site full kind shape schedule presentations phase history).2.1
      (freeLineEmbedding source wf site full kind shape line),
      ← evaluate (freePath).lineEnds history.1 line]
    dsimp only [reconstructPrefix, historyExtend, bottomExtend]
    rw [MeasurableEquiv.apply_symm_apply, lineExtend_retained]
  exact read.trans retained

/-- Every retained original atom reads its entire old phase/time output at
the SAME free index; the new site's append cannot modify an earlier entry. -/
theorem rawStepDecode_retainedOutput
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (output : Definition73LocalPhaseTimeOutput d) (atom : (Free).Atom) :
    (presentations (generalCutOutputAtomEquiv source wf S true atom).val).kernelOutputCoordinates
      (rawStepDecode source wf site full kind shape schedule last presentations phase history output) =
      history.2 ((freeSchedule source wf site schedule).indexOf atom) := by
  let originalAtom := (generalCutOutputAtomEquiv source wf S true atom).val
  let position := (freeSchedule source wf site schedule).indexOf atom
  have sameIndex : (schedule.indexOf originalAtom).val = position.val := by
    have same := freeSchedule_originalIndex source wf site schedule last position
    simpa only [position, RawIncidence.Definition73AtomLinearization.atomAt_indexOf]
      using same
  have read := congrArg
    (fun tuple : Definition73BottomEndPhaseConfiguration d (M) ×
        ((M).Atom → Definition73LocalPhaseTimeOutput d) => tuple.2 originalAtom)
    (terminalDecode_history source wf site schedule last presentations
      (definition73GrowingHistoryAppend (Free).atomCount
        ((reconstructPrefix source wf site full kind shape schedule presentations phase history).2,
          output)))
  let originalIndex : Fin ((Free).atomCount + 1) :=
    ⟨(schedule.indexOf originalAtom).val, Nat.lt_of_lt_of_le (schedule.indexOf originalAtom).isLt
      (Nat.le_of_eq (free_count_succ source wf site schedule last).symm)⟩
  have indexEq : originalIndex = position.castSucc := Fin.ext sameIndex
  change (presentations originalAtom).kernelOutputCoordinates
      (rawStepDecode source wf site full kind shape schedule last presentations phase history output) =
    Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d)
      (reconstructPrefix source wf site full kind shape schedule presentations phase history).2.2
      output originalIndex at read
  rw [indexEq, Fin.snoc_castSucc] at read
  simpa only [reconstructPrefix_entry] using read

/-- COMPLETE actual free raw readback: bottoms (including empty lines),
both ordered outgoing phases of every retained atom, and every real clock.
The support premise is the existing original affected-bond diagonal only. -/
theorem actualFreeReader_rawStepDecode_of_diagonal
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (output : Definition73LocalPhaseTimeOutput d)
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (rawStepDecode source wf site full kind shape schedule last presentations phase history output).1) :
    actualFreeReader source wf site
      (rawStepDecode source wf site full kind shape schedule last presentations phase history output) =
      terminalStateMeasurableEquiv (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) history := by
  let decoded := rawStepDecode source wf site full kind shape schedule last presentations
    phase history output
  let chart := definition73AtomOutputHistoryMeasurableEquiv freePath
    (freePresentations source wf site presentations) (d := d)
  have targetHistory :
      chart (terminalStateMeasurableEquiv (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) history) =
        (history.1, fun atom => history.2 ((freeSchedule source wf site schedule).indexOf atom)) :=
    chart.apply_symm_apply
      ((freeSchedule source wf site schedule).definition73GrowingHistoryTerminalMeasurableEquiv.symm
        history)
  apply chart.injective
  rw [targetHistory]
  apply Prod.ext
  · funext bottom
    let line := (Free).lineOfEdge bottom.val
    have originalRead := free_output_bottom source wf site schedule last decoded line
    have retainedRead := rawStepDecode_retainedBottom source wf site full kind shape
      schedule last presentations phase history output line
    have read :
        (actualFreeReader source wf site decoded).1 ((freePath).lineEnds.bottomEndOf line).val =
          history.1 ((freePath).lineEnds.bottomEndOf line) := originalRead.trans retainedRead
    change (actualFreeReader source wf site decoded).1 bottom.val = history.1 bottom
    simpa only [line, RawIncidence.LineEndWellFormed.bottomEndOf_lineOfEdge] using read
  · funext atom
    exact (actualFreeReader_outputCoordinates source wf site presentations decoded diagonal atom).trans
      (rawStepDecode_retainedOutput source wf site full kind shape schedule last presentations
        phase history output atom)

/-- The actual raw-cut free reader of C2257's restoration is the supplied
FULL free raw state. This is not a replacement marginal or an alignment
assumption: the preceding complete chart theorem proves the correspondence. -/
theorem actualFreeReader_restore_of_diagonal
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d)
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (restore source wf site full kind shape schedule last presentations epsilon
        state time omega velocity).1) :
    actualFreeReader source wf site
      (restore source wf site full kind shape schedule last presentations epsilon
        state time omega velocity) = state := by
  let history := freeHistoryOfRaw source wf site schedule presentations state
  let anchor := freeAnchor source wf site full kind shape schedule presentations history
  let phase : PhasePoint d :=
    (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
  let output : Definition73LocalPhaseTimeOutput d :=
    (definition73SerialOutput .C epsilon (time, (anchor, phase)), time)
  exact (actualFreeReader_rawStepDecode_of_diagonal source wf site full kind shape
    schedule last presentations phase history output diagonal).trans
      (decode_freeHistoryOfRaw source wf site schedule presentations state)

/-- Genuine all-atom original regular contact supplies the SAME diagonal
predicate in the mixed C/O case. This is a pointwise support implication;
no original-source AE statement is transferred to an angular product here. -/
theorem actualFreeReader_restore_of_regularContact
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d)
    (regular : ∀ atom : (M).Atom,
      restore source wf site full kind shape schedule last presentations epsilon
        state time omega velocity ∈
          (presentations atom).definition73RegularContactStateSet epsilon) :
    actualFreeReader source wf site
      (restore source wf site full kind shape schedule last presentations epsilon
        state time omega velocity) = state :=
  actualFreeReader_restore_of_diagonal source wf site full kind shape schedule last
    presentations epsilon state time omega velocity
    (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed S d presentations epsilon
      (restore source wf site full kind shape schedule last presentations epsilon
        state time omega velocity) regular)

end

end Boltzmann.Molecule.ActualNormalCFreeReadback
