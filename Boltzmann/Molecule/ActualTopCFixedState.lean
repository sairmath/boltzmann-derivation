module

public import Boltzmann.Molecule.ActualTopCFreeBottom
public import Boltzmann.Molecule.ActualTopCCopiedAnchor
public import Boltzmann.Molecule.Definition73SingleAtomRawStateExt
public import Boltzmann.Molecule.ActualMixedTwoAnchorReadback

/-!
# Actual fixed raw state and the genuine retained-top C decoder

The complete original first history reads its reverse output as the
incoming pair and its stored top pair as the outgoing pair, with the
unchanged signed clock. Under the SAME original affected-bond diagonal,
these coordinates pass to the actual fixed child. C2287's complete actual
free readback supplies the genuine copied tuple by the existing anchored
theorem. The native decoder is literally the retained-top angular decoder:
same nativePresentations, copiedTop, topSplit and terminalRawChart.
No reader/chart/source equality is assumed, and no C input/output identity
or unweighted AE statement is inferred from a weighted source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCFixedState

open Classical
open RawIncidence.OvSegment GeneralCutPhaseReader
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCPhaseSplit ActualNormalCBottomAngular
open ActualNormalCFixedReadback ActualNormalCNativeState
open ActualTopCChosenPair ActualTopCFreeRawSource ActualTopCFreeHistoryReadback
open ActualTopCSourceAngular ActualTopCNativeGeometry ActualTopCCopiedAnchor
open BackwardPrefixBase BackwardPrefixSuccessor RetainedFixedTopDisintegration
open TerminalFixedTopRawSurface

noncomputable section

/- This private zero-prefix specialization consumes the established causal
incoming reader and growing-live equality; it creates no new decoder. -/
private theorem first_incoming_of_bottom
    {N : RawIncidence} {d : ℕ} (schedule : N.Definition73AtomLinearization)
    (path : N.LinePathWellFormed) (presentations : N.Definition73AtomBranchPresentationFamily)
    (positive : 0 < N.atomCount) (state : Definition73AllEdgeRealAssociatedVariables d N)
    (live : Definition73LinePhaseConfiguration d N)
    (bottom : definition73BottomEndPhaseRestriction state.1 = (backwardZeroHistory path live).1) :
    let index : Fin N.atomCount := ⟨0, positive⟩
    let owners := actualBottomOwnerPair schedule presentations index
    (presentations (schedule.atomAt index)).incomingPhasePair state.1 =
      (live owners.1, live owners.2) := by
  let index : Fin N.atomCount := ⟨0, positive⟩
  let chart := definition73AtomOutputHistoryMeasurableEquiv path presentations (d := d)
  have read := schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix
    path presentations index (chart state)
  rw [chart.symm_apply_apply] at read
  have causal : schedule.definition73CausalHistoryPrefixProjection index (chart state) =
      definition73GrowingHistoryPhaseProjection 0 (backwardZeroHistory path live) := by
    apply Prod.ext
    · exact bottom
    · funext position
      exact Fin.elim0 position
  rw [causal, schedule.definition73CausalHistoryIncomingPhasePair_eq_growingLive,
    actualZeroLive_backwardZeroHistory] at read
  exact read

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S false)

/-- The canonical lawful schedule of the ACTUAL fixed output. -/
def nativeSchedule : (Fixed).Definition73AtomLinearization :=
  (generalCutOutputData_wellFormed source wf S false).parentAcyclic.definition73AtomLinearization

/-- Its literal zero-index atom, as used by the existing retained-top formula. -/
def nativeAtom (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) : (Fixed).Atom :=
  (nativeSchedule source wf site).atomAt
    ⟨0, by rw [fixed_one source wf site shape]; decide⟩

/-- Actual original first-site coordinates: the reverse OUTPUT is the
original incoming pair, while the stored top pair is the original outgoing pair. -/
theorem pairRestore_site_coordinates
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    let P := chosenPresentations source wf site full kind shape presentations
    let state := pairRestore source wf site full kind shape schedule first P raw phase output
    (P site).incomingPhasePair state.1 = output.2 ∧
      (P site).outgoingPhasePair state.1 =
        (rawAnchor source wf site full kind shape raw, phase) ∧
      state.2 site = output.1 := by
  let P := chosenPresentations source wf site full kind shape presentations
  let state := pairRestore source wf site full kind shape schedule first P raw phase output
  let index := firstIndex source site schedule
  let owners := actualBottomOwnerPair schedule P index
  let top := assembleLive source wf site full kind shape
    (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
      (definition73BottomEndPhaseRestriction raw.1)) phase
  let previous := Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2
  have decoded := firstHistory_eq_actualDecoder source wf site full kind shape schedule first
    presentations (definition73BottomEndPhaseRestriction raw.1) phase output
  have bottom := restoreRaw_bottom source wf site schedule first P
    (firstHistory source wf site full kind shape (definition73BottomEndPhaseRestriction raw.1)
      phase output) raw
  have bottomRead : definition73BottomEndPhaseRestriction state.1 =
      (backwardZeroHistory wf.linePathWellFormed previous).1 :=
    bottom.trans (congrArg Prod.fst decoded)
  have inputs := first_incoming_of_bottom schedule wf.linePathWellFormed P index.isLt
    state previous bottomRead
  have distinct := actualBottomOwnerPair_distinct schedule wf.linePathWellFormed P index
  change (P (schedule.atomAt index)).incomingPhasePair state.1 =
    (previous owners.1, previous owners.2) at inputs
  rw [firstIndex_atom source site schedule first] at inputs
  dsimp only [previous] at inputs
  rw [Function.update_of_ne distinct, Function.update_self, Function.update_self] at inputs
  have outputs := restoreRaw_firstOutput source wf site schedule first P
    (firstHistory source wf site full kind shape (definition73BottomEndPhaseRestriction raw.1)
      phase output) raw
  change (P site).kernelOutputCoordinates state =
    ((rawAnchor source wf site full kind shape raw, phase), output.1) at outputs
  exact ⟨inputs, congrArg Prod.fst outputs, congrArg Prod.snd outputs⟩

/-- Both fixed ordered pairs and the signed clock come from the SAME
original restored state through the literal transported native family. -/
theorem actualFixedReader_pairRestore_coordinates
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (pairRestore source wf site full kind shape schedule first
        (chosenPresentations source wf site full kind shape presentations) raw phase output).1)
    (atom : (Fixed).Atom) :
    let p := nativePresentations source wf site full kind shape presentations atom
    let state := actualFixedReader source wf site
      (pairRestore source wf site full kind shape schedule first
        (chosenPresentations source wf site full kind shape presentations) raw phase output)
    p.incomingPhasePair state.1 = output.2 ∧
      p.outgoingPhasePair state.1 = (rawAnchor source wf site full kind shape raw, phase) ∧
      state.2 atom = output.1 := by
  have original := pairRestore_site_coordinates source wf site full kind shape schedule first
    presentations raw phase output
  have pairs := actualFixedReader_phasePairs source wf site
    (chosenPresentations source wf site full kind shape presentations)
    (pairRestore source wf site full kind shape schedule first
      (chosenPresentations source wf site full kind shape presentations) raw phase output) diagonal atom
  exact ⟨pairs.1.trans original.1, pairs.2.trans original.2.1,
    (actualFixedReader_time source wf site _ atom).trans original.2.2⟩

/-- The decoder appearing literally in the existing retained-TOP angular
formula, with actual fixed child, actual copied tuple and actual ordered family. -/
def nativeDecode
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (fixedSchedule : (Fixed).Definition73AtomLinearization)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    Definition73AllEdgeRealAssociatedVariables d (Fixed) :=
  let index : Fin (Fixed).atomCount := ⟨0, by rw [fixed_one source wf site shape]; decide⟩
  let P := nativePresentations source wf site full kind shape presentations
  let owners := actualBottomOwnerPair fixedSchedule P index
  let fixed := copiedTop source wf site full raw
  let firstTop := firstFixedTop source wf site full kind shape schedule first presentations
    (fixedSchedule.atomAt index)
  let top := (topSplit fixedPath).symm (fixed, fun _ : ComplementTopLine fixedPath => phase)
  terminalRawChart fixedSchedule fixedPath P index (fixed_one source wf site shape).symm
    (definition73GrowingHistoryAppend 0
      (backwardZeroHistory fixedPath
        (Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2),
        ((fixed firstTop, phase), output.1)))

/-- All native decoder pair/time coordinates are read from its actual
terminal chart; its C incoming pair remains the supplied reverse output. -/
theorem nativeDecode_coordinates
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (fixedSchedule : (Fixed).Definition73AtomLinearization)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    let index : Fin (Fixed).atomCount := ⟨0, by rw [fixed_one source wf site shape]; decide⟩
    let atom := fixedSchedule.atomAt index
    let p := nativePresentations source wf site full kind shape presentations atom
    let state := nativeDecode source wf site full kind shape schedule first presentations
      fixedSchedule raw phase output
    p.incomingPhasePair state.1 = output.2 ∧
      p.outgoingPhasePair state.1 =
        (copiedTop source wf site full raw
          (firstFixedTop source wf site full kind shape schedule first presentations atom), phase) ∧
      state.2 atom = output.1 := by
  let index : Fin (Fixed).atomCount := ⟨0, by rw [fixed_one source wf site shape]; decide⟩
  let atom := fixedSchedule.atomAt index
  let P := nativePresentations source wf site full kind shape presentations
  let owners := actualBottomOwnerPair fixedSchedule P index
  let fixed := copiedTop source wf site full raw
  let firstTop := firstFixedTop source wf site full kind shape schedule first presentations atom
  let top := (topSplit fixedPath).symm (fixed, fun _ : ComplementTopLine fixedPath => phase)
  let previous := Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2
  let history := definition73GrowingHistoryAppend 0
    (backwardZeroHistory fixedPath previous, ((fixed firstTop, phase), output.1))
  let state := nativeDecode source wf site full kind shape schedule first presentations
    fixedSchedule raw phase output
  have chart := terminalRawChart_coordinates fixedSchedule fixedPath P index
    (fixed_one source wf site shape).symm history
  have bottom : definition73BottomEndPhaseRestriction state.1 =
      (backwardZeroHistory fixedPath previous).1 := congrArg Prod.fst chart
  have inputs := first_incoming_of_bottom fixedSchedule fixedPath P index.isLt state previous bottom
  have distinct := actualBottomOwnerPair_distinct fixedSchedule fixedPath P index
  change (P atom).incomingPhasePair state.1 = (previous owners.1, previous owners.2) at inputs
  dsimp only [previous] at inputs
  rw [Function.update_of_ne distinct, Function.update_self, Function.update_self] at inputs
  have outputs := congrArg
    (fun tuple : Definition73BottomEndPhaseConfiguration d (Fixed) ×
      ((Fixed).Atom → Definition73LocalPhaseTimeOutput d) => tuple.2 atom) chart
  have zero : Fin.cast (fixed_one source wf site shape) (fixedSchedule.indexOf atom) =
      (0 : Fin 1) := by
    apply Fin.ext
    change (fixedSchedule.indexOf (fixedSchedule.atomAt index)).val = 0
    rw [fixedSchedule.indexOf_atomAt]
  change (P atom).kernelOutputCoordinates state =
    history.2 (Fin.cast (fixed_one source wf site shape) (fixedSchedule.indexOf atom)) at outputs
  rw [zero] at outputs
  change (P atom).kernelOutputCoordinates state = ((fixed firstTop, phase), output.1) at outputs
  exact ⟨inputs, congrArg Prod.fst outputs, congrArg Prod.snd outputs⟩

/-- On the SAME restored original diagonal, complete free readback gives
the actual copied first top. This is not an own-free-source AE inference. -/
theorem copied_first_anchor_of_diagonal
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (pairRestore source wf site full kind shape schedule first
        (chosenPresentations source wf site full kind shape presentations) raw phase output).1)
    (atom : (Fixed).Atom) :
    copiedTop source wf site full raw
        (firstFixedTop source wf site full kind shape schedule first presentations atom) =
      rawAnchor source wf site full kind shape raw := by
  let state := pairRestore source wf site full kind shape schedule first
    (chosenPresentations source wf site full kind shape presentations) raw phase output
  let firstTop := firstFixedTop source wf site full kind shape schedule first presentations atom
  have free := ActualTopCFreeBottom.actualFreeReader_pairRestore_of_diagonal
    source wf site full kind shape schedule first presentations raw phase output diagonal
  have copied := ReviewerP814MixedTwoAnchorReadback.anchored_fixed_tuple_eq_actual_reader_of_free_readback
    source wf full S state raw free.symm
  have read := congrArg
    (fun tuple : Definition73FixedPhaseConfiguration d (Fixed) =>
      tuple ⟨firstTop.1.val, firstTop.property⟩) copied
  have outputs := (actualFixedReader_pairRestore_coordinates source wf site full kind shape
    schedule first presentations raw phase output diagonal atom).2.1
  exact read.trans (congrArg Prod.fst outputs)

/-- COMPLETE actual fixed-child raw state equals its native retained-top
decoder on the original diagonal. All four phases and the signed clock agree. -/
theorem actualFixedReader_pairRestore_eq_nativeDecode_of_diagonal
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (fixedSchedule : (Fixed).Definition73AtomLinearization)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (pairRestore source wf site full kind shape schedule first
        (chosenPresentations source wf site full kind shape presentations) raw phase output).1) :
    actualFixedReader source wf site
        (pairRestore source wf site full kind shape schedule first
          (chosenPresentations source wf site full kind shape presentations) raw phase output) =
      nativeDecode source wf site full kind shape schedule first presentations
        fixedSchedule raw phase output := by
  let index : Fin (Fixed).atomCount := ⟨0, by rw [fixed_one source wf site shape]; decide⟩
  let atom := fixedSchedule.atomAt index
  let P := nativePresentations source wf site full kind shape presentations
  have actual := actualFixedReader_pairRestore_coordinates source wf site full kind shape
    schedule first presentations raw phase output diagonal atom
  have native := nativeDecode_coordinates source wf site full kind shape schedule first
    presentations fixedSchedule raw phase output
  have anchor := copied_first_anchor_of_diagonal source wf site full kind shape
    schedule first presentations raw phase output diagonal atom
  apply SingleAtomRawStateExt.rawState_eq_of_singleAtom fixedPath P atom
    (fixed_onlyAtom source wf site shape atom)
  · exact actual.1.trans native.1.symm
  · have anchorPair := congrArg (fun value : PhasePoint d => (value, phase)) anchor
    exact actual.2.1.trans (anchorPair.symm.trans native.2.1.symm)
  · exact actual.2.2.trans native.2.2.symm
  · intro bottom empty
    exact False.elim (fixed_noEmpty source wf site bottom.val empty)

/-- Actual copied-boundary native C angular state in ORIGINAL signed
variables, literally specializing the established retained-top decoder. -/
def nativeState
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (pair : ActualNormalThreeAngularChart.AngularVariables d ×
      Definition73AllEdgeRealAssociatedVariables d (Free)) :
    Definition73AllEdgeRealAssociatedVariables d (Fixed) :=
  let anchor := copiedTop source wf site full pair.2
    (firstFixedTop source wf site full kind shape schedule first presentations
      (nativeAtom source wf site shape))
  let phase := ActualTopCAngularVariables.partner epsilon anchor pair.1
  nativeDecode source wf site full kind shape schedule first presentations
    (nativeSchedule source wf site) pair.2 phase
    (pair.1.1, definition73SerialOutput .C epsilon (pair.1.1, (anchor, phase)))

/-- The genuine actual fixed raw angular reader equals that SAME native
retained-top update, with no supplied copied-anchor or native-chart premise. -/
theorem actualFixedReader_restore_of_diagonal
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (pair : ActualNormalThreeAngularChart.AngularVariables d ×
      Definition73AllEdgeRealAssociatedVariables d (Free))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (ActualTopCSourceAngular.restore source wf site full kind shape schedule first
        (chosenPresentations source wf site full kind shape presentations) epsilon pair.2 pair.1).1) :
    actualFixedReader source wf site
        (ActualTopCSourceAngular.restore source wf site full kind shape schedule first
          (chosenPresentations source wf site full kind shape presentations) epsilon pair.2 pair.1) =
      nativeState source wf site full kind shape schedule first presentations
        epsilon pair := by
  let anchor := rawAnchor source wf site full kind shape pair.2
  let phase := ActualTopCAngularVariables.partner epsilon anchor pair.1
  let output := (pair.1.1, definition73SerialOutput .C epsilon (pair.1.1, (anchor, phase)))
  have copied := copied_first_anchor_of_diagonal source wf site full kind shape schedule first
    presentations pair.2 phase output diagonal (nativeAtom source wf site shape)
  unfold nativeState
  rw [copied]
  exact actualFixedReader_pairRestore_eq_nativeDecode_of_diagonal source wf site full kind shape
    schedule first presentations (nativeSchedule source wf site) pair.2 phase output diagonal

end

end Boltzmann.Molecule.ActualTopCFixedState
