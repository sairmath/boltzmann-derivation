module

public import Boltzmann.Molecule.ActualTopCFreeHistoryReadback
public import Boltzmann.Molecule.ActualTopCSourceAngular

/-!
# Pointwise complete post-first live and free-bottom readback

The genuine first history reconstructs the entire assembled original
live tuple. Its two owner updates are overwritten by the stored original
top pair, while every spectator/empty line is retained pointwise. The
derived free initial bottom therefore is exactly the supplied bottom.
C2284 identifies the SAME first prefix inside the complete original raw
restoration. No contact support, source law or compatibility is assumed.
This is not yet the geometric actual cut-free bottom correspondence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCPostFirstLive

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCPhaseSplit ActualNormalCBottomAngular
open ActualTopCShiftedSuffix ActualTopCChosenPair ActualTopCFreeRawSource
open ActualTopCFreeHistoryReadback BackwardPrefixBase BackwardPrefixSuccessor
open ActualTopCSourceAngular

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)

/-- The actual original raw restoration retains the COMPLETE first prefix,
not merely its first output/time or its live marginal. -/
theorem restoreRaw_firstPrefix {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    schedule.definition73GrowingHistoryPrefixProjection
        (by have := (schedule.indexOf site).isLt; omega : 1 ≤ (M).atomCount)
        (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed presentations
          (restoreRaw source wf site schedule first presentations earlier raw)) = earlier := by
  apply Prod.ext
  · exact restoreRaw_bottom source wf site schedule first presentations earlier raw
  · funext index
    have zero : index = 0 := by
      apply Fin.ext
      have bounded := index.isLt
      simp only [Fin.val_zero]
      omega
    subst index
    change (presentations (schedule.atomAt (firstIndex source site schedule))).kernelOutputCoordinates
        (restoreRaw source wf site schedule first presentations earlier raw) = earlier.2 0
    rw [firstIndex_atom source site schedule first]
    exact restoreRaw_firstOutput source wf site schedule first presentations earlier raw

/-- Reading the genuine first history restores every assembled original
line phase. Its arbitrary supplied reverse output remains in the earlier
bottom; this theorem does not identify C incoming and outgoing phases. -/
theorem postFirstLive_firstHistory
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    postFirstLive source wf site schedule
        (chosenPresentations source wf site full kind shape presentations)
        (firstHistory source wf site full kind shape bottom phase output) =
      assembleLive source wf site full kind shape
        (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom) phase := by
  let P := chosenPresentations source wf site full kind shape presentations
  let index := firstIndex source site schedule
  let owners := actualBottomOwnerPair schedule P index
  let top := assembleLive source wf site full kind shape
    (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d bottom) phase
  let previous := Function.update
    (Function.update top owners.1 output.2.1) owners.2 output.2.2
  have undo : Function.update (Function.update previous owners.1 (top owners.1))
      owners.2 (top owners.2) = top := by
    funext line
    by_cases second : line = owners.2
    · subst line
      rw [Function.update_self]
    · by_cases firstOwner : line = owners.1
      · subst line
        rw [Function.update_of_ne second, Function.update_self]
      · rw [Function.update_of_ne second, Function.update_of_ne firstOwner]
        dsimp only [previous]
        rw [Function.update_of_ne second, Function.update_of_ne firstOwner]
  have step := schedule.definition73GrowingLivePhaseReader_append
    wf.linePathWellFormed P index (backwardZeroHistory wf.linePathWellFormed previous)
    (actualTopOutputPair schedule P index top, output.1)
  dsimp only [index, firstIndex] at step
  rw [actualZeroLive_backwardZeroHistory] at step
  have decoded := firstHistory_eq_actualDecoder source wf site full kind shape
    schedule first presentations bottom phase output
  dsimp only at decoded
  rw [decoded]
  exact step.trans undo

/-- The complete free initial bottom derived from that same first history
is exactly the supplied actual bottom tuple, including all empty lines. -/
theorem freeInitialBottom_firstHistory
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    freeInitialBottom source wf site full kind shape schedule
        (chosenPresentations source wf site full kind shape presentations)
        (firstHistory source wf site full kind shape bottom phase output) = bottom := by
  let E := definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
  let restriction := LiveLineRestriction.lineRestrict
    (freeLineEmbedding source wf site full kind shape) (d := d)
  have live := postFirstLive_firstHistory source wf site full kind shape
    schedule first presentations bottom phase output
  have read := congrArg (fun tuple : Definition73LinePhaseConfiguration d (M) =>
    E.symm (restriction tuple)) live
  exact read.trans ((congrArg E.symm
    (lineRestrict_assembleLive source wf site full kind shape (E bottom) phase)).trans
      (E.symm_apply_apply bottom))

/-- The actual complete original pair restoration has this very post-first
live tuple when read through its literal original full-history chart. -/
theorem pairRestore_firstLive
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) (phase : PhasePoint d)
    (output : ℝ × (PhasePoint d × PhasePoint d)) :
    let P := chosenPresentations source wf site full kind shape presentations
    postFirstLive source wf site schedule P
        (schedule.definition73GrowingHistoryPrefixProjection
          (by have := (schedule.indexOf site).isLt; omega : 1 ≤ (M).atomCount)
          (definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed P
            (pairRestore source wf site full kind shape schedule first P raw phase output))) =
      assembleLive source wf site full kind shape
        (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
          (definition73BottomEndPhaseRestriction raw.1)) phase := by
  intro P
  unfold pairRestore
  rw [restoreRaw_firstPrefix]
  exact postFirstLive_firstHistory source wf site full kind shape schedule first
    presentations (definition73BottomEndPhaseRestriction raw.1) phase output

/-- The angular producer's genuine C output and signed time instantiate
the pointwise free-bottom readback without replacing either C phase. -/
theorem freeInitialBottom_angularFirstHistory
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free))
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    let anchor := rawAnchor source wf site full kind shape raw
    let phase := ActualTopCAngularVariables.partner epsilon anchor theta
    freeInitialBottom source wf site full kind shape schedule
        (chosenPresentations source wf site full kind shape presentations)
        (firstHistory source wf site full kind shape
          (definition73BottomEndPhaseRestriction raw.1) phase
          (theta.1, definition73SerialOutput .C epsilon (theta.1, (anchor, phase)))) =
      definition73BottomEndPhaseRestriction raw.1 := by
  dsimp only
  exact freeInitialBottom_firstHistory source wf site full kind shape schedule first presentations
    (definition73BottomEndPhaseRestriction raw.1) _ _

end

end Boltzmann.Molecule.ActualTopCPostFirstLive
