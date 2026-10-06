module

public import Boltzmann.Molecule.ActualNormalCFirstSchedule
public import Boltzmann.Molecule.Definition73BackwardPrefixFutureJoint
public import Boltzmann.Molecule.Definition73GrowingHistorySuffixRetention

/-!
# Actual first-C shifted history reconstruction and aligned append fiber

The original one-entry prefix remains an explicit parameter. Reconstruction
keeps its complete original bottom tuple and its first ordered output/time,
then prepends that entry to the actual free child's full output history.
The free initial bottom is constructed from the original post-first live
reader through the existing literal line embedding and bottom/line chart.

The full live reader, not just its restriction, commutes with reconstruction
at every shifted count. The actual next growing-history kernel is then the
pushforward of the genuine free step by this complete reconstruction. Its
time and every spectator/empty line remain present. No source identity,
compatibility premise, mass-one claim, all-C complement or angular decoder
is supplied. This is the aligned step for the existing start=1 suffix.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCShiftedSuffix

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNormalCSourceReadback ActualNormalCFirstSchedule
open BackwardPrefixBase BackwardPrefixSuccessor BackwardSpectatorReconstruction
open LiveLineRestriction
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem lineExtend_update {A B : RawIncidence} {d : ℕ}
    (embedding : B.Line ↪ A.Line)
    (live : Definition73LinePhaseConfiguration d A)
    (small : Definition73LinePhaseConfiguration d B)
    (selected : B.Line) (phase : PhasePoint d) :
    Function.update (lineExtend embedding live small) (embedding selected) phase =
      lineExtend embedding live (Function.update small selected phase) := by
  funext line
  by_cases present : line ∈ Set.range embedding
  · obtain ⟨smallLine, rfl⟩ := present
    by_cases same : smallLine = selected
    · subst smallLine
      rw [Function.update_self, lineExtend_retained, Function.update_self]
    · have different : embedding smallLine ≠ embedding selected :=
        fun equal => same (embedding.injective equal)
      rw [Function.update_of_ne different, lineExtend_retained,
        lineExtend_retained, Function.update_of_ne same]
  · have different : line ≠ embedding selected := by
      rintro rfl
      exact present ⟨selected, rfl⟩
    rw [Function.update_of_ne different, lineExtend_omitted _ _ _ _ present,
      lineExtend_omitted _ _ _ _ present]

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)

/-- Preserve the original bottom block and first full output/time, followed
by each literal free output/time at its shifted schedule position. -/
def prependHistory {d : ℕ} (count : ℕ)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (history : Definition73GrowingHistoryPrefix d (Free) count) :
    Definition73GrowingHistoryPrefix d (M) (count + 1) :=
  (earlier.1, Fin.cons (earlier.2 0) history.2)

/-- Literal coordinates show that no original bottom or stored time is
replaced by a current phase or a default future value. -/
theorem prependHistory_coordinates {d : ℕ} (count : ℕ)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (history : Definition73GrowingHistoryPrefix d (Free) count) :
    (prependHistory source wf site count earlier history).1 = earlier.1 ∧
      (prependHistory source wf site count earlier history).2 0 = earlier.2 0 ∧
      ∀ index : Fin count,
        (prependHistory source wf site count earlier history).2 index.succ = history.2 index := by
  exact ⟨rfl, rfl, fun _ => rfl⟩

theorem measurable_prependHistory {d : ℕ} (count : ℕ) :
    Measurable (fun pair : Definition73GrowingHistoryPrefix d (M) 1 ×
        Definition73GrowingHistoryPrefix d (Free) count =>
      prependHistory source wf site count pair.1 pair.2) := by
  apply Measurable.prodMk
  · exact measurable_fst.comp measurable_fst
  · apply measurable_pi_lambda
    intro index
    cases index using Fin.cases with
    | zero =>
        change Measurable (fun pair : Definition73GrowingHistoryPrefix d (M) 1 ×
          Definition73GrowingHistoryPrefix d (Free) count => pair.1.2 0)
        fun_prop
    | succ index =>
        change Measurable (fun pair : Definition73GrowingHistoryPrefix d (M) 1 ×
          Definition73GrowingHistoryPrefix d (Free) count => pair.2.2 index)
        fun_prop

theorem prependHistory_zero {d : ℕ}
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (history : Definition73GrowingHistoryPrefix d (Free) 0) :
    prependHistory source wf site 0 earlier history = earlier := by
  apply Prod.ext
  · rfl
  · funext index
    have same : index = 0 := by
      apply Fin.ext
      have bounded := index.isLt
      simp only [Fin.val_zero]
      omega
    subst index
    rfl

theorem prependHistory_append {d : ℕ} (count : ℕ)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (history : Definition73GrowingHistoryPrefix d (Free) count)
    (output : Definition73LocalPhaseTimeOutput d) :
    prependHistory source wf site (count + 1) earlier
        (definition73GrowingHistoryAppend count (history, output)) =
      definition73GrowingHistoryAppend (count + 1)
        (prependHistory source wf site count earlier history, output) := by
  apply Prod.ext
  · rfl
  · exact Fin.cons_snoc_eq_snoc_cons (earlier.2 0) history.2 output

/-- The complete original live tuple after its retained first entry. -/
def postFirstLive {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1) :
    Definition73LinePhaseConfiguration d (M) :=
  schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations 1
    (by have bounded := (schedule.indexOf site).isLt; omega) earlier

/-- The free starting bottom is derived, not supplied by a compatibility
equation. Every actual retained line, including empty lines, is used. -/
def freeInitialBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1) :
    Definition73BottomEndPhaseConfiguration d (Free) :=
  (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).symm
    (lineRestrict (freeLineEmbedding source wf site full kind shape)
      (postFirstLive source wf site schedule presentations earlier))

theorem measurable_freeInitialBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (freeInitialBottom source wf site full kind shape (d := d)
      schedule presentations) :=
  (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).symm.measurable.comp
    ((measurable_lineRestrict (freeLineEmbedding source wf site full kind shape)).comp
      (schedule.measurable_definition73GrowingLivePhaseReader
        wf.linePathWellFormed presentations 1
        (by have bounded := (schedule.indexOf site).isLt; omega)))

/-- Full shifted live readback for every complete free output prefix. The
original first entry/bottom and all omitted spectators remain explicit. -/
theorem growingLive_prependHistory
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (count : ℕ) (bound : count ≤ (Free).atomCount)
    (outputs : Fin count → Definition73LocalPhaseTimeOutput d) :
    let bottom := freeInitialBottom source wf site full kind shape schedule presentations earlier
    schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
        (count + 1) (by
          have total := free_atomCount_succ source wf site schedule first
          omega)
        (prependHistory source wf site count earlier (bottom, outputs)) =
      lineExtend (freeLineEmbedding source wf site full kind shape)
        (postFirstLive source wf site schedule presentations earlier)
        ((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
          freePath (freePresentations source wf site presentations) count bound (bottom, outputs)) := by
  let embedding := freeLineEmbedding source wf site full kind shape
  let live := postFirstLive source wf site schedule presentations earlier
  let bottom := freeInitialBottom source wf site full kind shape schedule presentations earlier
  dsimp only
  revert outputs
  revert bound
  induction count with
  | zero =>
      intro bound outputs
      rw [prependHistory_zero, actualZeroLive_eq_reindex]
      change live = lineExtend embedding live
        ((definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d)
          ((definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).symm
            (lineRestrict embedding live)))
      rw [MeasurableEquiv.apply_symm_apply]
      exact (lineExtend_lineRestrict embedding live live (fun _ _ => rfl)).symm
  | succ count ih =>
      intro bound outputs
      let previousBound : count ≤ (Free).atomCount := (Nat.le_succ count).trans bound
      let position : Fin (Free).atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let originalIndex := shiftedIndex source wf site schedule first position
      let owners := actualBottomOwnerPair (freeSchedule source wf site schedule)
        (freePresentations source wf site presentations) position
      have ownerRead := free_tail_owners source wf site full kind shape schedule first
        presentations position
      have firstOwner : embedding owners.1 =
          (actualBottomOwnerPair schedule presentations originalIndex).1 :=
        congrArg Prod.fst ownerRead
      have secondOwner : embedding owners.2 =
          (actualBottomOwnerPair schedule presentations originalIndex).2 :=
        congrArg Prod.snd ownerRead
      have historyAppend : (bottom, outputs) =
          definition73GrowingHistoryAppend count
            ((bottom, Fin.init outputs), outputs (Fin.last count)) := by
        apply Prod.ext
        · rfl
        · exact (Fin.snoc_init_self outputs).symm
      rw [historyAppend, prependHistory_append]
      have originalAppend := schedule.definition73GrowingLivePhaseReader_append
        wf.linePathWellFormed presentations originalIndex
        (prependHistory source wf site count earlier (bottom, Fin.init outputs))
        (outputs (Fin.last count))
      dsimp only [originalIndex, shiftedIndex, position] at originalAppend
      rw [originalAppend]
      have freeAppend :=
        (freeSchedule source wf site schedule).definition73GrowingLivePhaseReader_append
          freePath (freePresentations source wf site presentations) position
          (bottom, Fin.init outputs) (outputs (Fin.last count))
      dsimp only [position] at freeAppend
      rw [freeAppend]
      have previous := ih previousBound (Fin.init outputs)
      change Function.update
          (Function.update
            (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
              (count + 1) _
              (prependHistory source wf site count earlier (bottom, Fin.init outputs)))
            (actualBottomOwnerPair schedule presentations originalIndex).1
            (outputs (Fin.last count)).1.1)
          (actualBottomOwnerPair schedule presentations originalIndex).2
          (outputs (Fin.last count)).1.2 =
        lineExtend embedding live
          (Function.update
            (Function.update
              ((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
                freePath (freePresentations source wf site presentations) count previousBound
                (bottom, Fin.init outputs))
              owners.1 (outputs (Fin.last count)).1.1)
            owners.2 (outputs (Fin.last count)).1.2)
      rw [previous, ← firstOwner, ← secondOwner, lineExtend_update, lineExtend_update]

/-- The genuine local output/time law at original position i+1 is the
actual free law at i, not an assumed owner/kernel alignment. -/
theorem growingLocal_prependHistory
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (position : Fin (Free).atomCount) (epsilon : ℝ)
    (outputs : Fin position.val → Definition73LocalPhaseTimeOutput d) :
    let history := (freeInitialBottom source wf site full kind shape
      schedule presentations earlier, outputs)
    schedule.definition73GrowingHistoryLocalKernel wf.linePathWellFormed presentations
        (shiftedIndex source wf site schedule first position) epsilon
        (prependHistory source wf site position.val earlier history) =
      (freeSchedule source wf site schedule).definition73GrowingHistoryLocalKernel
        freePath (freePresentations source wf site presentations) position epsilon history := by
  dsimp only
  simp only [RawIncidence.Definition73AtomLinearization.definition73GrowingHistoryLocalKernel,
    RawIncidence.Definition73AtomLinearization.definition73CausalHistoryPrefixKernel,
    Kernel.comap_apply]
  rw [schedule.definition73CausalHistoryIncomingPhasePair_eq_growingLive,
    (freeSchedule source wf site schedule).definition73CausalHistoryIncomingPhasePair_eq_growingLive]
  dsimp only [shiftedIndex]
  rw [growingLive_prependHistory source wf site full kind shape schedule first presentations
    earlier position.val (Nat.le_of_lt position.isLt) outputs]
  have kinds := free_tail_kind source wf site schedule first position
  dsimp only [shiftedIndex] at kinds
  rw [kinds]
  have owners := free_tail_owners source wf site full kind shape schedule first presentations position
  have firstOwner := congrArg Prod.fst owners
  have secondOwner := congrArg Prod.snd owners
  dsimp only [actualBottomOwnerPair, shiftedIndex] at firstOwner secondOwner
  rw [← firstOwner, ← secondOwner, lineExtend_retained, lineExtend_retained]

/-- COMPLETE append-fiber equality for the actual shifted step. The map
retains the first original output/time and original bottom labels, so an
arbitrary test of the entire resulting original prefix may be used. -/
theorem growingStep_prependHistory
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (position : Fin (Free).atomCount) (epsilon : ℝ)
    (outputs : Fin position.val → Definition73LocalPhaseTimeOutput d) :
    let history := (freeInitialBottom source wf site full kind shape
      schedule presentations earlier, outputs)
    schedule.definition73GrowingHistoryStepKernel wf.linePathWellFormed presentations
        (shiftedIndex source wf site schedule first position) epsilon
        (prependHistory source wf site position.val earlier history) =
      ((freeSchedule source wf site schedule).definition73GrowingHistoryStepKernel
        freePath (freePresentations source wf site presentations) position epsilon history).map
          (prependHistory source wf site (position.val + 1) earlier) := by
  dsimp only
  let history : Definition73GrowingHistoryPrefix d (Free) position.val :=
    (freeInitialBottom source wf site full kind shape schedule presentations earlier, outputs)
  have hrestore : Measurable (prependHistory source wf site (position.val + 1) earlier) :=
    (measurable_prependHistory source wf site (position.val + 1)).comp
      (f := fun state : Definition73GrowingHistoryPrefix d (Free) (position.val + 1) =>
        (earlier, state)) (measurable_const.prodMk measurable_id)
  have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend position.val (history, output)) :=
    (measurable_definition73GrowingHistoryAppend position.val).comp
      (measurable_const.prodMk measurable_id)
  rw [schedule.definition73GrowingHistoryStepKernel_apply,
    (freeSchedule source wf site schedule).definition73GrowingHistoryStepKernel_apply,
    growingLocal_prependHistory source wf site full kind shape schedule first presentations
      earlier position epsilon outputs,
    Measure.map_map hrestore happend]
  apply congrArg (fun reader : Definition73LocalPhaseTimeOutput d →
      Definition73GrowingHistoryPrefix d (M) (position.val + 1 + 1) =>
    ((freeSchedule source wf site schedule).definition73GrowingHistoryLocalKernel
      freePath (freePresentations source wf site presentations) position epsilon history).map reader)
  funext output
  exact (prependHistory_append source wf site position.val earlier history output).symm

end

end Boltzmann.Molecule.ActualTopCShiftedSuffix
