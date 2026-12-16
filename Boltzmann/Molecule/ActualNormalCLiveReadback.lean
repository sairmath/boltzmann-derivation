module

public import Boltzmann.Molecule.ActualNormalCFixedReadback
public import Boltzmann.Molecule.Definition73TerminalOriginalPhaseReadback

/-!
# Actual bottom-C live-history and full incoming readback

The SAME-index owners of the actual free schedule transport its literal
two-owner live updates through the actual line embedding. This identifies
the original growing-live reader of historyExtend, including all empty
lines and the omitted phase, not merely its restricted marginal.

The original terminal decoder then reads the actual pre-last live pair by
the existing causal-history theorem. C2255's geometric input readback now
applies to that actual pair. No history compatibility, anchor equality, cut
reader equation, source equality, or angular-support premise is imposed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCLiveReadback

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open BackwardPrefixSuccessor BackwardSpectatorReconstruction
open LiveLineRestriction
open TerminalOriginalPhaseReadback
open ActualNormalCSourceReadback ActualNormalCPhaseSplit ActualNormalCLastStep
open ActualNormalCBottomAngular ActualNormalCFreeRawAngular
open ActualNormalCWeightedSupport ActualNormalCFixedReadback ActualNormalThreeAngularChart

noncomputable section

/-- Private finite-coordinate calculation, used only in the actual
history-extension induction below. -/
private theorem lineExtend_update {A B : RawIncidence} {d : ℕ}
    (embedding : B.Line ↪ A.Line)
    (top : Definition73LinePhaseConfiguration d A)
    (small : Definition73LinePhaseConfiguration d B)
    (selected : B.Line) (phase : PhasePoint d) :
    Function.update (lineExtend embedding top small) (embedding selected) phase =
      lineExtend embedding top (Function.update small selected phase) := by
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

private theorem bottomToLine_apply {A : RawIncidence} {d : ℕ}
    (ends : A.LineEndWellFormed)
    (bottom : Definition73BottomEndPhaseConfiguration d A) (line : A.Line) :
    definition73BottomEndToLinePhaseMeasurableEquiv ends d bottom line =
      bottom (ends.bottomEndOf line) := by
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : A.Line => PhasePoint d) ends.lineEquivBottomEnd.symm bottom
    (ends.lineEquivBottomEnd line)
  rw [Equiv.symm_apply_apply] at read
  exact read

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed source wf S true)

/-- Complete actual original live readback of the literal free-history
extension, for every prefix count, top, and full free history. The mixed
C/O complement and all original empty-line coordinates are retained. -/
theorem growingLive_historyExtend
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (count : ℕ) (bound : count ≤ (Free).atomCount)
    (top : Definition73LinePhaseConfiguration d (M))
    (history : Definition73GrowingHistoryPrefix d (Free) count) :
    schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations count
      (bound.trans (free_count_le source wf site schedule last))
      (historyExtend (freeLineEmbedding source wf site full kind shape)
        wf.linePathWellFormed freePath count top history) =
      lineExtend (freeLineEmbedding source wf site full kind shape) top
        ((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
          freePath (freePresentations source wf site presentations) count bound history) := by
  let embedding := freeLineEmbedding source wf site full kind shape
  revert history
  revert bound
  induction count with
  | zero =>
      intro bound history
      funext line
      change (bottomExtend embedding wf.linePathWellFormed freePath top history.1)
          (wf.linePathWellFormed.lineEnds.bottomEndOf line) =
        lineExtend embedding top (fun smallLine =>
          history.1 ((freePath).lineEnds.bottomEndOf smallLine)) line
      rw [← bottomToLine_apply wf.linePathWellFormed.lineEnds
        (bottomExtend embedding wf.linePathWellFormed freePath top history.1) line]
      dsimp only [bottomExtend]
      rw [MeasurableEquiv.apply_symm_apply]
      exact congrArg (fun small => lineExtend embedding top small line)
        (funext (bottomToLine_apply (freePath).lineEnds history.1))
  | succ count ih =>
      intro bound history
      let previousBound : count ≤ (Free).atomCount :=
        (Nat.le_succ count).trans bound
      let position : Fin (Free).atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let originalIndex : Fin (M).atomCount :=
        ⟨count, Nat.lt_of_lt_of_le position.isLt (free_count_le source wf site schedule last)⟩
      let owners := actualBottomOwnerPair (freeSchedule source wf site schedule)
        (freePresentations source wf site presentations) position
      have ownerRead := free_prefix_owners source wf site full kind shape
        schedule last presentations position
      have first : embedding owners.1 =
          (actualBottomOwnerPair schedule presentations originalIndex).1 :=
        congrArg Prod.fst ownerRead
      have second : embedding owners.2 =
          (actualBottomOwnerPair schedule presentations originalIndex).2 :=
        congrArg Prod.snd ownerRead
      have previous := ih previousBound (history.1, Fin.init history.2)
      change Function.update
          (Function.update
            (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations count
              (previousBound.trans (free_count_le source wf site schedule last))
              (historyExtend embedding wf.linePathWellFormed freePath count top
                (history.1, Fin.init history.2)))
            (actualBottomOwnerPair schedule presentations originalIndex).1
            (history.2 (Fin.last count)).1.1)
          (actualBottomOwnerPair schedule presentations originalIndex).2
          (history.2 (Fin.last count)).1.2 =
        lineExtend embedding top
          (Function.update
            (Function.update
              ((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
                freePath (freePresentations source wf site presentations) count previousBound
                (history.1, Fin.init history.2))
              owners.1 (history.2 (Fin.last count)).1.1)
            owners.2 (history.2 (Fin.last count)).1.2)
      rw [previous, ← first, ← second, lineExtend_update, lineExtend_update]

/-- The original live reader of the SAME reconstructed pre-last history
is exactly the supplied complete assembled top, not only its free part. -/
theorem reconstructPrefix_live
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :
    schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
      (Free).atomCount (free_count_le source wf site schedule last)
      (reconstructPrefix source wf site full kind shape schedule presentations phase history).2 =
      (reconstructPrefix source wf site full kind shape schedule presentations phase history).1 := by
  let top := (reconstructPrefix source wf site full kind shape
    schedule presentations phase history).1
  let embedding := freeLineEmbedding source wf site full kind shape
  let live := (freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
    freePath (freePresentations source wf site presentations) (Free).atomCount le_rfl history
  change schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
      (Free).atomCount (free_count_le source wf site schedule last)
      (historyExtend embedding wf.linePathWellFormed freePath (Free).atomCount top history) = top
  rw [growingLive_historyExtend source wf site full kind shape schedule last
    presentations (Free).atomCount le_rfl top history]
  have restricted : lineRestrict embedding top = live :=
    lineRestrict_assembleLive source wf site full kind shape live phase
  exact (congrArg (lineExtend embedding top) restricted.symm).trans
    (lineExtend_lineRestrict embedding top top (fun _ _ => rfl))

/-- The existing terminal decoder reads the actual pre-last live pair.
This only specializes the existing original causal-prefix readback and
equal-count history truncation; no new raw chart is introduced. -/
theorem terminalDecode_append_incoming {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (history : Definition73GrowingHistoryPrefix d (M) (Free).atomCount)
    (output : Definition73LocalPhaseTimeOutput d) :
    (presentations site).incomingPhasePair
      (terminalDecode source wf site schedule last presentations
        (definition73GrowingHistoryAppend (Free).atomCount (history, output))).1 =
      siteInput source site presentations
        (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
          (Free).atomCount (free_count_le source wf site schedule last) history) := by
  let index := lastIndex source wf site schedule last
  let next := definition73GrowingHistoryAppend (Free).atomCount (history, output)
  let terminal := definition73GrowingHistoryTruncation
    (Nat.le_of_eq (free_count_succ source wf site schedule last).symm) next
  have truncation :
      definition73GrowingHistoryTruncation (Nat.le_of_lt index.isLt) terminal = history := by
    apply Prod.ext
    · rfl
    · funext earlier
      change Fin.snoc (α := fun _ => Definition73LocalPhaseTimeOutput d)
        history.2 output earlier.castSucc = history.2 earlier
      exact Fin.snoc_castSucc (α := fun _ => Definition73LocalPhaseTimeOutput d)
        output history.2 earlier
  have read := terminalOriginalState_incoming schedule wf.linePathWellFormed
    presentations index terminal
  rw [truncation,
    schedule.definition73CausalHistoryIncomingPhasePair_eq_growingLive] at read
  change (presentations (schedule.atomAt index)).incomingPhasePair
      (terminalDecode source wf site schedule last presentations next).1 =
    siteInput source (schedule.atomAt index) presentations
      (schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
        (Free).atomCount (free_count_le source wf site schedule last) history) at read
  have selected : schedule.atomAt index = site :=
    lastIndex_atom source wf site schedule last
  rw [selected] at read
  exact read

/-- The actual raw decoder's FULL ordered incoming pair, for the SAME
explicitly updated source family used by the angular source identity. -/
theorem rawStepDecode_chosenIncoming
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (phase : PhasePoint d)
    (history : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount)
    (output : Definition73LocalPhaseTimeOutput d) :
    let P := chosenPresentations source wf site full kind shape presentations
    (P site).incomingPhasePair
      (rawStepDecode source wf site full kind shape schedule last P phase history output).1 =
      (freeAnchor source wf site full kind shape schedule P history, phase) := by
  dsimp only
  unfold rawStepDecode
  rw [terminalDecode_append_incoming source wf site schedule last,
    reconstructPrefix_live source wf site full kind shape schedule last]
  exact chosen_siteInput source wf site full kind shape schedule presentations phase history

/-- The original angular restoration's full incoming pair is now a
pointwise identity: literal actual-free first-line anchor and partner phase. -/
theorem restoration_incomingPair
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (pair : AngularVariables d × Definition73AllEdgeRealAssociatedVariables d (Free)) :
    (chosenPresentations source wf site full kind shape presentations site).incomingPhasePair
      (restoration source wf site full kind shape schedule last presentations epsilon pair).1 =
      (rawAnchor source wf site full kind shape pair.2,
        partnerPhase source wf site full kind shape epsilon pair) := by
  dsimp only [restoration, ActualNormalCFreeRawAngular.restore, angularRawDecode]
  rw [rawStepDecode_chosenIncoming]
  simp only [freeAnchor_historyOfRaw, partnerPhase]

/-- The actual fixed child's FULL incoming pair under the same weighted
support as C2263. This removes its remaining first-anchor readback premise;
no assertion is transferred to the unweighted angular/free product. -/
theorem ae_weightedSource_fixedIncoming
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = (M).atomCount)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      ∀ atom : (Fixed).Atom,
        (fixedPresentations source wf site
          (chosenPresentations source wf site full kind shape presentations) atom).incomingPhasePair
          (actualFixedReader source wf site
            (restoration source wf site full kind shape schedule last presentations epsilon pair)).1 =
          (rawAnchor source wf site full kind shape pair.2,
            partnerPhase source wf site full kind shape epsilon pair) := by
  filter_upwards [ae_weightedSource_originalAffectedBondDiagonal source wf site full kind shape
    schedule last presentations hd he] with pair diagonal
  intro atom
  exact (actualFixedReader_phasePairs source wf site
    (chosenPresentations source wf site full kind shape presentations)
    (restoration source wf site full kind shape schedule last presentations epsilon pair)
    diagonal atom).1.trans
      (restoration_incomingPair source wf site full kind shape schedule last presentations epsilon pair)

end

end Boltzmann.Molecule.ActualNormalCLiveReadback
