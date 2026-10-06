module

public import Boltzmann.Estimates.Prop1217ActualChoiceOneNormalPairCurrentSource
public import Boltzmann.Estimates.Prop1217ActualChoiceOneNormalOTwoCurrentBudget
public import Boltzmann.Molecule.ActualTopCFreeBottom
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# CURRENT top C-Two through its genuine first reverse fiber

The actual co-singleton Two geometry supplies a bijection of all original
and free lines, including every empty component. The top bond orientation
produces a first-site schedule. Its complete future is the actual free
contact word. The original first output, incoming bottom and signed time
remain in the literal original history decoder.

The volume change has no extra phase coordinate: it is the actual old-line
bijection with scalar one. The complete current source is paired with the
same independently constructed free source and the actual backward-first
kernel. No current-source identity, reader success or native own-volume
substitution is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputNormalization
open TerminalFixedLine GeneralCutOutputKernelComposition GeneralCutRawStateRecovery
open ActualNativeFreeSpine ActualNativeKeptFreeReadback
open ActualNormalCSourceReadback ActualNormalCFirstSchedule
open ActualNormalCFreeRawAngular ActualNormalCFreeReadback
open ActualTopCShiftedSuffix ActualTopCFreeRawSource ActualTopCFreeHistoryReadback
open ActualTopCPostFirstLive ActualTopCFreeBottom
open ActualRecoveredClockCapDescent
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixJoint BackwardPrefixReadback
open BackwardSpectatorReconstruction LiveLineRestriction LiveLineJointReversal
open GrowingHistorySuffixFactorization GrowingHistorySuffixRetention
open GrowingPrefixForwardJoint BackwardPrefixFutureJoint RegularJointBackwardAssembly
open CollisionJointReversal
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open scoped ENNReal

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed source wf S true)
local notation "fwf" => generalCutOutputData_wellFormed source wf S true

private def topTwoLineEquiv
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) : (Free).Line ≃ (M).Line :=
  (q1217_actual_normal_c_two_current_line_geometry source wf site full kind shape).choose

private theorem topTwoLineEquiv_read
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (line : (Free).Line) :
    topTwoLineEquiv source wf site full kind shape line = outputOldLine source wf S true line :=
  (q1217_actual_normal_c_two_current_line_geometry source wf site full kind shape).choose_spec.1 line

private def topTwoLineEmbedding
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) : (Free).Line ↪ (M).Line :=
  (topTwoLineEquiv source wf site full kind shape).toEmbedding

private theorem topTwoLineEmbedding_read
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (line : (Free).Line) :
    topTwoLineEmbedding source wf site full kind shape line = outputOldLine source wf S true line :=
  topTwoLineEquiv_read source wf site full kind shape line

private theorem top_two_exists_first_schedule
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (top : ∀ port : (M).Port, (M).portAtom port = site →
      (M).edgeForm ((M).portEdge port) = .bond → (M).portSide port = .top) :
    ∃ schedule : (M).Definition73AtomLinearization, (schedule.indexOf site).val = 0 := by
  obtain ⟨_e, _read, side, schedule, bonds, _last, first⟩ :=
    q1217_actual_normal_c_two_current_line_geometry source wf site full kind shape
  have twoPorts : ((M).portsAtAtomOnSide site side).card = 2 := by
    cases side with
    | top => exact (M).card_topPortsAt wf.atomsHaveTwoTopPorts site
    | bottom => exact (M).card_bottomPortsAt wf.atomsHaveTwoBottomPorts site
  obtain ⟨port, member⟩ := Finset.card_pos.mp (by omega : 0 < ((M).portsAtAtomOnSide site side).card)
  have data := ((M).mem_portsAtAtomOnSide site side port).mp member
  have actual : side = .top := data.2.symm.trans (top port data.1 ((bonds port data.1).mpr data.2))
  exact ⟨schedule, first actual⟩

private theorem top_two_tail_owners
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (position : Fin (Free).atomCount) :
    let owners := actualBottomOwnerPair (freeSchedule source wf site schedule)
      (freePresentations source wf site presentations) position
    (topTwoLineEmbedding source wf site full kind shape owners.1,
      topTwoLineEmbedding source wf site full kind shape owners.2) =
      actualBottomOwnerPair schedule presentations (shiftedIndex source wf site schedule first position) := by
  dsimp only
  rw [topTwoLineEmbedding_read, topTwoLineEmbedding_read]
  have owners := outputOldLine_originalPresentation_bottomOwners source wf S true presentations
    ((freeSchedule source wf site schedule).atomAt position)
  dsimp only at owners
  rw [ActualNormalCFirstSchedule.freeSchedule_originalAtom source wf site schedule first] at owners
  simpa only [freePresentations, actualBottomOwnerPair] using owners

private theorem top_two_lineExtend_update {A B : RawIncidence} {d : ℕ}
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

private def topTwoInitialBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1) :
    Definition73BottomEndPhaseConfiguration d (Free) :=
  (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).symm
    (lineRestrict (topTwoLineEmbedding source wf site full kind shape)
      (postFirstLive source wf site schedule presentations earlier))

private theorem measurable_topTwoInitialBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (topTwoInitialBottom source wf site full kind shape (d := d)
      schedule presentations) :=
  (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).symm.measurable.comp
    ((measurable_lineRestrict (topTwoLineEmbedding source wf site full kind shape)).comp
      (schedule.measurable_definition73GrowingLivePhaseReader
        wf.linePathWellFormed presentations 1
        (by have bounded := (schedule.indexOf site).isLt; omega)))

/-- Full shifted live readback for every complete free output prefix. The
original first entry/bottom and all omitted spectators remain explicit. -/
private theorem top_two_growingLive_prependHistory
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (count : ℕ) (bound : count ≤ (Free).atomCount)
    (outputs : Fin count → Definition73LocalPhaseTimeOutput d) :
    let bottom := topTwoInitialBottom source wf site full kind shape schedule presentations earlier
    schedule.definition73GrowingLivePhaseReader wf.linePathWellFormed presentations
        (count + 1) (by
          have total := free_atomCount_succ source wf site schedule first
          omega)
        (prependHistory source wf site count earlier (bottom, outputs)) =
      lineExtend (topTwoLineEmbedding source wf site full kind shape)
        (postFirstLive source wf site schedule presentations earlier)
        ((freeSchedule source wf site schedule).definition73GrowingLivePhaseReader
          freePath (freePresentations source wf site presentations) count bound (bottom, outputs)) := by
  let embedding := topTwoLineEmbedding source wf site full kind shape
  let live := postFirstLive source wf site schedule presentations earlier
  let bottom := topTwoInitialBottom source wf site full kind shape schedule presentations earlier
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
      have ownerRead := top_two_tail_owners source wf site full kind shape schedule first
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
      rw [previous, ← firstOwner, ← secondOwner, top_two_lineExtend_update, top_two_lineExtend_update]

/-- The genuine local output/time law at original position i+1 is the
actual free law at i, not an assumed owner/kernel alignment. -/
private theorem top_two_growingLocal_prependHistory
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (position : Fin (Free).atomCount) (epsilon : ℝ)
    (outputs : Fin position.val → Definition73LocalPhaseTimeOutput d) :
    let history := (topTwoInitialBottom source wf site full kind shape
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
  rw [top_two_growingLive_prependHistory source wf site full kind shape schedule first presentations
    earlier position.val (Nat.le_of_lt position.isLt) outputs]
  have kinds := free_tail_kind source wf site schedule first position
  dsimp only [shiftedIndex] at kinds
  rw [kinds]
  have owners := top_two_tail_owners source wf site full kind shape schedule first presentations position
  have firstOwner := congrArg Prod.fst owners
  have secondOwner := congrArg Prod.snd owners
  dsimp only [actualBottomOwnerPair, shiftedIndex] at firstOwner secondOwner
  rw [← firstOwner, ← secondOwner, lineExtend_retained, lineExtend_retained]

/-- COMPLETE append-fiber equality for the actual shifted step. The map
retains the first original output/time and original bottom labels, so an
arbitrary test of the entire resulting original prefix may be used. -/
private theorem top_two_growingStep_prependHistory
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (position : Fin (Free).atomCount) (epsilon : ℝ)
    (outputs : Fin position.val → Definition73LocalPhaseTimeOutput d) :
    let history := (topTwoInitialBottom source wf site full kind shape
      schedule presentations earlier, outputs)
    schedule.definition73GrowingHistoryStepKernel wf.linePathWellFormed presentations
        (shiftedIndex source wf site schedule first position) epsilon
        (prependHistory source wf site position.val earlier history) =
      ((freeSchedule source wf site schedule).definition73GrowingHistoryStepKernel
        freePath (freePresentations source wf site presentations) position epsilon history).map
          (prependHistory source wf site (position.val + 1) earlier) := by
  dsimp only
  let history : Definition73GrowingHistoryPrefix d (Free) position.val :=
    (topTwoInitialBottom source wf site full kind shape schedule presentations earlier, outputs)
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
    top_two_growingLocal_prependHistory source wf site full kind shape schedule first presentations
      earlier position epsilon outputs,
    Measure.map_map hrestore happend]
  apply congrArg (fun reader : Definition73LocalPhaseTimeOutput d →
      Definition73GrowingHistoryPrefix d (M) (position.val + 1 + 1) =>
    ((freeSchedule source wf site schedule).definition73GrowingHistoryLocalKernel
      freePath (freePresentations source wf site presentations) position epsilon history).map reader)
  funext output
  exact (prependHistory_append source wf site position.val earlier history output).symm
private theorem top_two_growingStep_map_equalIndex {A : RawIncidence} {d : ℕ}
    (schedule : A.Definition73AtomLinearization) (path : A.LinePathWellFormed)
    (presentations : A.Definition73AtomBranchPresentationFamily)
    (index other : Fin A.atomCount) (same : index.val = other.val)
    (epsilon : ℝ) (history : Definition73GrowingHistoryPrefix d A index.val) :
    (schedule.definition73GrowingHistoryStepKernel path presentations index epsilon history).map
        (definition73GrowingHistoryTruncation
          (Nat.add_le_add_right (Nat.le_of_eq same.symm) 1)) =
      schedule.definition73GrowingHistoryStepKernel path presentations other epsilon
        (definition73GrowingHistoryTruncation (Nat.le_of_eq same.symm) history) := by
  have equal : index = other := Fin.ext same
  subst other
  simp only [definition73GrowingHistoryTruncation_self, Measure.map_id, id_eq]

private theorem top_two_ae_freePrefix_bottom {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (bound : count ≤ (Free).atomCount)
    (bottom : Definition73BottomEndPhaseConfiguration d (Free)) :
    ∀ᵐ history ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
      freePath (freePresentations source wf site presentations) epsilon count bound bottom,
      history.1 = bottom := by
  letI : StandardBorelSpace (PhasePoint d) := inferInstance
  letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d (Free)) :=
    StandardBorelSpace.pi_countable
  revert bound
  induction count with
  | zero =>
      intro bound
      rw [(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel_zero,
        Kernel.deterministic_apply]
      exact (ae_dirac_iff
        (measurableSet_eq_fun measurable_fst measurable_const)).mpr rfl
  | succ count ih =>
      intro bound
      rw [(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel_succ]
      apply Kernel.ae_comp_of_ae_ae
        (measurableSet_eq_fun measurable_fst measurable_const)
      filter_upwards [ih (by omega)] with middle retainedBottom
      filter_upwards [ae_growingHistoryStepKernel_truncate
        (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) ⟨count, by omega⟩ epsilon
        (Nat.zero_le count) middle] with later retainedPrefix
      exact (congrArg Prod.fst retainedPrefix).trans retainedBottom

/-- Exact map identity for the COMPLETE original suffix. The map on the
left only reconciles 1+count with count+1. The right reconstructs the same
original first entry/bottom around the genuine free-child history source.
No contact mass, earlier history, real time or empty line is discarded. -/
private theorem top_two_growingSuffix_map_eq_freePrefix
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (count : ℕ) (bound : count ≤ (Free).atomCount)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1) :
    (growingHistorySuffixKernel schedule wf.linePathWellFormed presentations epsilon 1 count
      (by have total := free_atomCount_succ source wf site schedule first; omega) earlier).map
        (definition73GrowingHistoryTruncation
          (Nat.le_of_eq (Nat.add_comm count 1))) =
      ((freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
        freePath (freePresentations source wf site presentations) epsilon count bound
        (topTwoInitialBottom source wf site full kind shape schedule presentations earlier)).map
          (prependHistory source wf site count earlier) := by
  let bottom := topTwoInitialBottom source wf site full kind shape schedule presentations earlier
  have measurable_prepend (n : ℕ) :
      Measurable (prependHistory source wf site (d := d) n earlier) :=
    (measurable_prependHistory source wf site n).comp
      (f := fun history : Definition73GrowingHistoryPrefix d (Free) n => (earlier, history))
      (measurable_const.prodMk measurable_id)
  revert bound
  induction count with
  | zero =>
      intro bound
      rw [growingHistorySuffixKernel_zero, Kernel.id_apply,
        definition73GrowingHistoryTruncation_self, Measure.map_id,
        (freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel_zero,
        Kernel.deterministic_apply, Measure.map_dirac' (measurable_prepend 0),
        prependHistory_zero]
  | succ count ih =>
      intro bound
      let previousBound : count ≤ (Free).atomCount := (Nat.le_succ count).trans bound
      let position : Fin (Free).atomCount := ⟨count, Nat.lt_of_succ_le bound⟩
      let originalIndex : Fin (M).atomCount := ⟨1 + count, by
        have total := free_atomCount_succ source wf site schedule first
        omega⟩
      let alignedIndex := shiftedIndex source wf site schedule first position
      let originalPast := growingHistorySuffixKernel (d := d)
        schedule wf.linePathWellFormed presentations epsilon 1 count (by
          have total := free_atomCount_succ source wf site schedule first
          omega)
      let freePast := (freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
        (d := d) freePath (freePresentations source wf site presentations) epsilon count previousBound
      let originalStep := schedule.definition73GrowingHistoryStepKernel
        (d := d) wf.linePathWellFormed presentations originalIndex epsilon
      let alignedStep := schedule.definition73GrowingHistoryStepKernel
        (d := d) wf.linePathWellFormed presentations alignedIndex epsilon
      let freeStep := (freeSchedule source wf site schedule).definition73GrowingHistoryStepKernel
        (d := d) freePath (freePresentations source wf site presentations) position epsilon
      let reindex : Definition73GrowingHistoryPrefix d (M) (1 + count) →
          Definition73GrowingHistoryPrefix d (M) (count + 1) :=
        definition73GrowingHistoryTruncation (Nat.le_of_eq (Nat.add_comm count 1))
      let reindexNext : Definition73GrowingHistoryPrefix d (M) (1 + (count + 1)) →
          Definition73GrowingHistoryPrefix d (M) (count + 1 + 1) :=
        definition73GrowingHistoryTruncation (Nat.le_of_eq (Nat.add_comm (count + 1) 1))
      let restore := prependHistory source wf site (d := d) count earlier
      let restoreNext := prependHistory source wf site (d := d) (count + 1) earlier
      have hreindex : Measurable reindex := measurable_definition73GrowingHistoryTruncation _
      have hreindexNext : Measurable reindexNext := measurable_definition73GrowingHistoryTruncation _
      have hrestore : Measurable restore := measurable_prepend count
      have hrestoreNext : Measurable restoreNext := measurable_prepend (count + 1)
      have previous := ih previousBound
      change (originalPast earlier).map reindex = (freePast bottom).map restore at previous
      rw [growingHistorySuffixKernel_succ,
        (freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel_succ]
      change ((originalStep ∘ₖ originalPast) earlier).map reindexNext =
        ((freeStep ∘ₖ freePast) bottom).map restoreNext
      apply Measure.ext_of_lintegral _
      intro Q hQ
      rw [lintegral_map hQ hreindexNext, lintegral_map hQ hrestoreNext]
      refine (Kernel.lintegral_comp originalStep originalPast earlier
        (hQ.comp hreindexNext)).trans ?_
      refine Eq.trans ?_ (Kernel.lintegral_comp freeStep freePast bottom
        (hQ.comp hrestoreNext)).symm
      let H : Definition73GrowingHistoryPrefix d (M) (count + 1) → ℝ≥0∞ :=
        fun history => ∫⁻ later, Q later ∂alignedStep history
      have hH : Measurable H := hQ.lintegral_kernel (κ := alignedStep)
      have reindexedStep (history : Definition73GrowingHistoryPrefix d (M) (1 + count)) :
          (∫⁻ later, Q (reindexNext later) ∂originalStep history) = H (reindex history) := by
        refine (lintegral_map (μ := originalStep history) hQ hreindexNext).symm.trans ?_
        have same : originalIndex.val = alignedIndex.val := by
          change 1 + count = count + 1
          omega
        have transported := top_two_growingStep_map_equalIndex schedule wf.linePathWellFormed
          presentations originalIndex alignedIndex same epsilon history
        change (originalStep history).map reindexNext = alignedStep (reindex history) at transported
        rw [transported]
        rfl
      calc
        _ = ∫⁻ history, H (reindex history) ∂originalPast earlier :=
          lintegral_congr reindexedStep
        _ = ∫⁻ history, H history ∂(originalPast earlier).map reindex :=
          (lintegral_map hH hreindex).symm
        _ = ∫⁻ history, H history ∂(freePast bottom).map restore := by rw [previous]
        _ = ∫⁻ history, H (restore history) ∂freePast bottom :=
          lintegral_map hH hrestore
        _ = _ := by
          apply lintegral_congr_ae
          filter_upwards [top_two_ae_freePrefix_bottom source wf site schedule presentations epsilon
            count previousBound bottom] with history retainedBottom
          have canonical : (bottom, history.2) = history :=
            Prod.ext retainedBottom.symm rfl
          have aligned := top_two_growingStep_prependHistory source wf site full kind shape schedule first
            presentations earlier position epsilon history.2
          dsimp only at aligned
          change alignedStep (restore (bottom, history.2)) =
            (freeStep (bottom, history.2)).map restoreNext at aligned
          rw [canonical] at aligned
          change (∫⁻ later, Q later ∂alignedStep (restore history)) =
            ∫⁻ later, Q (restoreNext later) ∂freeStep history
          rw [aligned]
          exact lintegral_map hQ hrestoreNext

/-- Arbitrary measurable nonnegative COMPLETE-history test of the genuine
original suffix. The same earlier first entry/bottom remains inside Q;
infinite integrals and zero future fibers require no extra assumption. -/
private theorem top_two_lintegral_growingSuffix_eq_freePrefix
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (count : ℕ) (bound : count ≤ (Free).atomCount)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    {Q : Definition73GrowingHistoryPrefix d (M) (1 + count) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ history, Q history
      ∂growingHistorySuffixKernel schedule wf.linePathWellFormed presentations epsilon 1 count
        (by have total := free_atomCount_succ source wf site schedule first; omega) earlier) =
      ∫⁻ history, Q (definition73GrowingHistoryTruncation
          (Nat.le_of_eq (Nat.add_comm 1 count))
          (prependHistory source wf site count earlier history))
        ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
          freePath (freePresentations source wf site presentations) epsilon count bound
          (topTwoInitialBottom source wf site full kind shape schedule presentations earlier) := by
  have hrestore : Measurable (prependHistory source wf site (d := d) count earlier) :=
    (measurable_prependHistory source wf site count).comp
      (f := fun history : Definition73GrowingHistoryPrefix d (Free) count => (earlier, history))
      (measurable_const.prodMk measurable_id)
  let reindex : Definition73GrowingHistoryPrefix d (M) (1 + count) →
      Definition73GrowingHistoryPrefix d (M) (count + 1) :=
    definition73GrowingHistoryTruncation (Nat.le_of_eq (Nat.add_comm count 1))
  let back : Definition73GrowingHistoryPrefix d (M) (count + 1) →
      Definition73GrowingHistoryPrefix d (M) (1 + count) :=
    definition73GrowingHistoryTruncation (Nat.le_of_eq (Nat.add_comm 1 count))
  have hreindex : Measurable reindex := measurable_definition73GrowingHistoryTruncation _
  have hback : Measurable back := measurable_definition73GrowingHistoryTruncation _
  have inverse (history : Definition73GrowingHistoryPrefix d (M) (1 + count)) :
      back (reindex history) = history := by
    apply Prod.ext
    · rfl
    · funext index
      rfl
  calc
    _ = ∫⁻ history, Q (back (reindex history))
        ∂growingHistorySuffixKernel schedule wf.linePathWellFormed presentations epsilon 1 count
          (by have total := free_atomCount_succ source wf site schedule first; omega) earlier :=
      lintegral_congr (fun history => congrArg Q (inverse history).symm)
    _ = ∫⁻ history, Q (back history)
        ∂(growingHistorySuffixKernel schedule wf.linePathWellFormed presentations epsilon 1 count
          (by have total := free_atomCount_succ source wf site schedule first; omega) earlier).map
          reindex := (lintegral_map (hQ.comp hback) hreindex).symm
    _ = ∫⁻ history, Q (back history)
        ∂((freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
          freePath (freePresentations source wf site presentations) epsilon count bound
          (topTwoInitialBottom source wf site full kind shape schedule presentations earlier)).map
          (prependHistory source wf site count earlier) := by
      rw [top_two_growingSuffix_map_eq_freePrefix source wf site full kind shape schedule first
        presentations epsilon count bound earlier]
    _ = _ := lintegral_map (hQ.comp hback) hrestore
private theorem top_two_terminal_pairing {A : RawIncidence} {d : ℕ}
    (schedule : A.Definition73AtomLinearization) (path : A.LinePathWellFormed)
    (presentations : A.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (same : count = A.atomCount)
    {Q : Definition73AllEdgeRealAssociatedVariables d A → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ history, Q (terminalStateMeasurableEquiv schedule path presentations
        (definition73GrowingHistoryTruncation (Nat.le_of_eq same.symm) history))
      ∂actualPrefixMeasure schedule path presentations epsilon count (Nat.le_of_eq same)) =
      ∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  subst count
  simp only [definition73GrowingHistoryTruncation_self, id_eq]
  rw [regularJointMeasure_eq_terminalPrefix_map schedule path presentations epsilon,
    lintegral_map hQ (terminalStateMeasurableEquiv schedule path presentations).measurable]

private theorem top_two_lintegral_original_eq_backward_freePrefix
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ live : Definition73LinePhaseConfiguration d (M),
        ∫⁻ earlier, ∫⁻ history,
          Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history)
          ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
            freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
            (topTwoInitialBottom source wf site full kind shape schedule presentations earlier)
          ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
            (by have := (schedule.indexOf site).isLt; omega) live
          ∂volume := by
  let count := (Free).atomCount
  have total : 1 + count = (M).atomCount := by
    have actual := free_atomCount_succ source wf site schedule first
    omega
  let bound : 1 + count ≤ (M).atomCount := Nat.le_of_eq total
  let decode : Definition73GrowingHistoryPrefix d (M) (1 + count) →
      Definition73AllEdgeRealAssociatedVariables d (M) :=
    fun history => terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations
      (definition73GrowingHistoryTruncation (Nat.le_of_eq total.symm) history)
  have hdecode : Measurable decode :=
    (terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations).measurable.comp
      (measurable_definition73GrowingHistoryTruncation _)
  let joint := actualPrefixFutureJoint (d := d)
    schedule wf.linePathWellFormed presentations epsilon 1 count bound
  have paired := top_two_terminal_pairing schedule wf.linePathWellFormed presentations epsilon
    (1 + count) total hQ
  have marginal := actualPrefixFutureJoint_snd (d := d)
    schedule wf.linePathWellFormed presentations epsilon 1 count bound
  have graph := lintegral_actualPrefixFutureJoint_eq_backwardPrefixFutureKernel
    schedule wf.linePathWellFormed presentations hd he 1 count bound
    (Q := fun pair => Q (decode pair.2.2))
    (hQ.comp (hdecode.comp measurable_snd.snd))
  calc
    _ = ∫⁻ history, Q (decode history)
        ∂actualPrefixMeasure schedule wf.linePathWellFormed presentations epsilon
          (1 + count) bound := paired.symm
    _ = ∫⁻ pair, Q (decode pair.2) ∂joint := by
      rw [← marginal, Measure.snd]
      exact lintegral_map (hQ.comp hdecode) measurable_snd
    _ = ∫⁻ live : Definition73LinePhaseConfiguration d (M), ∫⁻ pair,
        Q (decode pair.2) ∂backwardPrefixFutureKernel
          schedule wf.linePathWellFormed presentations epsilon 1 count bound live := graph
    _ = ∫⁻ live : Definition73LinePhaseConfiguration d (M), ∫⁻ earlier, ∫⁻ later,
        Q (decode later) ∂growingHistorySuffixKernel
          schedule wf.linePathWellFormed presentations epsilon 1 count bound earlier
          ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
            (by omega) live := by
      apply lintegral_congr
      intro live
      exact lintegral_backwardPrefixFutureKernel
        schedule wf.linePathWellFormed presentations epsilon 1 count bound live
        (hQ.comp (hdecode.comp measurable_snd))
    _ = _ := by
      apply lintegral_congr
      intro live
      apply lintegral_congr
      intro earlier
      have law := top_two_lintegral_growingSuffix_eq_freePrefix source wf site full kind shape
        schedule first presentations epsilon count le_rfl earlier (hQ.comp hdecode)
      apply law.trans
      apply lintegral_congr
      intro history
      apply congrArg Q
      apply congrArg (terminalStateMeasurableEquiv schedule wf.linePathWellFormed presentations)
      apply Prod.ext
      · rfl
      · funext index
        rfl


private def topTwoPhaseLift
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ) :
    Definition73LinePhaseConfiguration d (Free) ≃ᵐ Definition73LinePhaseConfiguration d (M) :=
  MeasurableEquiv.piCongrLeft (fun _ : (M).Line => PhasePoint d)
    (topTwoLineEquiv source wf site full kind shape)

private theorem top_two_restrict_phaseLift
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (live : Definition73LinePhaseConfiguration d (Free)) :
    lineRestrict (topTwoLineEmbedding source wf site full kind shape)
      (topTwoPhaseLift source wf site full kind shape d live) = live := by
  funext line
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (M).Line => PhasePoint d) (topTwoLineEquiv source wf site full kind shape) live line

private def topTwoBottomLift
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d (Free) ≃ᵐ Definition73LinePhaseConfiguration d (M) :=
  (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).trans
    (topTwoPhaseLift source wf site full kind shape d)

private theorem top_two_bottomLift_measurePreserving
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ) :
    MeasurePreserving (topTwoBottomLift source wf site full kind shape d)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d (Free)))
      (volume : Measure (Definition73LinePhaseConfiguration d (M))) :=
  (volume_measurePreserving_piCongrLeft (fun _ : (M).Line => PhasePoint d)
    (topTwoLineEquiv source wf site full kind shape)).comp
      (measurePreserving_definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d)

private def topTwoBottomOfLive
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (live : Definition73LinePhaseConfiguration d (M)) :
    Definition73BottomEndPhaseConfiguration d (Free) :=
  (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).symm
    (lineRestrict (topTwoLineEmbedding source wf site full kind shape) live)

private theorem measurable_topTwoBottomOfLive
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ} :
    Measurable (topTwoBottomOfLive source wf site full kind shape (d := d)) :=
  (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).symm.measurable.comp
    (measurable_lineRestrict (topTwoLineEmbedding source wf site full kind shape))

private theorem top_two_bottomOfLive_lift
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d (Free)) :
    topTwoBottomOfLive source wf site full kind shape
      (topTwoBottomLift source wf site full kind shape d bottom) = bottom := by
  unfold topTwoBottomOfLive topTwoBottomLift
  rw [MeasurableEquiv.trans_apply, top_two_restrict_phaseLift,
    MeasurableEquiv.symm_apply_apply]

private theorem top_two_ae_initialBottom_outer
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (live : Definition73LinePhaseConfiguration d (M)) :
    ∀ᵐ earlier ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
      (by have := (schedule.indexOf site).isLt; omega) live,
      topTwoInitialBottom source wf site full kind shape schedule presentations earlier =
        topTwoBottomOfLive source wf site full kind shape live := by
  filter_upwards [backwardPrefixKernel_ae_live_readback schedule wf.linePathWellFormed
    presentations epsilon 1 (by have := (schedule.indexOf site).isLt; omega) live]
    with earlier readback
  have actual : postFirstLive source wf site schedule presentations earlier = live := readback
  unfold topTwoInitialBottom topTwoBottomOfLive
  rw [actual]

private theorem top_two_lintegral_original_outerLive
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ live : Definition73LinePhaseConfiguration d (M),
        ∫⁻ earlier, ∫⁻ history,
          Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history)
          ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
            freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
            (topTwoBottomOfLive source wf site full kind shape live)
          ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
            (by have := (schedule.indexOf site).isLt; omega) live ∂volume := by
  rw [top_two_lintegral_original_eq_backward_freePrefix source wf site full kind shape
    schedule first presentations hd he hQ]
  apply lintegral_congr
  intro live
  apply lintegral_congr_ae
  filter_upwards [top_two_ae_initialBottom_outer source wf site full kind shape
    schedule presentations epsilon live] with earlier same
  rw [same]

private theorem top_two_measurable_restore
    {d : ℕ} (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (fun pair : Definition73GrowingHistoryPrefix d (M) 1 ×
      Definition73GrowingHistoryPrefix d (Free) (Free).atomCount =>
        ActualTopCSourceSuffix.restore source wf site schedule first presentations pair.1 pair.2) :=
  (RegularJointBackwardAssembly.terminalStateMeasurableEquiv
    schedule wf.linePathWellFormed presentations).measurable.comp
      ((measurable_definition73GrowingHistoryTruncation _).comp
        (measurable_prependHistory source wf site (Free).atomCount))

private theorem top_two_measurable_liveIntegral
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun live : Definition73LinePhaseConfiguration d (M) =>
      ∫⁻ earlier, ∫⁻ history,
        Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history)
        ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
          freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
          (topTwoBottomOfLive source wf site full kind shape live)
        ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
          (by have := (schedule.indexOf site).isLt; omega) live) := by
  let First := Definition73GrowingHistoryPrefix d (M) 1
  let Last := Definition73GrowingHistoryPrefix d (Free) (Free).atomCount
  let Lines := Definition73LinePhaseConfiguration d (M)
  let freePrefix := (freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
    (d := d) freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  let backward := backwardPrefixKernel (d := d)
    schedule wf.linePathWellFormed presentations epsilon 1
      (by have bounded := (schedule.indexOf site).isLt; omega)
  letI : IsSFiniteKernel freePrefix :=
    (freeSchedule source wf site schedule).isSFiniteKernel_definition73GrowingHistoryPrefixKernel
      freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  letI : IsSFiniteKernel backward := isSFiniteKernel_backwardPrefixKernel
    schedule wf.linePathWellFormed presentations epsilon 1
      (by have bounded := (schedule.indexOf site).isLt; omega)
  let future : Kernel (Lines × First) Last := freePrefix.comap
    (fun pair => topTwoBottomOfLive source wf site full kind shape pair.1)
    ((measurable_topTwoBottomOfLive source wf site full kind shape).comp measurable_fst)
  letI : IsSFiniteKernel future := by dsimp only [future]; infer_instance
  have htest : Measurable (fun pair : (Lines × First) × Last =>
      Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations
        pair.1.2 pair.2)) :=
    hQ.comp ((top_two_measurable_restore source wf site schedule first presentations).comp
      (measurable_fst.snd.prodMk measurable_snd))
  have inner : Measurable (fun pair : Lines × First =>
      ∫⁻ history, Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations
        pair.2 history) ∂future pair) :=
    htest.lintegral_kernel_prod_right' (κ := future)
  simpa only [future, freePrefix, backward, Kernel.comap_apply] using
    (inner.lintegral_kernel_prod_right' (κ := backward))

private theorem top_two_lintegral_actualFreePrefix {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {H : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ history, H history ∂actualPrefixMeasure
      (freeSchedule source wf site schedule) freePath
      (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl) =
      ∫⁻ bottom : Definition73BottomEndPhaseConfiguration d (Free), ∫⁻ history, H history
        ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
          freePath (freePresentations source wf site presentations) epsilon
          (Free).atomCount le_rfl bottom ∂volume := by
  let K : Kernel (Definition73BottomEndPhaseConfiguration d (Free))
      (Definition73GrowingHistoryPrefix d (Free) (Free).atomCount) :=
    (freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
      freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  letI : IsSFiniteKernel K :=
    (freeSchedule source wf site schedule).isSFiniteKernel_definition73GrowingHistoryPrefixKernel
      freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d (Free))) := by
    change SigmaFinite (Measure.pi fun _ : (Free).BottomEnd => (volume : Measure (PhasePoint d)))
    exact Measure.pi.sigmaFinite _
  change (∫⁻ history, H history ∂K ∘ₘ volume) = _
  rw [← Measure.snd_compProd, Measure.snd, lintegral_map hH measurable_snd]
  exact Measure.lintegral_compProd (hH.comp measurable_snd)

private theorem top_two_lintegral_freeRaw_history {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    {H : Definition73GrowingHistoryPrefix d (Free) (Free).atomCount → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ raw, H (freeHistoryOfRaw source wf site schedule presentations raw)
      ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
        (freePresentations source wf site presentations) epsilon) =
      ∫⁻ history, H history ∂actualPrefixMeasure
        (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl := by
  rw [regularJointMeasure_eq_terminalPrefix_map
    (freeSchedule source wf site schedule) freePath (freePresentations source wf site presentations)]
  refine (lintegral_map
      (hH.comp (measurable_freeHistoryOfRaw source wf site schedule presentations))
      (terminalStateMeasurableEquiv (freeSchedule source wf site schedule) freePath
      (freePresentations source wf site presentations)).measurable).trans ?_
  apply lintegral_congr
  intro history
  exact congrArg H (freeHistoryOfRaw_decode source wf site schedule presentations history)


private theorem top_two_lintegral_original_freeBottom
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ bottom : Definition73BottomEndPhaseConfiguration d (Free),
        ∫⁻ earlier, ∫⁻ history,
          Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history)
          ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
            freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl bottom
          ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
            (by have := (schedule.indexOf site).isLt; omega)
            (topTwoBottomLift source wf site full kind shape d bottom) ∂volume := by
  let H : Definition73LinePhaseConfiguration d (M) → ℝ≥0∞ := fun live =>
    ∫⁻ earlier, ∫⁻ history,
      Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history)
      ∂(freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel
        freePath (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
        (topTwoBottomOfLive source wf site full kind shape live)
      ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
        (by have := (schedule.indexOf site).isLt; omega) live
  have hH : Measurable H := top_two_measurable_liveIntegral source wf site full kind shape
    schedule first presentations epsilon hQ
  calc
    _ = ∫⁻ live, H live ∂volume := top_two_lintegral_original_outerLive source wf site full kind shape
      schedule first presentations hd he hQ
    _ = ∫⁻ bottom, H (topTwoBottomLift source wf site full kind shape d bottom) ∂volume :=
      ((top_two_bottomLift_measurePreserving source wf site full kind shape d).lintegral_comp hH).symm
    _ = _ := by
      apply lintegral_congr
      intro bottom
      dsimp only [H]
      rw [top_two_bottomOfLive_lift]

private def topTwoBackwardFirst
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ)
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d (Free))
      (Definition73GrowingHistoryPrefix d (M) 1) :=
  (backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
    (by have := (schedule.indexOf site).isLt; omega)).comap
      (fun raw => topTwoBottomLift source wf site full kind shape d
        (definition73BottomEndPhaseRestriction raw.1))
      ((topTwoBottomLift source wf site full kind shape d).measurable.comp
        ((measurable_definition73BottomEndPhaseRestriction (d := d) («M» := (Free))).comp measurable_fst))

private instance topTwoBackwardFirst_sFinite
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ)
    (schedule : (M).Definition73AtomLinearization)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsSFiniteKernel (topTwoBackwardFirst source wf site full kind shape d schedule presentations epsilon) := by
  letI := isSFiniteKernel_backwardPrefixKernel (d := d) schedule wf.linePathWellFormed
    presentations epsilon 1 (by have := (schedule.indexOf site).isLt; omega)
  unfold topTwoBackwardFirst
  infer_instance

private def topTwoRestoredKernel
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (Definition73AllEdgeRealAssociatedVariables d (Free))
      (Definition73AllEdgeRealAssociatedVariables d (M)) :=
  ((Kernel.id : Kernel (Definition73AllEdgeRealAssociatedVariables d (Free))
      (Definition73AllEdgeRealAssociatedVariables d (Free))).prod
        (topTwoBackwardFirst source wf site full kind shape d schedule presentations epsilon)).map
    (fun pair => restoreRaw source wf site schedule first presentations pair.2 pair.1)

private theorem top_two_measurable_rawRestore
    {d : ℕ} (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) :
    Measurable (fun pair : Definition73AllEdgeRealAssociatedVariables d (Free) ×
        Definition73GrowingHistoryPrefix d (M) 1 =>
      restoreRaw source wf site schedule first presentations pair.2 pair.1) :=
  (measurable_restoreRaw source wf site schedule first presentations).comp
    (measurable_snd.prodMk measurable_fst)

private instance topTwoRestoredKernel_sFinite
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsSFiniteKernel (topTwoRestoredKernel source wf site full kind shape d schedule first presentations epsilon) := by
  unfold topTwoRestoredKernel
  infer_instance


private theorem top_two_restored_lintegral
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free))
    (Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ original, Q original
      ∂topTwoRestoredKernel source wf site full kind shape d schedule first presentations epsilon raw) =
      ∫⁻ earlier, Q (restoreRaw source wf site schedule first presentations earlier raw)
        ∂topTwoBackwardFirst source wf site full kind shape d schedule presentations epsilon raw := by
  unfold topTwoRestoredKernel
  rw [Kernel.lintegral_map _ (top_two_measurable_rawRestore source wf site schedule first presentations)
    raw hQ]
  exact Kernel.lintegral_id_prod
    (hQ.comp (top_two_measurable_rawRestore source wf site schedule first presentations)) _ raw

private theorem top_two_original_eq_free_backward
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ original, Q original ∂actualSource source wf d epsilon) =
      ∫⁻ raw, ∫⁻ earlier, Q (restoreRaw source wf site schedule first presentations earlier raw)
        ∂topTwoBackwardFirst source wf site full kind shape d schedule presentations epsilon raw
        ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon := by
  let First := Definition73GrowingHistoryPrefix d (M) 1
  let Last := Definition73GrowingHistoryPrefix d (Free) (Free).atomCount
  let Bottom := Definition73BottomEndPhaseConfiguration d (Free)
  let prefixKernel : Kernel Bottom Last :=
    (freeSchedule source wf site schedule).definition73GrowingHistoryPrefixKernel freePath
      (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  let backward : Kernel (Definition73LinePhaseConfiguration d (M)) First :=
    backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
      (by have := (schedule.indexOf site).isLt; omega)
  letI : IsSFiniteKernel prefixKernel :=
    (freeSchedule source wf site schedule).isSFiniteKernel_definition73GrowingHistoryPrefixKernel freePath
      (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl
  letI : IsSFiniteKernel backward := isSFiniteKernel_backwardPrefixKernel schedule wf.linePathWellFormed
    presentations epsilon 1 (by have := (schedule.indexOf site).isLt; omega)
  let fiber : Kernel Last First := backward.comap
    (fun history => topTwoBottomLift source wf site full kind shape d history.1)
    ((topTwoBottomLift source wf site full kind shape d).measurable.comp measurable_fst)
  letI : IsSFiniteKernel fiber := by dsimp only [fiber]; infer_instance
  let H : Last → ℝ≥0∞ := fun history =>
    ∫⁻ earlier, Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history)
      ∂fiber history
  have htest : Measurable (fun pair : Last × First =>
      Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations pair.2 pair.1)) :=
    hQ.comp ((top_two_measurable_restore source wf site schedule first presentations).comp
      (measurable_snd.prodMk measurable_fst))
  have hH : Measurable H := htest.lintegral_kernel_prod_right' (κ := fiber)
  have hswap : Measurable (fun pair : First × Last =>
      Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations pair.1 pair.2)) :=
    hQ.comp (top_two_measurable_restore source wf site schedule first presentations)
  have fixedBottom (bottom : Bottom) :
      (∫⁻ earlier, ∫⁻ history,
        Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history)
        ∂prefixKernel bottom ∂backward (topTwoBottomLift source wf site full kind shape d bottom)) =
      ∫⁻ history, H history ∂prefixKernel bottom := by
    rw [lintegral_lintegral_swap hswap.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [top_two_ae_freePrefix_bottom source wf site schedule presentations epsilon
      (Free).atomCount le_rfl bottom] with history retained
    dsimp only [H, fiber, Kernel.comap_apply]
    rw [retained]
  have original := top_two_lintegral_original_freeBottom source wf site full kind shape
    schedule first presentations hd he hQ
  rw [schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (canonicalSchedule wf) wf.linePathWellFormed presentations (canonicalFamily wf) epsilon] at original
  have freeChoice : actualSource (generalCutOutputData source wf S true) fwf d epsilon =
      (freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
        (freePresentations source wf site presentations) epsilon := by
    unfold actualSource
    exact ((freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure_eq_of_choices
      (canonicalSchedule fwf) freePath (freePresentations source wf site presentations)
      (canonicalFamily fwf) epsilon).symm
  calc
    _ = ∫⁻ bottom : Bottom, ∫⁻ earlier, ∫⁻ history,
        Q (ActualTopCSourceSuffix.restore source wf site schedule first presentations earlier history)
        ∂prefixKernel bottom ∂backward (topTwoBottomLift source wf site full kind shape d bottom)
        ∂volume := original
    _ = ∫⁻ bottom : Bottom, ∫⁻ history, H history ∂prefixKernel bottom ∂volume :=
      lintegral_congr fixedBottom
    _ = ∫⁻ history, H history ∂actualPrefixMeasure (freeSchedule source wf site schedule) freePath
        (freePresentations source wf site presentations) epsilon (Free).atomCount le_rfl :=
      (top_two_lintegral_actualFreePrefix source wf site schedule presentations epsilon hH).symm
    _ = ∫⁻ raw, H (freeHistoryOfRaw source wf site schedule presentations raw)
        ∂(freeSchedule source wf site schedule).definition73ScheduledRegularJointMeasure
          (freePresentations source wf site presentations) epsilon :=
      (top_two_lintegral_freeRaw_history source wf site schedule presentations epsilon hH).symm
    _ = _ := by
      rw [freeChoice]
      apply lintegral_congr
      intro raw
      dsimp only [H, fiber, Kernel.comap_apply, topTwoBackwardFirst]
      rw [freeHistoryOfRaw_bottom]
      rfl

private theorem top_two_bottom_line_evaluate {A : RawIncidence} (ends : A.LineEndWellFormed)
    {d : ℕ} (bottom : Definition73BottomEndPhaseConfiguration d A) (line : A.Line) :
    definition73BottomEndToLinePhaseMeasurableEquiv ends d bottom line = bottom (ends.bottomEndOf line) := by
  have read := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : A.Line => PhasePoint d) ends.lineEquivBottomEnd.symm bottom
    (ends.lineEquivBottomEnd line)
  rw [Equiv.symm_apply_apply] at read
  exact read

set_option maxHeartbeats 800000 in
private theorem top_two_restore_reader_of_diagonal
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (earlier : Definition73GrowingHistoryPrefix d (M) 1)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free))
    (liveRead : postFirstLive source wf site schedule presentations earlier =
      topTwoBottomLift source wf site full kind shape d (definition73BottomEndPhaseRestriction raw.1))
    (diagonal : OriginalAffectedBondDiagonal wf.linePathWellFormed S d
      (restoreRaw source wf site schedule first presentations earlier raw).1) :
    actualFreeReader source wf site (restoreRaw source wf site schedule first presentations earlier raw) = raw := by
  let original := restoreRaw source wf site schedule first presentations earlier raw
  let chart := definition73AtomOutputHistoryMeasurableEquiv freePath
    (freePresentations source wf site presentations) (d := d)
  apply chart.injective
  apply Prod.ext
  · apply (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d).injective
    have bound : 1 ≤ (M).atomCount := by have := (schedule.indexOf site).isLt; omega
    let originalChart := definition73AtomOutputHistoryMeasurableEquiv wf.linePathWellFormed
      presentations (d := d)
    have live := schedule.definition73GrowingLivePhaseReader_prefixProjection
      wf.linePathWellFormed presentations 1 bound (originalChart original)
    rw [originalChart.symm_apply_apply] at live
    have firstRead := restoreRaw_firstPrefix source wf site schedule first presentations earlier raw
    change schedule.definition73GrowingHistoryPrefixProjection bound (originalChart original) = earlier at firstRead
    rw [firstRead] at live
    funext line
    have frontier := free_output_bottom_frontier source wf site schedule first presentations bound
      original diagonal line
    have atFrontier := frontier.trans (congrFun live (outputOldLine source wf S true line)).symm
    have atLive := congrFun liveRead (outputOldLine source wf S true line)
    have readLift := congrFun (top_two_restrict_phaseLift source wf site full kind shape
      (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
        (definition73BottomEndPhaseRestriction raw.1))) line
    change topTwoPhaseLift source wf site full kind shape d
      (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
        (definition73BottomEndPhaseRestriction raw.1))
      (topTwoLineEmbedding source wf site full kind shape line) = _ at readLift
    rw [topTwoLineEmbedding_read] at readLift
    have literal : (actualFreeReader source wf site original).1
        ((freePath).lineEnds.bottomEndOf line).val =
        (definition73BottomEndToLinePhaseMeasurableEquiv (freePath).lineEnds d
          (definition73BottomEndPhaseRestriction raw.1)) line :=
      atFrontier.trans (atLive.trans readLift)
    rw [top_two_bottom_line_evaluate, top_two_bottom_line_evaluate]
    change (actualFreeReader source wf site original).1
      ((freePath).lineEnds.bottomEndOf line).val =
      definition73BottomEndPhaseRestriction raw.1 ((freePath).lineEnds.bottomEndOf line)
    simpa only [top_two_bottom_line_evaluate] using literal
  · funext atom
    exact (actualFreeReader_outputCoordinates source wf site presentations original diagonal atom).trans
      (restoreRaw_retainedOutput source wf site schedule first presentations earlier raw atom)


set_option maxHeartbeats 800000 in
private theorem top_two_source_joint
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    (∀ᵐ raw ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon,
      ∀ᵐ original ∂topTwoRestoredKernel source wf site full kind shape d schedule first presentations epsilon raw,
        freeReader source wf S d original = raw) ∧
    ∀ Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
        Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞, Measurable Q →
      (∫⁻ original, Q (freeReader source wf S d original, original) ∂actualSource source wf d epsilon) =
        ∫⁻ raw, ∫⁻ original, Q (raw, original)
          ∂topTwoRestoredKernel source wf site full kind shape d schedule first presentations epsilon raw
          ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon := by
  let mu := actualSource (generalCutOutputData source wf S true) fwf d epsilon
  let backward := topTwoBackwardFirst source wf site full kind shape d schedule presentations epsilon
  let decode : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73GrowingHistoryPrefix d (M) 1 → Definition73AllEdgeRealAssociatedVariables d (M) :=
    fun pair => restoreRaw source wf site schedule first presentations pair.2 pair.1
  have hDecode : Measurable decode := top_two_measurable_rawRestore source wf site schedule first presentations
  have mapLaw : (mu ⊗ₘ backward).map decode = actualSource source wf d epsilon := by
    apply Measure.ext_of_lintegral
    intro F hF
    have hTest : Measurable (fun pair => F (decode pair)) := hF.comp hDecode
    rw [lintegral_map hF hDecode, Measure.lintegral_compProd hTest]
    exact (top_two_original_eq_free_backward source wf site full kind shape schedule first presentations
      hd he F hF).symm
  have diagonal := ae_scheduledRegularJointMeasure_originalAffectedBondDiagonal
    wf.linePathWellFormed S d (canonicalSchedule wf) (canonicalFamily wf) epsilon
  change ∀ᵐ original ∂actualSource source wf d epsilon,
    OriginalAffectedBondDiagonal wf.linePathWellFormed S d original.1 at diagonal
  rw [← mapLaw] at diagonal
  have pulled := ae_of_ae_map hDecode.aemeasurable diagonal
  have hLive : Measurable (postFirstLive source wf site (d := d) schedule presentations) :=
    schedule.measurable_definition73GrowingLivePhaseReader wf.linePathWellFormed presentations 1
      (by have := (schedule.indexOf site).isLt; omega)
  have hLift : Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d (Free) =>
      topTwoBottomLift source wf site full kind shape d (definition73BottomEndPhaseRestriction raw.1)) :=
    (topTwoBottomLift source wf site full kind shape d).measurable.comp
      (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst)
  have liveReader : ∀ᵐ pair ∂mu ⊗ₘ backward,
      postFirstLive source wf site schedule presentations pair.2 =
        topTwoBottomLift source wf site full kind shape d (definition73BottomEndPhaseRestriction pair.1.1) := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun
      (hLive.comp measurable_snd) (hLift.comp measurable_fst))
    exact Filter.Eventually.of_forall fun raw =>
      backwardPrefixKernel_ae_live_readback schedule wf.linePathWellFormed presentations epsilon 1
        (by have := (schedule.indexOf site).isLt; omega)
        (topTwoBottomLift source wf site full kind shape d (definition73BottomEndPhaseRestriction raw.1))
  have reader : ∀ᵐ pair ∂mu ⊗ₘ backward, freeReader source wf S d (decode pair) = pair.1 := by
    filter_upwards [pulled, liveReader] with pair diagonal liveRead
    exact top_two_restore_reader_of_diagonal source wf site full kind shape schedule first presentations
      pair.2 pair.1 liveRead diagonal
  have finalJoint : ∀ Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
      Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞, Measurable Q →
      (∫⁻ original, Q (freeReader source wf S d original, original) ∂actualSource source wf d epsilon) =
        ∫⁻ raw, ∫⁻ original, Q (raw, original)
          ∂topTwoRestoredKernel source wf site full kind shape d schedule first presentations epsilon raw
          ∂mu := by
    intro Q hQ
    have hObserved : Measurable (fun original : Definition73AllEdgeRealAssociatedVariables d (M) =>
        Q (freeReader source wf S d original, original)) :=
      hQ.comp ((measurable_freeReader source wf S d).prodMk measurable_id)
    calc
      _ = ∫⁻ pair, Q (freeReader source wf S d (decode pair), decode pair) ∂mu ⊗ₘ backward := by
        rw [← mapLaw, lintegral_map hObserved hDecode]
      _ = ∫⁻ pair, Q (pair.1, decode pair) ∂mu ⊗ₘ backward := by
        apply lintegral_congr_ae
        filter_upwards [reader] with pair read
        rw [read]
      _ = ∫⁻ raw, ∫⁻ earlier, Q (raw, decode (raw, earlier)) ∂backward raw ∂mu :=
        Measure.lintegral_compProd (hQ.comp (measurable_fst.prodMk hDecode))
      _ = _ := by
        apply lintegral_congr
        intro raw
        exact (top_two_restored_lintegral source wf site full kind shape d schedule first presentations
          epsilon raw (fun original => Q (raw, original))
          (hQ.comp (measurable_const.prodMk measurable_id))).symm
  refine ⟨?_, finalJoint⟩
  let K := topTwoRestoredKernel source wf site full kind shape d schedule first presentations epsilon
  let graph := fun original : Definition73AllEdgeRealAssociatedVariables d (M) =>
    (freeReader source wf S d original, original)
  have hGraph : Measurable graph := (measurable_freeReader source wf S d).prodMk measurable_id
  have graphLaw : (actualSource source wf d epsilon).map graph = mu ⊗ₘ K := by
    apply Measure.ext_of_lintegral
    intro Q hQ
    rw [lintegral_map hQ hGraph, Measure.lintegral_compProd hQ]
    exact finalJoint Q hQ
  have ownReader : ∀ᵐ pair ∂mu ⊗ₘ K, freeReader source wf S d pair.2 = pair.1 := by
    rw [← graphLaw]
    exact (ae_map_iff hGraph.aemeasurable
      (measurableSet_eq_fun ((measurable_freeReader source wf S d).comp measurable_snd)
        measurable_fst)).mpr (Filter.Eventually.of_forall fun _ => rfl)
  exact Measure.ae_ae_of_ae_compProd ownReader

private theorem top_two_regular_contact_unit {d : ℕ} (kind : AtomKind) (epsilon : ℝ)
    (input : PhasePoint d × PhasePoint d) :
    (∫⁻ _output, (1 : ℝ≥0∞) ∂definition73RegularContactKernel d kind (epsilon, input)) ≤ 1 := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (input.1.1 - input.2.1) (input.1.2 - input.2.2),
      ‖input.1.1 - input.2.1 + time • (input.1.2 - input.2.2)‖ = epsilon
  · obtain ⟨time, strict, radius⟩ := contact
    rw [definition73RegularContactKernel_eq_dirac kind input strict radius]
    simp only [lintegral_dirac, le_refl]
  · rw [definition73RegularContactKernel_eq_zero kind epsilon input contact, lintegral_zero_measure]
    exact zero_le

private theorem top_two_reverse_contact_unit {d : ℕ} (epsilon : ℝ)
    (input : PhasePoint d × PhasePoint d) :
    (∫⁻ _output, (1 : ℝ≥0∞) ∂reverseContactKernel d epsilon input) ≤ 1 := by
  rw [reverseContactKernel_apply, lintegral_map measurable_const measurable_reverseOutput]
  exact top_two_regular_contact_unit .C epsilon (reversePair input)

private theorem top_two_backward_first_unit
    {d : ℕ} (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (kind : (M).atomKind site = .C) (epsilon : ℝ)
    (live : Definition73LinePhaseConfiguration d (M)) :
    (∫⁻ _earlier, (1 : ℝ≥0∞) ∂backwardPrefixKernel schedule wf.linePathWellFormed presentations epsilon 1
      (by have := (schedule.indexOf site).isLt; omega) live) ≤ 1 := by
  let bound : 1 ≤ (M).atomCount := by have := (schedule.indexOf site).isLt; omega
  let index : Fin (M).atomCount := ⟨0, by omega⟩
  have indexRead : index = schedule.indexOf site := Fin.ext first.symm
  have siteRead : schedule.atomAt index = site := by rw [indexRead, schedule.atomAt_indexOf]
  let previous := backwardPrefixKernel (d := d) schedule wf.linePathWellFormed presentations epsilon 0
    (Nat.zero_le _)
  letI : IsSFiniteKernel previous := isSFiniteKernel_backwardPrefixKernel schedule wf.linePathWellFormed
    presentations epsilon 0 (Nat.zero_le _)
  rw [backwardPrefixKernel_succ]
  have paired := lintegral_backwardPrefixSuccessor schedule wf.linePathWellFormed presentations index
    epsilon previous live (Q := fun _ => (1 : ℝ≥0∞)) measurable_const
  change (∫⁻ _history, (1 : ℝ≥0∞) ∂backwardPrefixSuccessor schedule wf.linePathWellFormed
    presentations index epsilon previous live) ≤ 1
  rw [paired]
  simp only [previous, backwardPrefixKernel_zero, backwardPrefixZero, Kernel.deterministic_apply,
    lintegral_dirac]
  rw [actualReverseLiveKernel_of_C schedule wf.linePathWellFormed presentations index epsilon
    (by rw [siteRead]; exact kind), reverseCollisionLiveLineKernel_apply]
  have hUpdate : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
      (output.1, Function.update (Function.update live
        (actualBottomOwnerPair schedule presentations index).1 output.2.1)
        (actualBottomOwnerPair schedule presentations index).2 output.2.2)) := by fun_prop
  rw [lintegral_map measurable_const hUpdate]
  exact top_two_reverse_contact_unit epsilon _

private theorem top_two_restored_unit
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) :
    (∫⁻ _original, (1 : ℝ≥0∞)
      ∂topTwoRestoredKernel source wf site full kind shape d schedule first presentations epsilon raw) ≤ 1 := by
  rw [top_two_restored_lintegral source wf site full kind shape d schedule first presentations
    epsilon raw (fun _ => 1) measurable_const]
  exact top_two_backward_first_unit source wf site schedule first presentations kind epsilon _

/-- Genuine CURRENT top C-Two joint source. The first reverse contact and
complete actual free future are constructed from the same current source.
Their every-input mass is at most one; reader support holds under that
same free source, and arbitrary joint tests retain every original phase,
empty line and signed clock. The copied fixed boundary then follows from
the existing anchored reader theorem. -/
theorem q1217_actual_normal_c_two_top_current_joint_source
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (top : ∀ port : (M).Port, (M).portAtom port = site →
      (M).edgeForm ((M).portEdge port) = .bond → (M).portSide port = .top)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) :
    ∃ K : Kernel (Definition73AllEdgeRealAssociatedVariables d (Free))
        (Definition73AllEdgeRealAssociatedVariables d (M)),
      IsSFiniteKernel K ∧
      (∀ raw : Definition73AllEdgeRealAssociatedVariables d (Free),
        (∫⁻ _original, (1 : ℝ≥0∞) ∂K raw) ≤ 1) ∧
      (∀ᵐ raw ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon,
        ∀ᵐ original ∂K raw, freeReader source wf S d original = raw) ∧
      ∀ Q : Definition73AllEdgeRealAssociatedVariables d (Free) ×
          Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞,
        Measurable Q →
        (∫⁻ original, Q (freeReader source wf S d original, original) ∂actualSource source wf d epsilon) =
          ∫⁻ raw, ∫⁻ original, Q (raw, original) ∂K raw
            ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon := by
  obtain ⟨schedule, first⟩ := top_two_exists_first_schedule source wf site full kind shape top
  obtain ⟨reader, joint⟩ := top_two_source_joint source wf site full kind shape schedule first
    (canonicalFamily wf) dimension positive
  refine ⟨topTwoRestoredKernel source wf site full kind shape d schedule first (canonicalFamily wf) epsilon,
    inferInstance, ?_, reader, joint⟩
  exact top_two_restored_unit source wf site full kind shape d schedule first (canonicalFamily wf) epsilon

private theorem top_two_measurable_clock_cap_unit (data : MoleculeData) (d : ℕ)
    (tau : PositiveLayerWidth) (L : ℝ) :
    Measurable (q1217ActualClockCapUnit data d tau L) := by
  apply measurable_const.indicator
  apply MeasurableSet.inter
  · exact (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd
  · change MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d
      data.incidence | ∀ edge, ‖(state.1 edge).2‖ ≤ L}
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun edge => measurableSet_le
      (((measurable_pi_apply edge).comp measurable_fst).snd.norm) measurable_const

private theorem top_two_clock_cap_reader_absorption
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) {d : ℕ} (tau : PositiveLayerWidth) (L : ℝ)
    (original : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    q1217ActualClockCapUnit source d tau L original =
      q1217ActualClockCapUnit
          (generalCutOutputData source wf (Finset.univ.erase site) true) d tau L
          (freeReader source wf (Finset.univ.erase site) d original) *
        q1217ActualClockCapUnit source d tau L original := by
  let U : Finset source.incidence.Atom := Finset.univ.erase site
  let pair := generalCutJointOutputState source wf U
    (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic U original)
  have recovered : recoverOriginalCutPair source wf U d pair = original :=
    recoverOriginalCutPair_read source wf U d original
  have inherited := recovered_clock_cap_indicator_eq_free_mul source wf U full tau L
    pair.1 pair.2
  rw [recovered] at inherited
  exact inherited



private theorem top_two_original_free_factor_eq
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ) (d : ℕ) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d (M) epsilon =
      definition73AssociatedEpsilonFactor d (Free) epsilon := by
  have freeFull := ActualGeneralFreeFullness.generalCutOutput_free_isFull source wf S full
  have lines : (M).particleLineNumber = (Free).particleLineNumber := by
    simpa only [RawIncidence.particleLineNumber, RawIncidence.lineFinset, Finset.card_univ] using
      (Fintype.card_congr (topTwoLineEquiv source wf site full kind shape)).symm
  unfold definition73AssociatedEpsilonFactor
  rw [definition73AssociatedEpsilonExponent_eq_particleLines_of_full d source wf full,
    definition73AssociatedEpsilonExponent_eq_particleLines_of_full d
      (generalCutOutputData source wf S true) fwf freeFull, lines]

/-- CURRENT top C-Two has exact coefficient one for arbitrary measurable
retained head W. The original and free epsilon factors agree by their true
fullness and COMPLETE old-line bijection, including all original empties.
Clock and cap descent and the first reverse kernel's unit bound are derived
inside the same joint source. -/
theorem q1217_actual_normal_c_two_top_current_retained_head_budget
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsTwo Finset.univ Finset.univ)
    (top : ∀ port : (M).Port, (M).portAtom port = site →
      (M).edgeForm ((M).portEdge port) = .bond → (M).portSide port = .top)
    {d : ℕ} (dimension : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ)
    (W : Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞)
    (measurableW : Measurable W) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (M) epsilon) *
      (∫⁻ original, W (freeReader source wf S d original) *
        q1217ActualClockCapUnit source d tau L original ∂actualSource source wf d epsilon) ≤
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon) *
        (∫⁻ raw, W raw * q1217ActualClockCapUnit
          (generalCutOutputData source wf S true) d tau L raw
          ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon) := by
  obtain ⟨K, finite, unit, _reader, joint⟩ :=
    q1217_actual_normal_c_two_top_current_joint_source source wf site full kind shape top dimension positive
  letI : IsSFiniteKernel K := finite
  let U := q1217ActualClockCapUnit source d tau L
  let V := fun raw : Definition73AllEdgeRealAssociatedVariables d (Free) =>
    W raw * q1217ActualClockCapUnit (generalCutOutputData source wf S true) d tau L raw
  let mass := fun raw : Definition73AllEdgeRealAssociatedVariables d (Free) =>
    ∫⁻ original, U original ∂K raw
  have hU : Measurable U := top_two_measurable_clock_cap_unit source d tau L
  have hV : Measurable V := measurableW.mul
    (top_two_measurable_clock_cap_unit (generalCutOutputData source wf S true) d tau L)
  have observed := joint (fun pair => V pair.1 * U pair.2)
    ((hV.comp measurable_fst).mul (hU.comp measurable_snd))
  have law :
      (∫⁻ original, W (freeReader source wf S d original) * U original ∂actualSource source wf d epsilon) =
      ∫⁻ raw, V raw * mass raw ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon := by
    calc
      _ = ∫⁻ original, V (freeReader source wf S d original) * U original
          ∂actualSource source wf d epsilon := by
        apply lintegral_congr
        intro original
        dsimp only [V, U]
        rw [mul_assoc, ← top_two_clock_cap_reader_absorption source wf site full tau L original]
      _ = ∫⁻ raw, ∫⁻ original, V raw * U original ∂K raw
          ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon := observed
      _ = _ := by
        apply lintegral_congr
        intro raw
        exact lintegral_const_mul (V raw) hU
  have massBound (raw : Definition73AllEdgeRealAssociatedVariables d (Free)) : mass raw ≤ 1 := by
    calc
      _ ≤ ∫⁻ _original, (1 : ℝ≥0∞) ∂K raw := by
        apply lintegral_mono
        intro original
        unfold U q1217ActualClockCapUnit
        by_cases member : original ∈ {state : Definition73AllEdgeRealAssociatedVariables d (M) |
            state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
              ∀ edge : (M).Edge, ‖(state.1 edge).2‖ ≤ L}
        · simpa only [Set.indicator_of_mem member] using (le_refl (1 : ℝ≥0∞))
        · simpa only [Set.indicator_of_notMem member] using
            (show (0 : ℝ≥0∞) ≤ 1 from zero_le)
      _ ≤ 1 := unit raw
  have budget :
      (∫⁻ original, W (freeReader source wf S d original) * U original ∂actualSource source wf d epsilon) ≤
      ∫⁻ raw, V raw ∂actualSource (generalCutOutputData source wf S true) fwf d epsilon := by
    rw [law]
    apply lintegral_mono
    intro raw
    simpa only [mul_one] using mul_le_mul_right (massBound raw) (V raw)
  rw [top_two_original_free_factor_eq source wf site full kind shape d epsilon]
  exact mul_le_mul_right budget (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Free) epsilon))

end
end Boltzmann.HardSphere
