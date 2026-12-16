module

public import Boltzmann.Molecule.ActualComplementHistoryCoordinates
public import Boltzmann.Molecule.Definition814DecodedConsumedPhaseRecovery
public import Boltzmann.Molecule.Definition73TerminalOriginalPhaseReadback

/-!
# Causal readback of the actual complementary history

Locked source: Definition 7.3 and Proposition 8.14 / Remark 8.15,
printed pp.64--67 and 72--74. The incoming pair is read from the EXISTING
inverse all-edge/history chart at the actual C1828 decoded outputs.
The consumed-copy theorem for the actual recursive decoder identifies
each local decoded output with its supplied complementary block, filled
by precisely that incoming pair.


Finite strong induction then proves dependence only on earlier scheduled
complementary blocks. This does not pretend that changing one compressed
block changes only one FULL output: later decoded outputs may all change.
All original bottom labels, fixed and empty ends, original masks/kinds and
signed clocks remain. No contact, diagonal, source or causality assumption
is supplied by the caller. No radial measure transport is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementCausalReadback

open Classical MeasureTheory
open ActualConsumedResidualSlice ActualComplementHistoryCoordinates
open ActualComplementScheduleVolume ConsumedMaskScheduleGrouping
open MaskedOverlapLocalDisintegration ConsumedBranchLocalCompression
open CompressedPrefixCoordinates DecodedConsumedPhaseRecovery
open TerminalOriginalPhaseReadback

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

/-- The actual incoming reader on the original inverse history chart,
with the SAME bottom datum and the actual complementary decoded outputs. -/
def scheduledIncoming (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d)
    (index : Fin M.atomCount) : PhasePoint d × PhasePoint d :=
  (presentations (schedule.atomAt index)).incomingPhasePair
    ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
      (bottom, decodedOutputs schedule hpath presentations selection bottom coordinates)).1

/-- Measurability includes all original bottom parameters and all retained
phase/time coordinates; no independent incoming input is introduced. -/
theorem measurable_scheduledIncoming (index : Fin M.atomCount) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      ComplementResidual hpath presentations selection d =>
        scheduledIncoming schedule hpath presentations selection input.1 input.2 index) := by
  exact (presentations (schedule.atomAt index)).measurable_incomingPhasePair.comp
    (((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable.comp
      (measurable_fst.prodMk
        (measurable_decodedOutputs schedule hpath presentations selection d))).fst)

private theorem decodedOutputs_consumed (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d)
    (index : Fin M.atomCount) (branch : Bool)
    (consumed : branch ∈ branchesAtIndex schedule hpath presentations selection index) :
    pairCoordinates d
      (decodedOutputs schedule hpath presentations selection bottom coordinates
        (schedule.atomAt index)).1 branch =
      pairCoordinates d
        (scheduledIncoming schedule hpath presentations selection bottom coordinates index) branch := by
  let packed := historyMeasurableEquiv schedule hpath presentations selection d (bottom, coordinates)
  let full := decodeCompressedPrefix schedule hpath presentations selection
    M.atomCount (Nat.le_refl _) packed
  have history : schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm full =
      (bottom, decodedOutputs schedule hpath presentations selection bottom coordinates) := by
    change decodedHistory schedule hpath presentations selection bottom coordinates = _
    exact Prod.ext (decodedHistory_bottom schedule hpath presentations selection bottom coordinates) rfl
  have state : terminalOriginalState schedule hpath presentations full =
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, decodedOutputs schedule hpath presentations selection bottom coordinates) :=
    congrArg (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history
  have inputRead := terminalOriginalState_incoming schedule hpath presentations index full
  rw [state] at inputRead
  change scheduledIncoming schedule hpath presentations selection bottom coordinates index = _
    at inputRead
  have outputRead : decodedOutputs schedule hpath presentations selection bottom coordinates
      (schedule.atomAt index) = full.2 index := by
    change full.2 (schedule.indexOf (schedule.atomAt index)) = full.2 index
    rw [schedule.indexOf_atomAt]
  have copied := decodeCompressedPrefix_consumed schedule hpath presentations selection
    M.atomCount (Nat.le_refl _) packed index branch consumed
  change pairCoordinates d (full.2 index).1 branch =
    pairCoordinates d
      (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
        (definition73GrowingHistoryPhaseProjection index.val
          (definition73GrowingHistoryTruncation (Nat.le_of_lt index.isLt) full))) branch at copied
  rw [outputRead]
  exact copied.trans (congrArg
    (fun pair : PhasePoint d × PhasePoint d => pairCoordinates d pair branch) inputRead.symm)

/-- Each actual full local output is the actual local decoder applied to
its supplied complementary phase/time block and its true causal incoming pair. -/
theorem decodedOutputs_eq_decodeOutput (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d)
    (index : Fin M.atomCount) :
    decodedOutputs schedule hpath presentations selection bottom coordinates (schedule.atomAt index) =
      decodeOutput (branchesAtIndex schedule hpath presentations selection index)
        (scheduledIncoming schedule hpath presentations selection bottom coordinates index)
        (scheduleMeasurableEquiv schedule hpath presentations selection d coordinates index) := by
  have recovered := decodeOutput_compressOutput_of_selected_agree
    (branchesAtIndex schedule hpath presentations selection index)
    (scheduledIncoming schedule hpath presentations selection bottom coordinates index)
    (decodedOutputs schedule hpath presentations selection bottom coordinates (schedule.atomAt index))
    (fun branch => decodedOutputs_consumed schedule hpath presentations selection
      bottom coordinates index branch.val branch.property)
  rw [decodedOutputs_compress] at recovered
  exact recovered.symm

private theorem scheduledIncoming_eq_of_earlier_outputs
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (first second : ComplementResidual hpath presentations selection d)
    (index : Fin M.atomCount)
    (agree : ∀ earlier : Fin M.atomCount, earlier < index →
      decodedOutputs schedule hpath presentations selection bottom first (schedule.atomAt earlier) =
        decodedOutputs schedule hpath presentations selection bottom second (schedule.atomAt earlier)) :
    scheduledIncoming schedule hpath presentations selection bottom first index =
      scheduledIncoming schedule hpath presentations selection bottom second index := by
  unfold scheduledIncoming
  simp only [schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix
    hpath presentations index]
  apply congrArg (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index)
  apply Prod.ext
  · rfl
  · funext earlier
    exact congrArg Prod.fst
      (agree ⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩ earlier.isLt)

/-- Agreement of scheduled complementary blocks THROUGH an index determines
its decoded output, even though later full decoded outputs may differ. -/
theorem decodedOutputs_eq_of_agree_through
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (first second : ComplementResidual hpath presentations selection d)
    (index : Fin M.atomCount)
    (agree : ∀ earlier : Fin M.atomCount, earlier ≤ index →
      scheduleMeasurableEquiv schedule hpath presentations selection d first earlier =
        scheduleMeasurableEquiv schedule hpath presentations selection d second earlier) :
    decodedOutputs schedule hpath presentations selection bottom first (schedule.atomAt index) =
      decodedOutputs schedule hpath presentations selection bottom second (schedule.atomAt index) := by
  have inductionStep : ∀ count : ℕ, ∀ position : Fin M.atomCount, position.val = count →
      (∀ earlier : Fin M.atomCount, earlier ≤ position →
        scheduleMeasurableEquiv schedule hpath presentations selection d first earlier =
          scheduleMeasurableEquiv schedule hpath presentations selection d second earlier) →
      decodedOutputs schedule hpath presentations selection bottom first (schedule.atomAt position) =
        decodedOutputs schedule hpath presentations selection bottom second
          (schedule.atomAt position) := by
    intro count
    induction count using Nat.strong_induction_on with
    | h count ih =>
        intro position countEq agreements
        have sameIncoming :
            scheduledIncoming schedule hpath presentations selection bottom first position =
              scheduledIncoming schedule hpath presentations selection bottom second position := by
          apply scheduledIncoming_eq_of_earlier_outputs
            schedule hpath presentations selection bottom first second position
          intro earlier before
          exact ih earlier.val (by rw [← countEq]; exact before) earlier rfl
            (fun previous atMost => agreements previous (le_trans atMost before.le))
        rw [decodedOutputs_eq_decodeOutput schedule hpath presentations selection bottom first position,
          decodedOutputs_eq_decodeOutput schedule hpath presentations selection bottom second position,
          sameIncoming, agreements position le_rfl]
  exact inductionStep index.val index rfl agree

/-- The original incoming pair depends only on strictly EARLIER scheduled
complementary blocks and the same original bottom datum. No agreement at the
current or any later coordinate, and no diagonal/source premise, is required. -/
theorem scheduledIncoming_eq_of_agree_before
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (first second : ComplementResidual hpath presentations selection d)
    (index : Fin M.atomCount)
    (agree : ∀ earlier : Fin M.atomCount, earlier < index →
      scheduleMeasurableEquiv schedule hpath presentations selection d first earlier =
        scheduleMeasurableEquiv schedule hpath presentations selection d second earlier) :
    scheduledIncoming schedule hpath presentations selection bottom first index =
      scheduledIncoming schedule hpath presentations selection bottom second index := by
  apply scheduledIncoming_eq_of_earlier_outputs
    schedule hpath presentations selection bottom first second index
  intro earlier before
  exact decodedOutputs_eq_of_agree_through
    schedule hpath presentations selection bottom first second earlier
      (fun previous atMost => agree previous (lt_of_le_of_lt atMost before))

end

end Boltzmann.Molecule.ActualComplementCausalReadback
