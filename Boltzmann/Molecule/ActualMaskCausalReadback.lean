module

public import Boltzmann.Molecule.ActualMaskHistoryPacking
public import Boltzmann.Molecule.Definition73TerminalOriginalPhaseReadback

/-!
# Actual causal incoming and local-output readback for fixed scheduled masks


Locked source: arXiv:2408.07818v3, Definition 7.3 / Proposition 7.5,
printed pp.64--67, and Definition 8.12 / Proposition 8.14 / Remark 8.15,
printed pp.71--74. This extracts the actual complementary causal-readback
proof for C1866/C1868's arbitrary fixed mask at each original schedule index.

Incoming phases are read from the EXISTING inverse original all-edge/history
chart, equivalently from the SAME decoded earlier prefix. Each full local
output is the existing mask decoder with its supplied remaining-phase/time
block and that actual incoming pair. Finite strong induction proves that
incoming data depend only on strictly earlier blocks, and a local output
only on blocks through its own index. Dependent coordinate updates at the
current/later index therefore preserve the earlier incoming reader, and
strictly later updates preserve the complete current phase/time output.

All original bottom labels, fixed and isolated empty ends, Bool slots and
signed clocks remain. The mask need not arise from a selection or contain
only O branches; no such provenance or contact/source claim is made here.
No independent incoming dynamics, causal assumption, radial map, Jacobian,
profile, measure transport or arbitrary-history right inverse is introduced.
Later full decoded outputs may change after an earlier retained-block update.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMaskCausalReadback

open Classical MeasureTheory
open MaskedOverlapLocalDisintegration ConsumedBranchLocalCompression
open ActualMaskPrefixCoordinates ActualMaskHistoryPacking TerminalOriginalPhaseReadback

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (masks : Fin M.atomCount → Finset Bool)

/-- The actual incoming reader on the original inverse history chart,
with the SAME bottom datum and the actual complementary decoded outputs. -/
def scheduledIncoming (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : (∀ index : Fin M.atomCount, CompressedOutput d (masks index)))
    (index : Fin M.atomCount) : PhasePoint d × PhasePoint d :=
  (presentations (schedule.atomAt index)).incomingPhasePair
    ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
      (bottom, decodedOutputs schedule hpath presentations masks bottom coordinates)).1

/-- Measurability includes all original bottom parameters and all retained
phase/time coordinates; no independent incoming input is introduced. -/
theorem measurable_scheduledIncoming (index : Fin M.atomCount) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin M.atomCount, CompressedOutput d (masks index)) =>
        scheduledIncoming schedule hpath presentations masks input.1 input.2 index) := by
  exact (presentations (schedule.atomAt index)).measurable_incomingPhasePair.comp
    (((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable.comp
      (measurable_fst.prodMk
        (measurable_decodedOutputs schedule hpath presentations masks d))).fst)

/-- Literal incoming readback from the original decoded earlier prefix.
The full prefix below is the existing causal decode of the SAME packed
bottom/retained coordinates, not an independent incoming assignment. -/
theorem scheduledIncoming_eq_causalPrefix
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ∀ index : Fin M.atomCount, CompressedOutput d (masks index))
    (index : Fin M.atomCount) :
    scheduledIncoming schedule hpath presentations masks bottom coordinates index =
      schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
        (definition73GrowingHistoryPhaseProjection index.val
          (definition73GrowingHistoryTruncation (Nat.le_of_lt index.isLt)
            (decodeCompressedPrefix schedule hpath presentations masks M.atomCount (Nat.le_refl _)
              (prefixMeasurableEquiv schedule hpath presentations masks d M.atomCount
                (Nat.le_refl _) (bottom, coordinates))))) := by
  let packed := prefixMeasurableEquiv schedule hpath presentations masks d M.atomCount
    (Nat.le_refl _) (bottom, coordinates)
  let full := decodeCompressedPrefix schedule hpath presentations masks
    M.atomCount (Nat.le_refl _) packed
  have history : schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm full =
      (bottom, decodedOutputs schedule hpath presentations masks bottom coordinates) := by
    change decodedHistory schedule hpath presentations masks bottom coordinates = _
    exact Prod.ext (decodedHistory_bottom schedule hpath presentations masks bottom coordinates) rfl
  have state : terminalOriginalState schedule hpath presentations full =
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, decodedOutputs schedule hpath presentations masks bottom coordinates) :=
    congrArg (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history
  have inputRead := terminalOriginalState_incoming schedule hpath presentations index full
  rw [state] at inputRead
  exact inputRead

private theorem decodedOutputs_consumed (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : (∀ index : Fin M.atomCount, CompressedOutput d (masks index)))
    (index : Fin M.atomCount) (branch : Bool)
    (consumed : branch ∈ masks index) :
    pairCoordinates d
      (decodedOutputs schedule hpath presentations masks bottom coordinates
        (schedule.atomAt index)).1 branch =
      pairCoordinates d
        (scheduledIncoming schedule hpath presentations masks bottom coordinates index) branch := by
  let packed := prefixMeasurableEquiv schedule hpath presentations masks d M.atomCount
    (Nat.le_refl _) (bottom, coordinates)
  let full := decodeCompressedPrefix schedule hpath presentations masks
    M.atomCount (Nat.le_refl _) packed
  have inputRead := scheduledIncoming_eq_causalPrefix
    schedule hpath presentations masks bottom coordinates index
  have outputRead : decodedOutputs schedule hpath presentations masks bottom coordinates
      (schedule.atomAt index) = full.2 index := by
    change full.2 (schedule.indexOf (schedule.atomAt index)) = full.2 index
    rw [schedule.indexOf_atomAt]
  have copied := decodeCompressedPrefix_consumed schedule hpath presentations masks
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
    (coordinates : (∀ index : Fin M.atomCount, CompressedOutput d (masks index)))
    (index : Fin M.atomCount) :
    decodedOutputs schedule hpath presentations masks bottom coordinates (schedule.atomAt index) =
      decodeOutput (masks index)
        (scheduledIncoming schedule hpath presentations masks bottom coordinates index)
        (coordinates index) := by
  have recovered := decodeOutput_compressOutput_of_selected_agree
    (masks index)
    (scheduledIncoming schedule hpath presentations masks bottom coordinates index)
    (decodedOutputs schedule hpath presentations masks bottom coordinates (schedule.atomAt index))
    (fun branch => decodedOutputs_consumed schedule hpath presentations masks
      bottom coordinates index branch.val branch.property)
  rw [decodedOutputs_compress] at recovered
  exact recovered.symm

private theorem scheduledIncoming_eq_of_earlier_outputs
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (first second : (∀ index : Fin M.atomCount, CompressedOutput d (masks index)))
    (index : Fin M.atomCount)
    (agree : ∀ earlier : Fin M.atomCount, earlier < index →
      decodedOutputs schedule hpath presentations masks bottom first (schedule.atomAt earlier) =
        decodedOutputs schedule hpath presentations masks bottom second (schedule.atomAt earlier)) :
    scheduledIncoming schedule hpath presentations masks bottom first index =
      scheduledIncoming schedule hpath presentations masks bottom second index := by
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
    (first second : (∀ index : Fin M.atomCount, CompressedOutput d (masks index)))
    (index : Fin M.atomCount)
    (agree : ∀ earlier : Fin M.atomCount, earlier ≤ index →
      first earlier =
        second earlier) :
    decodedOutputs schedule hpath presentations masks bottom first (schedule.atomAt index) =
      decodedOutputs schedule hpath presentations masks bottom second (schedule.atomAt index) := by
  have inductionStep : ∀ count : ℕ, ∀ position : Fin M.atomCount, position.val = count →
      (∀ earlier : Fin M.atomCount, earlier ≤ position →
        first earlier =
          second earlier) →
      decodedOutputs schedule hpath presentations masks bottom first (schedule.atomAt position) =
        decodedOutputs schedule hpath presentations masks bottom second
          (schedule.atomAt position) := by
    intro count
    induction count using Nat.strong_induction_on with
    | h count ih =>
        intro position countEq agreements
        have sameIncoming :
            scheduledIncoming schedule hpath presentations masks bottom first position =
              scheduledIncoming schedule hpath presentations masks bottom second position := by
          apply scheduledIncoming_eq_of_earlier_outputs
            schedule hpath presentations masks bottom first second position
          intro earlier before
          exact ih earlier.val (by rw [← countEq]; exact before) earlier rfl
            (fun previous atMost => agreements previous (le_trans atMost before.le))
        rw [decodedOutputs_eq_decodeOutput schedule hpath presentations masks bottom first position,
          decodedOutputs_eq_decodeOutput schedule hpath presentations masks bottom second position,
          sameIncoming, agreements position le_rfl]
  exact inductionStep index.val index rfl agree

/-- The original incoming pair depends only on strictly EARLIER scheduled
complementary blocks and the same original bottom datum. No agreement at the
current or any later coordinate, and no diagonal/source premise, is required. -/
theorem scheduledIncoming_eq_of_agree_before
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (first second : (∀ index : Fin M.atomCount, CompressedOutput d (masks index)))
    (index : Fin M.atomCount)
    (agree : ∀ earlier : Fin M.atomCount, earlier < index →
      first earlier =
        second earlier) :
    scheduledIncoming schedule hpath presentations masks bottom first index =
      scheduledIncoming schedule hpath presentations masks bottom second index := by
  apply scheduledIncoming_eq_of_earlier_outputs
    schedule hpath presentations masks bottom first second index
  intro earlier before
  exact decodedOutputs_eq_of_agree_through
    schedule hpath presentations masks bottom first second earlier
      (fun previous atMost => agree previous (lt_of_le_of_lt atMost before))

/-- Updating the current or any later retained phase/time block cannot
alter this atom's incoming pair. Earlier decoded coordinates alone feed it. -/
theorem scheduledIncoming_update_of_le
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ∀ index : Fin M.atomCount, CompressedOutput d (masks index))
    (index changed : Fin M.atomCount) (atOrAfter : index ≤ changed)
    (value : CompressedOutput d (masks changed)) :
    scheduledIncoming schedule hpath presentations masks bottom
      (Function.update coordinates changed value) index =
        scheduledIncoming schedule hpath presentations masks bottom coordinates index := by
  apply scheduledIncoming_eq_of_agree_before
  intro earlier before
  exact Function.update_of_ne (ne_of_lt (lt_of_lt_of_le before atOrAfter)) value coordinates

/-- Updating a strictly later retained block cannot alter this complete
local decoded phase/time output. Changing the current block may change it,
and changing an earlier block may propagate to later decoded outputs. -/
theorem decodedOutputs_update_of_lt
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ∀ index : Fin M.atomCount, CompressedOutput d (masks index))
    (index changed : Fin M.atomCount) (later : index < changed)
    (value : CompressedOutput d (masks changed)) :
    decodedOutputs schedule hpath presentations masks bottom
      (Function.update coordinates changed value) (schedule.atomAt index) =
        decodedOutputs schedule hpath presentations masks bottom coordinates (schedule.atomAt index) := by
  apply decodedOutputs_eq_of_agree_through
  intro earlier atMost
  exact Function.update_of_ne (ne_of_lt (lt_of_le_of_lt atMost later)) value coordinates

end

end Boltzmann.Molecule.ActualMaskCausalReadback
