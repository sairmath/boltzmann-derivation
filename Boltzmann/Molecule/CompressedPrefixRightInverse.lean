module

public import Boltzmann.Molecule.Definition814DecodedConsumedPhaseRecovery

/-!
# Exact right inverse on consumed-compatible original histories


Definition8.12 and its original-variable convention retain every original
bottom input and every recorded signed clock. At each visited schedule
position, only the actual consumed Bool branches are omitted. Recovery
therefore requires exactly those branches to agree with the existing
causal incoming pair read from the SAME history's earlier truncation.

Finite-prefix induction restores the prior history, applies the existing
one-step right inverse to its actual incoming reader, and appends the
original final output/time. The exact iff also follows in the reverse
direction from the already proved decoded-consumed identity. Complement
phases and all clocks are unrestricted, including empty masks/prefixes,
both-branch masks, zero atom count, empty ends and every natural dimension.

No arbitrary history is asserted compatible. No contact, source law,
normal, future completion or extra incoming coordinate is assumed. This
closes prefix recovery, not the separate child-reader commutation between
the compressed/restored original chart and the actual cut output chart.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompressedPrefixRightInverse

open Classical CompressedPrefixCoordinates ConsumedBranchLocalCompression
open ConsumedMaskScheduleGrouping MaskedOverlapLocalDisintegration
open DecodedConsumedPhaseRecovery

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem append_truncate_last (count : ℕ)
    (history : Definition73GrowingHistoryPrefix d M (count + 1)) :
    definition73GrowingHistoryAppend count
      (definition73GrowingHistoryTruncation (Nat.le_succ count) history,
        history.2 (Fin.last count)) = history := by
  apply Prod.ext
  · rfl
  · change Fin.snoc (Fin.init history.2) (history.2 (Fin.last count)) = history.2
    exact Fin.snoc_init_self history.2

/-- Recover the ENTIRE original prefix from its actual retained coordinates
when, and only where, the omitted branch already equals its causal input.
No constraint is placed on a complementary branch or any signed clock. -/
theorem decodeCompressedPrefix_compressPrefix_of_consumed_agree
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count)
    (agree : ∀ (position : Fin count) (branch : Bool),
      branch ∈ branchesAtIndex schedule hpath presentations selection (Fin.castLE bound position) →
      pairCoordinates d (history.2 position).1 branch =
        pairCoordinates d
          (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
            (Fin.castLE bound position)
            (definition73GrowingHistoryPhaseProjection position.val
              (definition73GrowingHistoryTruncation (Nat.le_of_lt position.isLt) history))) branch) :
    decodeCompressedPrefix schedule hpath presentations selection count bound
      (compressPrefix schedule hpath presentations selection count bound history) = history := by
  revert bound history
  induction count with
  | zero =>
      intro bound history _agree
      apply Prod.ext
      · rfl
      · funext position
        exact Fin.elim0 position
  | succ count ih =>
      intro bound history agree
      let previousBound : count ≤ M.atomCount := Nat.le_trans (Nat.le_succ count) bound
      let earlier := definition73GrowingHistoryTruncation (Nat.le_succ count) history
      let index : Fin M.atomCount :=
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩
      let mask := branchesAtIndex schedule hpath presentations selection index
      let incoming := schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
        index (definition73GrowingHistoryPhaseProjection count earlier)
      have earlierRecovered :
          decodeCompressedPrefix schedule hpath presentations selection count previousBound
            (compressPrefix schedule hpath presentations selection count previousBound earlier) =
              earlier := by
        apply ih previousBound earlier
        intro position branch consumed
        exact agree position.castSucc branch consumed
      have lastRecovered :
          decodeOutput mask incoming (compressOutput mask (history.2 (Fin.last count))) =
            history.2 (Fin.last count) := by
        apply decodeOutput_compressOutput_of_selected_agree
        intro branch
        exact agree (Fin.last count) branch.val branch.property
      rw [decodeCompressedPrefix_succ]
      change definition73GrowingHistoryAppend count
        (decodeCompressedPrefix schedule hpath presentations selection count previousBound
          (compressPrefix schedule hpath presentations selection count previousBound earlier),
        decodeOutput mask
          (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
            (definition73GrowingHistoryPhaseProjection count
              (decodeCompressedPrefix schedule hpath presentations selection count previousBound
                (compressPrefix schedule hpath presentations selection count previousBound earlier))))
          (compressOutput mask (history.2 (Fin.last count)))) = history
      rw [earlierRecovered, lastRecovered]
      exact append_truncate_last count history

/-- The displayed consumed-branch agreement is the exact recovery locus,
not a stronger contact condition or an arbitrary-history right inverse. -/
theorem decodeCompressedPrefix_compressPrefix_eq_iff
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count) :
    decodeCompressedPrefix schedule hpath presentations selection count bound
      (compressPrefix schedule hpath presentations selection count bound history) = history ↔
    ∀ (position : Fin count) (branch : Bool),
      branch ∈ branchesAtIndex schedule hpath presentations selection (Fin.castLE bound position) →
      pairCoordinates d (history.2 position).1 branch =
        pairCoordinates d
          (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
            (Fin.castLE bound position)
            (definition73GrowingHistoryPhaseProjection position.val
              (definition73GrowingHistoryTruncation (Nat.le_of_lt position.isLt) history))) branch := by
  constructor
  · intro recovered position branch consumed
    have decoded := decodeCompressedPrefix_consumed schedule hpath presentations selection count bound
      (compressPrefix schedule hpath presentations selection count bound history) position branch consumed
    simpa only [recovered] using decoded
  · exact decodeCompressedPrefix_compressPrefix_of_consumed_agree
      schedule hpath presentations selection count bound history

end

end Boltzmann.Molecule.CompressedPrefixRightInverse
