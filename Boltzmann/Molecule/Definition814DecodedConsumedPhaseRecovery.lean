module

public import Boltzmann.Molecule.Definition814CompressedPrefixCoordinates

/-!
# Every decoded consumed branch is the actual causal incoming branch

The coordinate decoder is checked at EVERY visited original schedule index.
Its consumed Bool branch equals the same branch of the EXISTING causal
incoming pair, read from the literal earlier truncation of that SAME decoded
history. Later decoded outputs cannot change that earlier reader. Original
bottom phases are retained by the recursive product without any replacement.

These are pointwise coordinate identities on arbitrary compressed prefixes.
They impose no kernel, measure, contact, dimension or radius hypotheses and
do not identify any original source with an independent product. Every
complementary branch and every signed clock remain the coordinates supplied
to the existing decoder; no future completion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.DecodedConsumedPhaseRecovery

open Classical MeasureTheory
open ConsumedMaskScheduleGrouping MaskedOverlapLocalDisintegration
open ConsumedBranchLocalCompression CompressedPrefixCoordinates

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The original bottom factor of the independently defined recursive
compressed carrier, without decoding or choosing any output coordinate. -/
def compressedBottom (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom) :
    (count : ℕ) → (bound : count ≤ M.atomCount) →
      CompressedPrefix d schedule hpath presentations selection count bound →
        Definition73BottomEndPhaseConfiguration d M
  | 0, _, bottom => bottom
  | count + 1, bound, compressed =>
      compressedBottom schedule hpath presentations selection count
        (Nat.le_trans (Nat.le_succ count) bound) compressed.1

variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

/-- ALL original bottom phases are preserved, including fixed and empty
bottom ends; the right side is the actual recursive bottom factor. -/
theorem decodeCompressedPrefix_bottom (count : ℕ) (bound : count ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations selection count bound) :
    (decodeCompressedPrefix schedule hpath presentations selection count bound compressed).1 =
      compressedBottom schedule hpath presentations selection count bound compressed := by
  revert bound
  induction count with
  | zero =>
      intro bound compressed
      rfl
  | succ count ih =>
      intro bound compressed
      exact ih (Nat.le_trans (Nat.le_succ count) bound) compressed.1

/-- Every visited consumed ORIGINAL Bool branch is copied from the actual
incoming phase at that SAME original schedule index. The causal reader sees
the literal earlier truncation of the entire decoded history, not a new
independent phase input. No assumption on any source law is used. -/
theorem decodeCompressedPrefix_consumed (count : ℕ) (bound : count ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations selection count bound)
    (position : Fin count) (branch : Bool)
    (consumed : branch ∈ branchesAtIndex schedule hpath presentations selection
      (Fin.castLE bound position)) :
    pairCoordinates d
        ((decodeCompressedPrefix schedule hpath presentations selection count bound compressed).2
          position).1 branch =
      pairCoordinates d
        (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
          (Fin.castLE bound position)
          (definition73GrowingHistoryPhaseProjection position.val
            (definition73GrowingHistoryTruncation (Nat.le_of_lt position.isLt)
              (decodeCompressedPrefix schedule hpath presentations selection count bound
                compressed)))) branch := by
  revert consumed branch position compressed bound
  induction count with
  | zero =>
      intro bound compressed position
      exact Fin.elim0 position
  | succ count ih =>
      intro bound compressed position
      refine Fin.lastCases ?_ (fun earlier => ?_) position
      · intro branch consumed
        change pairCoordinates d
          ((decodeCompressedPrefix schedule hpath presentations selection (count + 1) bound
            compressed).2 (Fin.last count)).1 branch =
          pairCoordinates d
            (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
              ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩
              (definition73GrowingHistoryPhaseProjection count
                (definition73GrowingHistoryTruncation (Nat.le_succ count)
                  (decodeCompressedPrefix schedule hpath presentations selection
                    (count + 1) bound compressed)))) branch
        rw [decodeCompressedPrefix_truncate_succ, decodeCompressedPrefix_succ]
        simp only [definition73GrowingHistoryAppend, Fin.snoc_last]
        exact decodeOutput_selected (d := d) _ _ _ ⟨branch, consumed⟩
      · intro branch consumed
        have indexEq : Fin.castLE bound earlier.castSucc =
            Fin.castLE (Nat.le_trans (Nat.le_succ count) bound) earlier := by
          apply Fin.ext
          rfl
        rw [indexEq] at consumed
        rw [decodeCompressedPrefix_old_output]
        change pairCoordinates d
          ((decodeCompressedPrefix schedule hpath presentations selection count
            (Nat.le_trans (Nat.le_succ count) bound) compressed.1).2 earlier).1 branch =
          pairCoordinates d
            (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
              (Fin.castLE (Nat.le_trans (Nat.le_succ count) bound) earlier)
              (definition73GrowingHistoryPhaseProjection earlier.val
                (definition73GrowingHistoryTruncation
                  (Nat.le_trans (Nat.le_of_lt earlier.isLt) (Nat.le_succ count))
                  (decodeCompressedPrefix schedule hpath presentations selection
                    (count + 1) bound compressed)))) branch
        have truncated : definition73GrowingHistoryTruncation
            (Nat.le_trans (Nat.le_of_lt earlier.isLt) (Nat.le_succ count))
            (decodeCompressedPrefix schedule hpath presentations selection
              (count + 1) bound compressed) =
            definition73GrowingHistoryTruncation (Nat.le_of_lt earlier.isLt)
              (decodeCompressedPrefix schedule hpath presentations selection count
                (Nat.le_trans (Nat.le_succ count) bound) compressed.1) := by
          rw [decodeCompressedPrefix_succ]
          exact definition73GrowingHistoryTruncation_append (Nat.le_of_lt earlier.isLt) _ _
        exact (ih (Nat.le_trans (Nat.le_succ count) bound)
          compressed.1 earlier branch consumed).trans
          (congrArg (fun prior : Definition73GrowingHistoryPrefix d M earlier.val =>
            pairCoordinates d
              (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
                (Fin.castLE (Nat.le_trans (Nat.le_succ count) bound) earlier)
                (definition73GrowingHistoryPhaseProjection earlier.val prior)) branch)
            truncated.symm)

end

end Boltzmann.Molecule.DecodedConsumedPhaseRecovery
