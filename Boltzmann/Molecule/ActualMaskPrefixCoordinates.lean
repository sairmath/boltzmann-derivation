module

public import Boltzmann.Molecule.Definition814ConsumedBranchLocalCompression
public import Boltzmann.Molecule.Definition73GrowingHistoryTruncation
public import Boltzmann.Molecule.Definition73CausalHistoryIncoming

/-!
# Actual original causal prefix coordinates for one fixed scheduled mask


Locked source: arXiv:2408.07818v3, Definition 8.12 and the proof of
Proposition 8.14, printed pages 71--73. This is the mask-parametric
extraction of the proved original compressed-prefix recursion, not a new
selection or source construction. The supplied finite mask is fixed at
each literal original schedule index; no claim that it arises from a cut,
or that it contains only O branches, is made here.

The recursive product retains EVERY original bottom phase, every
unconsumed Bool phase, and every signed clock. Decoding uses the existing
actual causal incoming reader of the SAME decoded prior prefix. The local
mask split and its inverse are the existing proved coordinate maps.
Compression and decoding are measurable; compression after decoding is
the identity. The reverse identity holds exactly when the omitted original
outputs agree with those causal inputs, with no condition on other phases
or clocks. The proofs are finite-prefix inductions using the original
append/truncation operations, including empty prefixes, empty atom carriers,
empty/full masks, isolated empty ends and every natural dimension.

No measure, kernel, normalization, contact, phase-allocation, or source
identification is asserted. In particular an arbitrary history is not
declared compatible, and no incoming pair or future completion is supplied
independently of the actual earlier history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMaskPrefixCoordinates

open Classical MeasureTheory ConsumedBranchLocalCompression
open MaskedOverlapLocalDisintegration

noncomputable section

variable {M : RawIncidence}

/-- Only original bottoms and the actual complement/time at each visited
schedule index. No cardinality-only replacement of a branch subtype occurs. -/
@[reducible]
def CompressedPrefix (d : ℕ) (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (masks : Fin M.atomCount → Finset Bool) :
    (count : ℕ) → count ≤ M.atomCount → Type
  | 0, _ => Definition73BottomEndPhaseConfiguration d M
  | count + 1, bound =>
      CompressedPrefix d schedule hpath presentations masks count
          (Nat.le_trans (Nat.le_succ count) bound) ×
        CompressedOutput d (masks
          ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)

@[reducible]
private def compressedPrefixMeasurableSpace (d : ℕ)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (masks : Fin M.atomCount → Finset Bool) :
    (count : ℕ) → (bound : count ≤ M.atomCount) →
      MeasurableSpace (CompressedPrefix d schedule hpath presentations masks count bound)
  | 0, _ => inferInstanceAs (MeasurableSpace (Definition73BottomEndPhaseConfiguration d M))
  | count + 1, bound =>
      MeasurableSpace.prod
        (compressedPrefixMeasurableSpace d schedule hpath presentations masks count
          (Nat.le_trans (Nat.le_succ count) bound))
        (inferInstanceAs (MeasurableSpace (CompressedOutput d
          (masks
            ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩))))

/-- The actual recursive product measurable structure, including its
original bottom measurable space at count zero. -/
@[reducible]
instance instMeasurableSpaceCompressedPrefix (d : ℕ)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (masks : Fin M.atomCount → Finset Bool)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    MeasurableSpace (CompressedPrefix d schedule hpath presentations masks count bound) :=
  compressedPrefixMeasurableSpace d schedule hpath presentations masks count bound

variable {d : ℕ}

/-- Causal decode: fill consumed phases from the actual incoming pair of
the decoded PRIOR history, retaining the supplied complement and clock. -/
def decodeCompressedPrefix (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (masks : Fin M.atomCount → Finset Bool) :
    (count : ℕ) → (bound : count ≤ M.atomCount) →
      CompressedPrefix d schedule hpath presentations masks count bound →
        Definition73GrowingHistoryPrefix d M count
  | 0, _, bottom => (bottom, fun position : Fin 0 => Fin.elim0 position)
  | count + 1, bound, compressed =>
      let index : Fin M.atomCount :=
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩
      let earlier := decodeCompressedPrefix schedule hpath presentations masks count
        (Nat.le_trans (Nat.le_succ count) bound) compressed.1
      let incoming := schedule.definition73CausalHistoryIncomingPhasePair
        hpath presentations index (definition73GrowingHistoryPhaseProjection count earlier)
      definition73GrowingHistoryAppend count
        (earlier, decodeOutput (masks index)
          incoming compressed.2)

/-- Projection of an arbitrary existing growing history to exactly its
retained bottom/complement/time coordinates; it imposes no copy equation. -/
def compressPrefix (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (masks : Fin M.atomCount → Finset Bool) :
    (count : ℕ) → (bound : count ≤ M.atomCount) →
      Definition73GrowingHistoryPrefix d M count →
        CompressedPrefix d schedule hpath presentations masks count bound
  | 0, _, history => history.1
  | count + 1, bound, history =>
      (compressPrefix schedule hpath presentations masks count
          (Nat.le_trans (Nat.le_succ count) bound)
          (definition73GrowingHistoryTruncation (Nat.le_succ count) history),
        compressOutput (masks
          ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)
          (history.2 (Fin.last count)))

variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (masks : Fin M.atomCount → Finset Bool)

theorem decodeCompressedPrefix_zero (bound : 0 ≤ M.atomCount)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    decodeCompressedPrefix schedule hpath presentations masks 0 bound bottom =
      (bottom, fun position : Fin 0 => Fin.elim0 position) := rfl

/-- The exact successor is the EXISTING append of a decoded prior and
the local complement-preserving output, with the original scheduled mask. -/
theorem decodeCompressedPrefix_succ (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations masks (count + 1) bound) :
    let index : Fin M.atomCount :=
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩
    let earlier := decodeCompressedPrefix schedule hpath presentations masks count
      (Nat.le_trans (Nat.le_succ count) bound) compressed.1
    let incoming := schedule.definition73CausalHistoryIncomingPhasePair
      hpath presentations index (definition73GrowingHistoryPhaseProjection count earlier)
    decodeCompressedPrefix schedule hpath presentations masks (count + 1) bound compressed =
      definition73GrowingHistoryAppend count
        (earlier, decodeOutput (masks index)
          incoming compressed.2) := rfl

theorem compressPrefix_zero (bound : 0 ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M 0) :
    compressPrefix schedule hpath presentations masks 0 bound history = history.1 := rfl

theorem measurable_decodeCompressedPrefix (count : ℕ) (bound : count ≤ M.atomCount) :
    Measurable (decodeCompressedPrefix (d := d)
      schedule hpath presentations masks count bound) := by
  revert bound
  induction count with
  | zero =>
      intro bound
      exact measurable_id.prodMk measurable_const
  | succ count ih =>
      intro bound
      let previousBound : count ≤ M.atomCount := Nat.le_trans (Nat.le_succ count) bound
      let index : Fin M.atomCount :=
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩
      let mask := masks index
      have hearlier : Measurable (fun compressed :
          CompressedPrefix d schedule hpath presentations masks count previousBound ×
            CompressedOutput d mask =>
          decodeCompressedPrefix schedule hpath presentations masks count previousBound
            compressed.1) := (ih previousBound).comp measurable_fst
      have hincoming : Measurable (fun compressed :
          CompressedPrefix d schedule hpath presentations masks count previousBound ×
            CompressedOutput d mask =>
          schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
            (definition73GrowingHistoryPhaseProjection count
              (decodeCompressedPrefix schedule hpath presentations masks count previousBound
                compressed.1))) :=
        (schedule.measurable_definition73CausalHistoryIncomingPhasePair
          hpath presentations index).comp
            ((measurable_definition73GrowingHistoryPhaseProjection count).comp hearlier)
      have houtput : Measurable (fun compressed :
          CompressedPrefix d schedule hpath presentations masks count previousBound ×
            CompressedOutput d mask =>
          decodeOutput mask
            (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
              (definition73GrowingHistoryPhaseProjection count
                (decodeCompressedPrefix schedule hpath presentations masks count previousBound
                  compressed.1))) compressed.2) :=
        Measurable.comp
          (g := fun point : (PhasePoint d × PhasePoint d) × CompressedOutput d mask =>
            decodeOutput mask point.1 point.2)
          (f := fun compressed :
            CompressedPrefix d schedule hpath presentations masks count previousBound ×
              CompressedOutput d mask =>
            (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
              (definition73GrowingHistoryPhaseProjection count
                (decodeCompressedPrefix schedule hpath presentations masks count previousBound
                  compressed.1)), compressed.2))
          (measurable_decodeOutput (d := d) mask) (hincoming.prodMk measurable_snd)
      exact (measurable_definition73GrowingHistoryAppend (d := d) (M := M) count).comp
        (hearlier.prodMk houtput)

theorem measurable_compressPrefix (count : ℕ) (bound : count ≤ M.atomCount) :
    Measurable (compressPrefix (d := d)
      schedule hpath presentations masks count bound) := by
  revert bound
  induction count with
  | zero =>
      intro bound
      exact measurable_fst
  | succ count ih =>
      intro bound
      change Measurable (fun history : Definition73GrowingHistoryPrefix d M (count + 1) =>
        (compressPrefix schedule hpath presentations masks count
          (Nat.le_trans (Nat.le_succ count) bound)
          (definition73GrowingHistoryTruncation (Nat.le_succ count) history),
        compressOutput (masks
          ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)
          (history.2 (Fin.last count))))
      exact ((ih (Nat.le_trans (Nat.le_succ count) bound)).comp
        (measurable_definition73GrowingHistoryTruncation (d := d) (M := M)
          (Nat.le_succ count))).prodMk
          ((measurable_compressOutput
            (masks
              ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)).comp
                ((measurable_pi_apply (Fin.last count)).comp measurable_snd))

private theorem truncateAppend {count : ℕ}
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) :
    definition73GrowingHistoryTruncation (Nat.le_succ count)
        (definition73GrowingHistoryAppend count (history, output)) = history :=
  (definition73GrowingHistoryTruncation_append (Nat.le_refl count) history output).trans
    (congrFun (definition73GrowingHistoryTruncation_self count) history)

/-- Compressing an actual append retains the whole earlier compressed
prefix and exactly the new complement/time, at its original next index. -/
theorem compressPrefix_append (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count)
    (output : Definition73LocalPhaseTimeOutput d) :
    compressPrefix schedule hpath presentations masks (count + 1) bound
        (definition73GrowingHistoryAppend count (history, output)) =
      (compressPrefix schedule hpath presentations masks count
          (Nat.le_trans (Nat.le_succ count) bound) history,
        compressOutput (masks
          ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩) output) := by
  change
    (compressPrefix schedule hpath presentations masks count
        (Nat.le_trans (Nat.le_succ count) bound)
        (definition73GrowingHistoryTruncation (Nat.le_succ count)
          (definition73GrowingHistoryAppend count (history, output))),
      compressOutput (masks
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)
        ((definition73GrowingHistoryAppend count (history, output)).2 (Fin.last count))) = _
  rw [truncateAppend]
  simp only [definition73GrowingHistoryAppend, Fin.snoc_last]

/-- Decoding one more visited slot retains the entire decoded prior
history, including every original bottom and every earlier signed time. -/
theorem decodeCompressedPrefix_truncate_succ (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations masks (count + 1) bound) :
    definition73GrowingHistoryTruncation (Nat.le_succ count)
        (decodeCompressedPrefix schedule hpath presentations masks (count + 1) bound compressed) =
      decodeCompressedPrefix schedule hpath presentations masks count
        (Nat.le_trans (Nat.le_succ count) bound) compressed.1 := by
  rw [decodeCompressedPrefix_succ]
  exact truncateAppend _ _

/-- Literal castSucc readback retains BOTH the old ordered phase pair
and its signed clock; no previously decoded coordinate is regenerated. -/
theorem decodeCompressedPrefix_old_output (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations masks (count + 1) bound)
    (position : Fin count) :
    (decodeCompressedPrefix schedule hpath presentations masks (count + 1) bound compressed).2
        position.castSucc =
      (decodeCompressedPrefix schedule hpath presentations masks count
        (Nat.le_trans (Nat.le_succ count) bound) compressed.1).2 position := by
  exact congrArg (fun history : Definition73GrowingHistoryPrefix d M count => history.2 position)
    (decodeCompressedPrefix_truncate_succ schedule hpath presentations masks count bound compressed)

/-- The last retained block is recovered exactly: every complementary
original branch and the supplied signed time, even for empty complements. -/
theorem decodeCompressedPrefix_last_compressed (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations masks (count + 1) bound) :
    compressOutput (masks
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)
      ((decodeCompressedPrefix schedule hpath presentations masks (count + 1) bound compressed).2
        (Fin.last count)) = compressed.2 := by
  rw [decodeCompressedPrefix_succ]
  simpa only [definition73GrowingHistoryAppend, Fin.snoc_last] using
    compressOutput_decodeOutput
      (masks
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)
      (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩
        (definition73GrowingHistoryPhaseProjection count
          (decodeCompressedPrefix schedule hpath presentations masks count
            (Nat.le_trans (Nat.le_succ count) bound) compressed.1))) compressed.2

/-- Pointwise left inverse on the independently defined compressed
carrier. All retained coordinates, not merely their counts, are recovered. -/
theorem compressPrefix_decode (count : ℕ) (bound : count ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations masks count bound) :
    compressPrefix schedule hpath presentations masks count bound
        (decodeCompressedPrefix schedule hpath presentations masks count bound compressed) =
      compressed := by
  revert bound
  induction count with
  | zero =>
      intro bound compressed
      rfl
  | succ count ih =>
      intro bound compressed
      rw [decodeCompressedPrefix_succ, compressPrefix_append]
      apply Prod.ext
      · exact ih (Nat.le_trans (Nat.le_succ count) bound) compressed.1
      · exact compressOutput_decodeOutput _ _ compressed.2

/-- The last signed clock is exactly the supplied compressed clock. -/
theorem decodeCompressedPrefix_last_time (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations masks (count + 1) bound) :
    ((decodeCompressedPrefix schedule hpath presentations masks (count + 1) bound compressed).2
      (Fin.last count)).2 = compressed.2.2 := by
  exact congrArg Prod.snd
    (decodeCompressedPrefix_last_compressed schedule hpath presentations masks count bound compressed)

/-- Every last complementary ORIGINAL Bool branch is its supplied coordinate. -/
theorem decodeCompressedPrefix_last_remaining (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations masks (count + 1) bound)
    (branch : Remaining (masks
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)) :
    pairCoordinates d
      ((decodeCompressedPrefix schedule hpath presentations masks (count + 1) bound compressed).2
        (Fin.last count)).1 branch.val = compressed.2.1 branch := by
  exact congrArg
    (fun output : CompressedOutput d (masks
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩) => output.1 branch)
    (decodeCompressedPrefix_last_compressed schedule hpath presentations masks count bound compressed)

/-- The original bottom factor of the independently defined recursive
compressed carrier, without decoding or choosing any output coordinate. -/
def compressedBottom (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (masks : Fin M.atomCount → Finset Bool) :
    (count : ℕ) → (bound : count ≤ M.atomCount) →
      CompressedPrefix d schedule hpath presentations masks count bound →
        Definition73BottomEndPhaseConfiguration d M
  | 0, _, bottom => bottom
  | count + 1, bound, compressed =>
      compressedBottom schedule hpath presentations masks count
        (Nat.le_trans (Nat.le_succ count) bound) compressed.1

/-- ALL original bottom phases are preserved, including fixed and empty
bottom ends; the right side is the actual recursive bottom factor. -/
theorem decodeCompressedPrefix_bottom (count : ℕ) (bound : count ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations masks count bound) :
    (decodeCompressedPrefix schedule hpath presentations masks count bound compressed).1 =
      compressedBottom schedule hpath presentations masks count bound compressed := by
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
    (compressed : CompressedPrefix d schedule hpath presentations masks count bound)
    (position : Fin count) (branch : Bool)
    (consumed : branch ∈ masks
      (Fin.castLE bound position)) :
    pairCoordinates d
        ((decodeCompressedPrefix schedule hpath presentations masks count bound compressed).2
          position).1 branch =
      pairCoordinates d
        (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
          (Fin.castLE bound position)
          (definition73GrowingHistoryPhaseProjection position.val
            (definition73GrowingHistoryTruncation (Nat.le_of_lt position.isLt)
              (decodeCompressedPrefix schedule hpath presentations masks count bound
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
          ((decodeCompressedPrefix schedule hpath presentations masks (count + 1) bound
            compressed).2 (Fin.last count)).1 branch =
          pairCoordinates d
            (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
              ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩
              (definition73GrowingHistoryPhaseProjection count
                (definition73GrowingHistoryTruncation (Nat.le_succ count)
                  (decodeCompressedPrefix schedule hpath presentations masks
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
          ((decodeCompressedPrefix schedule hpath presentations masks count
            (Nat.le_trans (Nat.le_succ count) bound) compressed.1).2 earlier).1 branch =
          pairCoordinates d
            (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
              (Fin.castLE (Nat.le_trans (Nat.le_succ count) bound) earlier)
              (definition73GrowingHistoryPhaseProjection earlier.val
                (definition73GrowingHistoryTruncation
                  (Nat.le_trans (Nat.le_of_lt earlier.isLt) (Nat.le_succ count))
                  (decodeCompressedPrefix schedule hpath presentations masks
                    (count + 1) bound compressed)))) branch
        have truncated : definition73GrowingHistoryTruncation
            (Nat.le_trans (Nat.le_of_lt earlier.isLt) (Nat.le_succ count))
            (decodeCompressedPrefix schedule hpath presentations masks
              (count + 1) bound compressed) =
            definition73GrowingHistoryTruncation (Nat.le_of_lt earlier.isLt)
              (decodeCompressedPrefix schedule hpath presentations masks count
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
    (presentations : M.Definition73AtomBranchPresentationFamily) (masks : Fin M.atomCount → Finset Bool)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count)
    (agree : ∀ (position : Fin count) (branch : Bool),
      branch ∈ masks (Fin.castLE bound position) →
      pairCoordinates d (history.2 position).1 branch =
        pairCoordinates d
          (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
            (Fin.castLE bound position)
            (definition73GrowingHistoryPhaseProjection position.val
              (definition73GrowingHistoryTruncation (Nat.le_of_lt position.isLt) history))) branch) :
    decodeCompressedPrefix schedule hpath presentations masks count bound
      (compressPrefix schedule hpath presentations masks count bound history) = history := by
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
      let mask := masks index
      let incoming := schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
        index (definition73GrowingHistoryPhaseProjection count earlier)
      have earlierRecovered :
          decodeCompressedPrefix schedule hpath presentations masks count previousBound
            (compressPrefix schedule hpath presentations masks count previousBound earlier) =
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
        (decodeCompressedPrefix schedule hpath presentations masks count previousBound
          (compressPrefix schedule hpath presentations masks count previousBound earlier),
        decodeOutput mask
          (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
            (definition73GrowingHistoryPhaseProjection count
              (decodeCompressedPrefix schedule hpath presentations masks count previousBound
                (compressPrefix schedule hpath presentations masks count previousBound earlier))))
          (compressOutput mask (history.2 (Fin.last count)))) = history
      rw [earlierRecovered, lastRecovered]
      exact append_truncate_last count history

/-- The displayed consumed-branch agreement is the exact recovery locus,
not a stronger contact condition or an arbitrary-history right inverse. -/
theorem decodeCompressedPrefix_compressPrefix_eq_iff
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (masks : Fin M.atomCount → Finset Bool)
    (count : ℕ) (bound : count ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M count) :
    decodeCompressedPrefix schedule hpath presentations masks count bound
      (compressPrefix schedule hpath presentations masks count bound history) = history ↔
    ∀ (position : Fin count) (branch : Bool),
      branch ∈ masks (Fin.castLE bound position) →
      pairCoordinates d (history.2 position).1 branch =
        pairCoordinates d
          (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
            (Fin.castLE bound position)
            (definition73GrowingHistoryPhaseProjection position.val
              (definition73GrowingHistoryTruncation (Nat.le_of_lt position.isLt) history))) branch := by
  constructor
  · intro recovered position branch consumed
    have decoded := decodeCompressedPrefix_consumed schedule hpath presentations masks count bound
      (compressPrefix schedule hpath presentations masks count bound history) position branch consumed
    simpa only [recovered] using decoded
  · exact decodeCompressedPrefix_compressPrefix_of_consumed_agree
      schedule hpath presentations masks count bound history

end

end Boltzmann.Molecule.ActualMaskPrefixCoordinates
