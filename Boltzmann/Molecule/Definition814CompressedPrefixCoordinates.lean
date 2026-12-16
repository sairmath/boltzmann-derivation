module

public import Boltzmann.Molecule.Definition814ConsumedBranchLocalCompression
public import Boltzmann.Molecule.Definition814ConsumedMaskScheduleGrouping
public import Boltzmann.Molecule.Definition73GrowingHistoryTruncation
public import Boltzmann.Molecule.Definition73CausalHistoryIncoming

/-!
# Causal coordinates omitting exactly the consumed original output branches

The independent carrier is a bounded recursive product. It starts with
EVERY original bottom phase. Each successor appends the literal complement
of that original atom's consumed Bool mask and its signed time. The count
contains only visited outputs; no future value is supplied or completed.

The decoder first decodes the earlier prefix, then uses its EXISTING actual
causal incoming pair to fill only the consumed branch coordinates. Every
complement branch and the supplied time are retained by the local decoder.
The result is appended to the EXISTING growing-history carrier. Compression
back to the retained coordinates is a pointwise left inverse of decoding.

The product measurable space and both coordinate maps are constructed by
finite recursion, before any source kernel. These are coordinate statements,
not an original-source marginal, clock law, kernel equality, contact-support
assertion or fixed-end cut composition. Empty masks, both consumed branches,
empty prefixes, empty atom carriers and every natural dimension are allowed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompressedPrefixCoordinates

open Classical MeasureTheory
open ConsumedMaskScheduleGrouping ConsumedBranchLocalCompression

noncomputable section

variable {M : RawIncidence}

/-- Only original bottoms and the actual complement/time at each visited
schedule index. No cardinality-only replacement of a branch subtype occurs. -/
@[reducible]
def CompressedPrefix (d : ℕ) (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom) :
    (count : ℕ) → count ≤ M.atomCount → Type
  | 0, _ => Definition73BottomEndPhaseConfiguration d M
  | count + 1, bound =>
      CompressedPrefix d schedule hpath presentations selection count
          (Nat.le_trans (Nat.le_succ count) bound) ×
        CompressedOutput d (branchesAtIndex schedule hpath presentations selection
          ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)

@[reducible]
private def compressedPrefixMeasurableSpace (d : ℕ)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom) :
    (count : ℕ) → (bound : count ≤ M.atomCount) →
      MeasurableSpace (CompressedPrefix d schedule hpath presentations selection count bound)
  | 0, _ => inferInstanceAs (MeasurableSpace (Definition73BottomEndPhaseConfiguration d M))
  | count + 1, bound =>
      MeasurableSpace.prod
        (compressedPrefixMeasurableSpace d schedule hpath presentations selection count
          (Nat.le_trans (Nat.le_succ count) bound))
        (inferInstanceAs (MeasurableSpace (CompressedOutput d
          (branchesAtIndex schedule hpath presentations selection
            ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩))))

/-- The actual recursive product measurable structure, including its
original bottom measurable space at count zero. -/
@[reducible]
instance instMeasurableSpaceCompressedPrefix (d : ℕ)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    MeasurableSpace (CompressedPrefix d schedule hpath presentations selection count bound) :=
  compressedPrefixMeasurableSpace d schedule hpath presentations selection count bound

variable {d : ℕ}

/-- Causal decode: fill consumed phases from the actual incoming pair of
the decoded PRIOR history, retaining the supplied complement and clock. -/
def decodeCompressedPrefix (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom) :
    (count : ℕ) → (bound : count ≤ M.atomCount) →
      CompressedPrefix d schedule hpath presentations selection count bound →
        Definition73GrowingHistoryPrefix d M count
  | 0, _, bottom => (bottom, fun position : Fin 0 => Fin.elim0 position)
  | count + 1, bound, compressed =>
      let index : Fin M.atomCount :=
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩
      let earlier := decodeCompressedPrefix schedule hpath presentations selection count
        (Nat.le_trans (Nat.le_succ count) bound) compressed.1
      let incoming := schedule.definition73CausalHistoryIncomingPhasePair
        hpath presentations index (definition73GrowingHistoryPhaseProjection count earlier)
      definition73GrowingHistoryAppend count
        (earlier, decodeOutput (branchesAtIndex schedule hpath presentations selection index)
          incoming compressed.2)

/-- Projection of an arbitrary existing growing history to exactly its
retained bottom/complement/time coordinates; it imposes no copy equation. -/
def compressPrefix (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom) :
    (count : ℕ) → (bound : count ≤ M.atomCount) →
      Definition73GrowingHistoryPrefix d M count →
        CompressedPrefix d schedule hpath presentations selection count bound
  | 0, _, history => history.1
  | count + 1, bound, history =>
      (compressPrefix schedule hpath presentations selection count
          (Nat.le_trans (Nat.le_succ count) bound)
          (definition73GrowingHistoryTruncation (Nat.le_succ count) history),
        compressOutput (branchesAtIndex schedule hpath presentations selection
          ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)
          (history.2 (Fin.last count)))

variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

theorem decodeCompressedPrefix_zero (bound : 0 ≤ M.atomCount)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    decodeCompressedPrefix schedule hpath presentations selection 0 bound bottom =
      (bottom, fun position : Fin 0 => Fin.elim0 position) := rfl

/-- The exact successor is the EXISTING append of a decoded prior and
the local complement-preserving output, with the original scheduled mask. -/
theorem decodeCompressedPrefix_succ (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations selection (count + 1) bound) :
    let index : Fin M.atomCount :=
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩
    let earlier := decodeCompressedPrefix schedule hpath presentations selection count
      (Nat.le_trans (Nat.le_succ count) bound) compressed.1
    let incoming := schedule.definition73CausalHistoryIncomingPhasePair
      hpath presentations index (definition73GrowingHistoryPhaseProjection count earlier)
    decodeCompressedPrefix schedule hpath presentations selection (count + 1) bound compressed =
      definition73GrowingHistoryAppend count
        (earlier, decodeOutput (branchesAtIndex schedule hpath presentations selection index)
          incoming compressed.2) := rfl

theorem compressPrefix_zero (bound : 0 ≤ M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M 0) :
    compressPrefix schedule hpath presentations selection 0 bound history = history.1 := rfl

theorem measurable_decodeCompressedPrefix (count : ℕ) (bound : count ≤ M.atomCount) :
    Measurable (decodeCompressedPrefix (d := d)
      schedule hpath presentations selection count bound) := by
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
      let mask := branchesAtIndex schedule hpath presentations selection index
      have hearlier : Measurable (fun compressed :
          CompressedPrefix d schedule hpath presentations selection count previousBound ×
            CompressedOutput d mask =>
          decodeCompressedPrefix schedule hpath presentations selection count previousBound
            compressed.1) := (ih previousBound).comp measurable_fst
      have hincoming : Measurable (fun compressed :
          CompressedPrefix d schedule hpath presentations selection count previousBound ×
            CompressedOutput d mask =>
          schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
            (definition73GrowingHistoryPhaseProjection count
              (decodeCompressedPrefix schedule hpath presentations selection count previousBound
                compressed.1))) :=
        (schedule.measurable_definition73CausalHistoryIncomingPhasePair
          hpath presentations index).comp
            ((measurable_definition73GrowingHistoryPhaseProjection count).comp hearlier)
      have houtput : Measurable (fun compressed :
          CompressedPrefix d schedule hpath presentations selection count previousBound ×
            CompressedOutput d mask =>
          decodeOutput mask
            (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
              (definition73GrowingHistoryPhaseProjection count
                (decodeCompressedPrefix schedule hpath presentations selection count previousBound
                  compressed.1))) compressed.2) :=
        Measurable.comp
          (g := fun point : (PhasePoint d × PhasePoint d) × CompressedOutput d mask =>
            decodeOutput mask point.1 point.2)
          (f := fun compressed :
            CompressedPrefix d schedule hpath presentations selection count previousBound ×
              CompressedOutput d mask =>
            (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
              (definition73GrowingHistoryPhaseProjection count
                (decodeCompressedPrefix schedule hpath presentations selection count previousBound
                  compressed.1)), compressed.2))
          (measurable_decodeOutput (d := d) mask) (hincoming.prodMk measurable_snd)
      exact (measurable_definition73GrowingHistoryAppend (d := d) (M := M) count).comp
        (hearlier.prodMk houtput)

theorem measurable_compressPrefix (count : ℕ) (bound : count ≤ M.atomCount) :
    Measurable (compressPrefix (d := d)
      schedule hpath presentations selection count bound) := by
  revert bound
  induction count with
  | zero =>
      intro bound
      exact measurable_fst
  | succ count ih =>
      intro bound
      change Measurable (fun history : Definition73GrowingHistoryPrefix d M (count + 1) =>
        (compressPrefix schedule hpath presentations selection count
          (Nat.le_trans (Nat.le_succ count) bound)
          (definition73GrowingHistoryTruncation (Nat.le_succ count) history),
        compressOutput (branchesAtIndex schedule hpath presentations selection
          ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)
          (history.2 (Fin.last count))))
      exact ((ih (Nat.le_trans (Nat.le_succ count) bound)).comp
        (measurable_definition73GrowingHistoryTruncation (d := d) (M := M)
          (Nat.le_succ count))).prodMk
          ((measurable_compressOutput
            (branchesAtIndex schedule hpath presentations selection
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
    compressPrefix schedule hpath presentations selection (count + 1) bound
        (definition73GrowingHistoryAppend count (history, output)) =
      (compressPrefix schedule hpath presentations selection count
          (Nat.le_trans (Nat.le_succ count) bound) history,
        compressOutput (branchesAtIndex schedule hpath presentations selection
          ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩) output) := by
  change
    (compressPrefix schedule hpath presentations selection count
        (Nat.le_trans (Nat.le_succ count) bound)
        (definition73GrowingHistoryTruncation (Nat.le_succ count)
          (definition73GrowingHistoryAppend count (history, output))),
      compressOutput (branchesAtIndex schedule hpath presentations selection
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)
        ((definition73GrowingHistoryAppend count (history, output)).2 (Fin.last count))) = _
  rw [truncateAppend]
  simp only [definition73GrowingHistoryAppend, Fin.snoc_last]

/-- Decoding one more visited slot retains the entire decoded prior
history, including every original bottom and every earlier signed time. -/
theorem decodeCompressedPrefix_truncate_succ (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations selection (count + 1) bound) :
    definition73GrowingHistoryTruncation (Nat.le_succ count)
        (decodeCompressedPrefix schedule hpath presentations selection (count + 1) bound compressed) =
      decodeCompressedPrefix schedule hpath presentations selection count
        (Nat.le_trans (Nat.le_succ count) bound) compressed.1 := by
  rw [decodeCompressedPrefix_succ]
  exact truncateAppend _ _

/-- Literal castSucc readback retains BOTH the old ordered phase pair
and its signed clock; no previously decoded coordinate is regenerated. -/
theorem decodeCompressedPrefix_old_output (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations selection (count + 1) bound)
    (position : Fin count) :
    (decodeCompressedPrefix schedule hpath presentations selection (count + 1) bound compressed).2
        position.castSucc =
      (decodeCompressedPrefix schedule hpath presentations selection count
        (Nat.le_trans (Nat.le_succ count) bound) compressed.1).2 position := by
  exact congrArg (fun history : Definition73GrowingHistoryPrefix d M count => history.2 position)
    (decodeCompressedPrefix_truncate_succ schedule hpath presentations selection count bound compressed)

/-- The last retained block is recovered exactly: every complementary
original branch and the supplied signed time, even for empty complements. -/
theorem decodeCompressedPrefix_last_compressed (count : ℕ) (bound : count + 1 ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations selection (count + 1) bound) :
    compressOutput (branchesAtIndex schedule hpath presentations selection
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)
      ((decodeCompressedPrefix schedule hpath presentations selection (count + 1) bound compressed).2
        (Fin.last count)) = compressed.2 := by
  rw [decodeCompressedPrefix_succ]
  simpa only [definition73GrowingHistoryAppend, Fin.snoc_last] using
    compressOutput_decodeOutput
      (branchesAtIndex schedule hpath presentations selection
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩)
      (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations
        ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) bound⟩
        (definition73GrowingHistoryPhaseProjection count
          (decodeCompressedPrefix schedule hpath presentations selection count
            (Nat.le_trans (Nat.le_succ count) bound) compressed.1))) compressed.2

/-- Pointwise left inverse on the independently defined compressed
carrier. All retained coordinates, not merely their counts, are recovered. -/
theorem compressPrefix_decode (count : ℕ) (bound : count ≤ M.atomCount)
    (compressed : CompressedPrefix d schedule hpath presentations selection count bound) :
    compressPrefix schedule hpath presentations selection count bound
        (decodeCompressedPrefix schedule hpath presentations selection count bound compressed) =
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

end

end Boltzmann.Molecule.CompressedPrefixCoordinates
