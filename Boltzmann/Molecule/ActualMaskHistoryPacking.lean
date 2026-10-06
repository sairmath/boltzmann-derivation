module

public import Boltzmann.Molecule.ActualMaskPrefixCoordinates

/-!
# Packing one fixed scheduled mask into the original causal history


Locked source: arXiv:2408.07818v3, Definition 7.3 / Proposition 7.5,
printed pp. 64--67, and Definition 8.12 / Proposition 8.14, pp. 71--73.

The finite-product packing proof is extracted from the existing actual
complementary history chart. It uses C1866's fixed original scheduled mask,
not a new selection framework. The domain is EVERY original bottom phase
times the literal dependent family of remaining-phase/signed-clock blocks
at each visited index. The chart and its inverse are measurable, including
empty prefixes and empty masks or complementary carriers.

The actual decoder and existing terminal-history equivalence restore the
original atom labels. Every supplied bottom, remaining Bool phase and
signed clock has exact pointwise readback. Projecting that full history
back to these same coordinates is a left inverse, with no source,
compatibility or measure premise. Consumed phases are filled only by the
existing causal reader of the decoded prior history.

No arbitrary-history right inverse, volume or source identification,
Jacobian, kernel, contact, positivity, atom-kind or mask-provenance claim
is made here. Original fixed and isolated empty bottom ends remain present.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMaskHistoryPacking

open Classical MeasureTheory MaskedOverlapLocalDisintegration
open ConsumedBranchLocalCompression ActualMaskPrefixCoordinates

noncomputable section

variable {M : RawIncidence}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (masks : Fin M.atomCount → Finset Bool)

/-- Exact finite pack/unpack chart for the original bottom factor and
every visited dependent mask-complement/time block. -/
def prefixMeasurableEquiv (d : ℕ) :
    (count : ℕ) → (bound : count ≤ M.atomCount) →
      (Definition73BottomEndPhaseConfiguration d M ×
        (∀ index : Fin count, CompressedOutput d
          (masks (Fin.castLE bound index)))) ≃ᵐ
        CompressedPrefix d schedule hpath presentations masks count bound
  | 0, _ =>
      { toEquiv :=
          { toFun := Prod.fst
            invFun := fun bottom => (bottom, fun index => Fin.elim0 index)
            left_inv := by
              intro input
              apply Prod.ext
              · rfl
              · funext index
                exact Fin.elim0 index
            right_inv := fun _ => rfl }
        measurable_toFun := measurable_fst
        measurable_invFun := measurable_id.prodMk measurable_const }
  | count + 1, bound =>
      let prior := prefixMeasurableEquiv d count (Nat.le_trans (Nat.le_succ count) bound)
      { toEquiv :=
          { toFun := fun input =>
              (prior (input.1, fun index => input.2 index.castSucc), input.2 (Fin.last count))
            invFun := fun compressed =>
              ((prior.symm compressed.1).1, Fin.snoc (prior.symm compressed.1).2 compressed.2)
            left_inv := by
              intro input
              simp only [MeasurableEquiv.symm_apply_apply]
              exact Prod.ext rfl (Fin.snoc_init_self input.2)
            right_inv := by
              intro compressed
              apply Prod.ext
              · simp only [Fin.snoc_castSucc]
                exact prior.apply_symm_apply compressed.1
              · simp only [Fin.snoc_last] }
        measurable_toFun :=
          (prior.measurable.comp (measurable_fst.prodMk
            (measurable_pi_iff.mpr fun index =>
              (measurable_pi_apply index.castSucc).comp measurable_snd))).prodMk
                ((measurable_pi_apply (Fin.last count)).comp measurable_snd)
        measurable_invFun := by
          have previous : Measurable (fun compressed :
              CompressedPrefix d schedule hpath presentations masks (count + 1) bound =>
                prior.symm compressed.1) := prior.symm.measurable.comp measurable_fst
          refine previous.fst.prodMk (measurable_pi_iff.mpr ?_)
          intro index
          refine Fin.lastCases ?_ (fun earlier => ?_) index
          · simp only [Fin.snoc_last]
            exact (measurable_snd : Measurable (fun compressed :
              CompressedPrefix d schedule hpath presentations masks (count + 1) bound =>
                compressed.2))
          · simp only [Fin.snoc_castSucc]
            exact (measurable_pi_apply earlier).comp previous.snd }

theorem decodePrefix_bottom (d count : ℕ) (bound : count ≤ M.atomCount)
    (input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin count, CompressedOutput d
        (masks (Fin.castLE bound index)))) :
    (decodeCompressedPrefix schedule hpath presentations masks count bound
      (prefixMeasurableEquiv schedule hpath presentations masks d count bound input)).1 =
        input.1 := by
  revert bound
  induction count with
  | zero =>
      intro bound input
      rfl
  | succ count ih =>
      intro bound input
      exact ih (Nat.le_trans (Nat.le_succ count) bound)
        (input.1, fun index => input.2 index.castSucc)

theorem decodePrefix_compress (d count : ℕ) (bound : count ≤ M.atomCount)
    (input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin count, CompressedOutput d
        (masks (Fin.castLE bound index))))
    (position : Fin count) :
    compressOutput (masks (Fin.castLE bound position))
      ((decodeCompressedPrefix schedule hpath presentations masks count bound
        (prefixMeasurableEquiv schedule hpath presentations masks d count bound input)).2
          position) = input.2 position := by
  revert position input bound
  induction count with
  | zero =>
      intro bound input position
      exact Fin.elim0 position
  | succ count ih =>
      intro bound input position
      refine Fin.lastCases ?_ (fun earlier => ?_) position
      · exact decodeCompressedPrefix_last_compressed schedule hpath presentations masks
          count bound
          (prefixMeasurableEquiv schedule hpath presentations masks d (count + 1) bound input)
      · rw [decodeCompressedPrefix_old_output]
        exact ih (Nat.le_trans (Nat.le_succ count) bound)
          (input.1, fun index => input.2 index.castSucc) earlier

/-- Decode the packed terminal prefix through the EXISTING terminal
history chart, restoring original atoms without completing future outputs. -/
def decodedHistory {d : ℕ} (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ∀ index : Fin M.atomCount, CompressedOutput d (masks index)) :
    Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) :=
  schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
    (decodeCompressedPrefix schedule hpath presentations masks M.atomCount (Nat.le_refl _)
      (prefixMeasurableEquiv schedule hpath presentations masks d M.atomCount
        (Nat.le_refl _) (bottom, coordinates)))

/-- Measurability is joint in ALL original bottom and retained coordinates. -/
theorem measurable_decodedHistory (d : ℕ) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin M.atomCount, CompressedOutput d (masks index)) =>
        decodedHistory schedule hpath presentations masks input.1 input.2) :=
  schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable.comp
    ((measurable_decodeCompressedPrefix schedule hpath presentations masks
      M.atomCount (Nat.le_refl _)).comp
        (prefixMeasurableEquiv schedule hpath presentations masks d M.atomCount
          (Nat.le_refl _)).measurable)

/-- Every original bottom phase is unchanged, including fixed and empty ends. -/
theorem decodedHistory_bottom {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ∀ index : Fin M.atomCount, CompressedOutput d (masks index)) :
    (decodedHistory schedule hpath presentations masks bottom coordinates).1 = bottom :=
  decodePrefix_bottom schedule hpath presentations masks d M.atomCount (Nat.le_refl _)
    (bottom, coordinates)

/-- The decoded full phase/time output family has ORIGINAL atom labels. -/
def decodedOutputs {d : ℕ} (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ∀ index : Fin M.atomCount, CompressedOutput d (masks index)) :
    M.Atom → Definition73LocalPhaseTimeOutput d :=
  (decodedHistory schedule hpath presentations masks bottom coordinates).2

theorem measurable_decodedOutputs (d : ℕ) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin M.atomCount, CompressedOutput d (masks index)) =>
        decodedOutputs schedule hpath presentations masks input.1 input.2) :=
  (measurable_decodedHistory schedule hpath presentations masks d).snd

/-- At each genuine schedule index the WHOLE remaining-phase/time block
is exactly the one supplied to the finite-product chart. -/
theorem decodedOutputs_compress {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ∀ index : Fin M.atomCount, CompressedOutput d (masks index))
    (index : Fin M.atomCount) :
    compressOutput (masks index)
      (decodedOutputs schedule hpath presentations masks bottom coordinates (schedule.atomAt index)) =
        coordinates index := by
  change compressOutput _
    ((decodeCompressedPrefix schedule hpath presentations masks M.atomCount (Nat.le_refl _)
      (prefixMeasurableEquiv schedule hpath presentations masks d M.atomCount
        (Nat.le_refl _) (bottom, coordinates))).2
          (schedule.indexOf (schedule.atomAt index))) = _
  rw [schedule.indexOf_atomAt]
  exact decodePrefix_compress schedule hpath presentations masks d M.atomCount (Nat.le_refl _)
    (bottom, coordinates) index

/-- Literal original Bool-phase recovery, not a cardinality-only reindexing. -/
theorem decodedOutputs_remaining {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ∀ index : Fin M.atomCount, CompressedOutput d (masks index))
    (index : Fin M.atomCount) (branch : Remaining (masks index)) :
    pairCoordinates d
      (decodedOutputs schedule hpath presentations masks bottom coordinates
        (schedule.atomAt index)).1 branch.val = (coordinates index).1 branch := by
  exact congrArg (fun output : CompressedOutput d (masks index) => output.1 branch)
    (decodedOutputs_compress schedule hpath presentations masks bottom coordinates index)

/-- The original signed clock at each scheduled atom is retained exactly. -/
theorem decodedOutputs_time {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ∀ index : Fin M.atomCount, CompressedOutput d (masks index))
    (index : Fin M.atomCount) :
    (decodedOutputs schedule hpath presentations masks bottom coordinates
      (schedule.atomAt index)).2 = (coordinates index).2 := by
  exact congrArg Prod.snd
    (decodedOutputs_compress schedule hpath presentations masks bottom coordinates index)

/-- Project an arbitrary original history to the SAME bottom and scheduled
remaining-phase/time blocks. No compatibility is imposed by this projection. -/
def projectHistory {d : ℕ}
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin M.atomCount, CompressedOutput d (masks index)) :=
  (history.1, fun index => compressOutput (masks index) (history.2 (schedule.atomAt index)))

theorem measurable_projectHistory (d : ℕ) :
    Measurable (projectHistory (d := d) schedule masks) := by
  exact measurable_fst.prodMk (measurable_pi_iff.mpr fun index =>
    (measurable_compressOutput (masks index)).comp
      ((measurable_pi_apply (schedule.atomAt index)).comp measurable_snd))

/-- Pointwise project-after-decode recovery of ALL supplied coordinates,
including every original bottom, signed clock and empty indexed product. -/
theorem projectHistory_decodedHistory {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ∀ index : Fin M.atomCount, CompressedOutput d (masks index)) :
    projectHistory schedule masks
      (decodedHistory schedule hpath presentations masks bottom coordinates) =
        (bottom, coordinates) := by
  apply Prod.ext
  · exact decodedHistory_bottom schedule hpath presentations masks bottom coordinates
  · funext index
    exact decodedOutputs_compress schedule hpath presentations masks bottom coordinates index

end

end Boltzmann.Molecule.ActualMaskHistoryPacking
