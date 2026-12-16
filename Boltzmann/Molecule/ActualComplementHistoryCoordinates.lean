module

public import Boltzmann.Molecule.ActualComplementScheduleVolume
public import Boltzmann.Molecule.Definition814CompressedPrefixCoordinates

/-!
# Actual complementary coordinates packed into the original causal history

Locked paper: Definition 7.3 and Proposition 7.5, printed pp. 64--67,
and Definition 8.12 / Proposition 8.14, printed pp. 72--74.

The existing complementary schedule chart is packed into the EXISTING
recursive `CompressedPrefix`. The packing and unpacking are inverse
measurable finite-product coordinate maps. Each successor keeps the same
prior prefix and appends exactly that original atom's remaining phases and
signed clock. No new history carrier or source kernel is introduced.

The existing causal decoder and inverse terminal-history chart then give
actual original atom outputs. Every supplied unconsumed original Bool
phase and every signed clock is recovered exactly, while all original
bottom phases, including empty and fixed ends, are unchanged. Consumed
phases are filled by the existing earlier-history incoming reader.

These are coordinate and measurability statements only. No global measure
transport, radial substitution, image theorem, residual inverse, contact
condition, positivity premise, or source identification is asserted.
Empty atom and empty remaining-phase carriers use the same definitions.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementHistoryCoordinates

open Classical MeasureTheory
open ActualConsumedResidualSlice ActualMaskedBranchRemainder
open ActualComplementScheduleVolume ConsumedMaskScheduleGrouping
open MaskedOverlapLocalDisintegration ConsumedBranchLocalCompression
open CompressedPrefixCoordinates

noncomputable section

variable {M : RawIncidence}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

private def prefixMeasurableEquiv (d : ℕ) :
    (count : ℕ) → (bound : count ≤ M.atomCount) →
      (Definition73BottomEndPhaseConfiguration d M ×
        (∀ index : Fin count, CompressedOutput d
          (branchesAtIndex schedule hpath presentations selection (Fin.castLE bound index)))) ≃ᵐ
        CompressedPrefix d schedule hpath presentations selection count bound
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
              CompressedPrefix d schedule hpath presentations selection (count + 1) bound =>
                prior.symm compressed.1) := prior.symm.measurable.comp measurable_fst
          refine previous.fst.prodMk (measurable_pi_iff.mpr ?_)
          intro index
          refine Fin.lastCases ?_ (fun earlier => ?_) index
          · simp only [Fin.snoc_last]
            exact (measurable_snd : Measurable (fun compressed :
              CompressedPrefix d schedule hpath presentations selection (count + 1) bound =>
                compressed.2))
          · simp only [Fin.snoc_castSucc]
            exact (measurable_pi_apply earlier).comp previous.snd }

private theorem decode_prefix_bottom (d count : ℕ) (bound : count ≤ M.atomCount)
    (input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin count, CompressedOutput d
        (branchesAtIndex schedule hpath presentations selection (Fin.castLE bound index)))) :
    (decodeCompressedPrefix schedule hpath presentations selection count bound
      (prefixMeasurableEquiv schedule hpath presentations selection d count bound input)).1 =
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

private theorem decode_prefix_compress (d count : ℕ) (bound : count ≤ M.atomCount)
    (input : Definition73BottomEndPhaseConfiguration d M ×
      (∀ index : Fin count, CompressedOutput d
        (branchesAtIndex schedule hpath presentations selection (Fin.castLE bound index))))
    (position : Fin count) :
    compressOutput (branchesAtIndex schedule hpath presentations selection (Fin.castLE bound position))
      ((decodeCompressedPrefix schedule hpath presentations selection count bound
        (prefixMeasurableEquiv schedule hpath presentations selection d count bound input)).2
          position) = input.2 position := by
  revert position input bound
  induction count with
  | zero =>
      intro bound input position
      exact Fin.elim0 position
  | succ count ih =>
      intro bound input position
      refine Fin.lastCases ?_ (fun earlier => ?_) position
      · exact decodeCompressedPrefix_last_compressed schedule hpath presentations selection
          count bound
          (prefixMeasurableEquiv schedule hpath presentations selection d (count + 1) bound input)
      · rw [decodeCompressedPrefix_old_output]
        exact ih (Nat.le_trans (Nat.le_succ count) bound)
          (input.1, fun index => input.2 index.castSucc) earlier

/-- Concrete pack/unpack chart: every original bottom phase and exactly
the scheduled complement/time coordinates form the existing terminal prefix. -/
def historyMeasurableEquiv (d : ℕ) :
    (Definition73BottomEndPhaseConfiguration d M ×
      ComplementResidual hpath presentations selection d) ≃ᵐ
        CompressedPrefix d schedule hpath presentations selection M.atomCount (Nat.le_refl _) :=
  (MeasurableEquiv.prodCongr
    (MeasurableEquiv.refl (Definition73BottomEndPhaseConfiguration d M))
    (scheduleMeasurableEquiv schedule hpath presentations selection d)).trans
      (prefixMeasurableEquiv schedule hpath presentations selection d M.atomCount (Nat.le_refl _))

/-- Decode the actual packed prefix and use the EXISTING terminal chart
to restore original atom labels, with no future completion or new incoming data. -/
def decodedHistory {d : ℕ} (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d) :
    Definition73BottomEndPhaseConfiguration d M × (M.Atom → Definition73LocalPhaseTimeOutput d) :=
  schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm
    (decodeCompressedPrefix schedule hpath presentations selection M.atomCount (Nat.le_refl _)
      (historyMeasurableEquiv schedule hpath presentations selection d (bottom, coordinates)))

/-- Joint measurability includes the original bottom parameters themselves. -/
theorem measurable_decodedHistory (d : ℕ) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      ComplementResidual hpath presentations selection d =>
        decodedHistory schedule hpath presentations selection input.1 input.2) :=
  schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable.comp
    ((measurable_decodeCompressedPrefix schedule hpath presentations selection
      M.atomCount (Nat.le_refl _)).comp
        (historyMeasurableEquiv schedule hpath presentations selection d).measurable)

/-- The decoder preserves ALL supplied bottom phases, including fixed
and empty bottom ends. -/
theorem decodedHistory_bottom {d : ℕ} (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d) :
    (decodedHistory schedule hpath presentations selection bottom coordinates).1 = bottom :=
  decode_prefix_bottom schedule hpath presentations selection d M.atomCount (Nat.le_refl _)
    (bottom, scheduleMeasurableEquiv schedule hpath presentations selection d coordinates)

/-- The actual full output/time family on ORIGINAL atoms, decoded from
the supplied complementary phases and signed clocks at a fixed original bottom. -/
def decodedOutputs {d : ℕ} (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d) :
    M.Atom → Definition73LocalPhaseTimeOutput d :=
  (decodedHistory schedule hpath presentations selection bottom coordinates).2

/-- Output measurability is joint in every bottom and retained coordinate. -/
theorem measurable_decodedOutputs (d : ℕ) :
    Measurable (fun input : Definition73BottomEndPhaseConfiguration d M ×
      ComplementResidual hpath presentations selection d =>
        decodedOutputs schedule hpath presentations selection input.1 input.2) :=
  (measurable_decodedHistory schedule hpath presentations selection d).snd

/-- At EVERY original scheduled atom, compression recovers exactly its
supplied remaining phases and signed clock, including an empty phase block. -/
theorem decodedOutputs_compress {d : ℕ} (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d) (index : Fin M.atomCount) :
    compressOutput (branchesAtIndex schedule hpath presentations selection index)
      (decodedOutputs schedule hpath presentations selection bottom coordinates (schedule.atomAt index)) =
        scheduleMeasurableEquiv schedule hpath presentations selection d coordinates index := by
  change compressOutput _
    ((decodeCompressedPrefix schedule hpath presentations selection M.atomCount (Nat.le_refl _)
      (historyMeasurableEquiv schedule hpath presentations selection d (bottom, coordinates))).2
        (schedule.indexOf (schedule.atomAt index))) = _
  rw [schedule.indexOf_atomAt]
  exact decode_prefix_compress schedule hpath presentations selection d M.atomCount (Nat.le_refl _)
    (bottom, scheduleMeasurableEquiv schedule hpath presentations selection d coordinates) index

/-- Exact literal original atom/Bool phase recovery; no chosen replacement
coordinate or source-almost-everywhere qualifier is used. -/
theorem decodedOutputs_remaining {d : ℕ} (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d)
    (coordinate : {coordinate : M.Atom × Bool //
      coordinate ∉ actualConsumedMask hpath presentations selection}) :
    pairCoordinates d
      (decodedOutputs schedule hpath presentations selection bottom coordinates coordinate.val.1).1
        coordinate.val.2 = coordinates.1 coordinate := by
  let index := schedule.indexOf coordinate.val.1
  let branch : Remaining (branchesAtIndex schedule hpath presentations selection index) :=
    ⟨coordinate.val.2, fun member => coordinate.property
      (by simpa only [index, schedule.atomAt_indexOf] using
        (mem_branchesAtIndex schedule hpath presentations selection index coordinate.val.2).mp member)⟩
  have named : remainingCoordinateEquiv schedule hpath presentations selection ⟨index, branch⟩ =
      coordinate := by
    apply Subtype.ext
    exact Prod.ext (schedule.atomAt_indexOf coordinate.val.1) rfl
  have phase := congrArg
    (fun output : CompressedOutput d (branchesAtIndex schedule hpath presentations selection index) =>
      output.1 branch)
    (decodedOutputs_compress schedule hpath presentations selection bottom coordinates index)
  change pairCoordinates d
    (decodedOutputs schedule hpath presentations selection bottom coordinates (schedule.atomAt index)).1
      branch.val =
        (scheduleMeasurableEquiv schedule hpath presentations selection d coordinates index).1 branch
    at phase
  rw [scheduleMeasurableEquiv_phase, named] at phase
  simpa only [index, branch, schedule.atomAt_indexOf] using phase

/-- Every original atom retains its supplied real clock exactly; it has
not been set to zero, discarded, or replaced by a radial coordinate. -/
theorem decodedOutputs_time {d : ℕ} (bottom : Definition73BottomEndPhaseConfiguration d M)
    (coordinates : ComplementResidual hpath presentations selection d) (atom : M.Atom) :
    (decodedOutputs schedule hpath presentations selection bottom coordinates atom).2 =
      coordinates.2 atom := by
  have clock := congrArg Prod.snd
    (decodedOutputs_compress schedule hpath presentations selection bottom coordinates
      (schedule.indexOf atom))
  simpa only [compressOutput_time, scheduleMeasurableEquiv_scalar, schedule.atomAt_indexOf] using clock

end

end Boltzmann.Molecule.ActualComplementHistoryCoordinates
