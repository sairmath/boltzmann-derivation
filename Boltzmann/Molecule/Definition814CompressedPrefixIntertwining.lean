module

public import Boltzmann.Molecule.Definition814CompressedPrefixKernel

/-!
# Exact decoder image of the independently compressed source

Each step draws the actual complement/time law and decodes only its removed
copy phases from the true incoming pair of the decoded prior history.
The local image is the EXISTING reduced step. Causal finite composition,
without commuting dependent kernels, therefore proves the exact full-prefix
image at every original bottom input.

The inverse projection also recovers the independent compressed law, using
the pointwise coordinate left inverse. Neither source identity is an input.
The separate original clock block remains necessary to recover the original
regular source: its radial/flux mass has not been replaced by unit mass.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompressedPrefixIntertwining

open Classical MeasureTheory ProbabilityTheory
open ConsumedMaskScheduleGrouping ReducedOverlapPrefix
open ConsumedBranchLocalCompression CompressedPrefixCoordinates
open ActualCompressedLocalKernel CompressedPrefixKernel
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

/-- Local causal intertwining retains every earlier compressed coordinate
and restores the removed phases at the SAME original next scheduled atom. -/
theorem compressedStepKernel_map_decode (index : Fin M.atomCount) (epsilon : ℝ) :
    (compressedStepKernel (d := d) schedule hpath presentations selection index epsilon).map
        (decodeCompressedPrefix schedule hpath presentations selection (index.val + 1)
          (Nat.succ_le_of_lt index.isLt)) =
      (reducedStepKernel schedule hpath presentations
        (actualSelectedOverlapIndices schedule hpath presentations selection) index epsilon).comap
          (decodeCompressedPrefix schedule hpath presentations selection index.val
            (Nat.le_of_lt index.isLt))
          (measurable_decodeCompressedPrefix schedule hpath presentations selection index.val
            (Nat.le_of_lt index.isLt)) := by
  apply Kernel.ext
  intro earlier
  let history := decodeCompressedPrefix schedule hpath presentations selection index.val
    (Nat.le_of_lt index.isLt) earlier
  let mask := branchesAtIndex schedule hpath presentations selection index
  let incoming := schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
    (definition73GrowingHistoryPhaseProjection index.val history)
  have hpair : Measurable (fun output : CompressedOutput d mask => (earlier, output)) :=
    measurable_const.prodMk measurable_id
  have happend : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      definition73GrowingHistoryAppend index.val (history, output)) :=
    (measurable_definition73GrowingHistoryAppend index.val).comp
      (measurable_const.prodMk measurable_id)
  rw [Kernel.map_apply _ (measurable_decodeCompressedPrefix
      schedule hpath presentations selection (index.val + 1) (Nat.succ_le_of_lt index.isLt)),
    compressedStepKernel_apply,
    Measure.map_map (measurable_decodeCompressedPrefix
      schedule hpath presentations selection (index.val + 1) (Nat.succ_le_of_lt index.isLt))
      hpair,
    Kernel.comap_apply, reducedStepKernel_apply,
    ← map_compressedLocal_decode_eq_reduced
      schedule hpath presentations selection index epsilon history,
    Measure.map_map happend (measurable_decodeOutput_fixed mask incoming)]
  rfl

/-- Full kernel equality by bounded causal induction. The reduced source
is the existing C570 recursion, not a source defined through this decoder. -/
theorem compressedPrefixKernel_map_decode (epsilon : ℝ) (count : ℕ)
    (bound : count ≤ M.atomCount) :
    (compressedPrefixKernel (d := d) schedule hpath presentations selection epsilon count bound).map
        (decodeCompressedPrefix schedule hpath presentations selection count bound) =
      reducedPrefixKernel schedule hpath presentations
        (actualSelectedOverlapIndices schedule hpath presentations selection)
        epsilon count bound := by
  revert bound
  induction count with
  | zero =>
      intro bound
      apply Kernel.ext
      intro bottom
      rw [Kernel.map_apply _ (measurable_decodeCompressedPrefix
          schedule hpath presentations selection 0 bound),
        compressedPrefixKernel_zero, Kernel.id_apply,
        Measure.map_dirac' (measurable_decodeCompressedPrefix
          schedule hpath presentations selection 0 bound),
        reducedPrefixKernel_zero, Kernel.deterministic_apply]
      rfl
  | succ count ih =>
      intro bound
      rw [compressedPrefixKernel_succ, Kernel.map_comp,
        compressedStepKernel_map_decode,
        ← Kernel.comp_map _ _ (measurable_decodeCompressedPrefix
          schedule hpath presentations selection count (Nat.le_trans (Nat.le_succ count) bound)),
        ih, reducedPrefixKernel_succ]

/-- At every ORIGINAL bottom input the independent compressed source
decodes to the exact existing reduced-history measure. -/
theorem map_compressedPrefix_decode_eq_reduced (epsilon : ℝ) (count : ℕ)
    (bound : count ≤ M.atomCount) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (compressedPrefixKernel (d := d) schedule hpath presentations selection epsilon count bound bottom).map
        (decodeCompressedPrefix schedule hpath presentations selection count bound) =
      reducedPrefixKernel schedule hpath presentations
        (actualSelectedOverlapIndices schedule hpath presentations selection)
        epsilon count bound bottom := by
  have comparison := congrArg
    (fun source : Kernel (Definition73BottomEndPhaseConfiguration d M)
      (Definition73GrowingHistoryPrefix d M count) => source bottom)
    (compressedPrefixKernel_map_decode schedule hpath presentations selection epsilon count bound)
  simpa only [Kernel.map_apply _ (measurable_decodeCompressedPrefix
    schedule hpath presentations selection count bound)] using comparison

/-- The SAME complete history test, including every original signed clock,
is transferred through the proved decoder image without an extra premise. -/
theorem lintegral_compressedPrefix_decode_eq_reduced (epsilon : ℝ) (count : ℕ)
    (bound : count ≤ M.atomCount) (bottom : Definition73BottomEndPhaseConfiguration d M)
    {Q : Definition73GrowingHistoryPrefix d M count → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ compressed,
      Q (decodeCompressedPrefix schedule hpath presentations selection count bound compressed)
      ∂compressedPrefixKernel (d := d) schedule hpath presentations selection epsilon count bound bottom) =
      ∫⁻ history, Q history ∂reducedPrefixKernel schedule hpath presentations
        (actualSelectedOverlapIndices schedule hpath presentations selection)
        epsilon count bound bottom := by
  rw [← map_compressedPrefix_decode_eq_reduced
    schedule hpath presentations selection epsilon count bound bottom]
  exact (lintegral_map hQ (measurable_decodeCompressedPrefix
    schedule hpath presentations selection count bound)).symm

/-- Exact converse projection. The existing reduced source has no extra
mass hidden in the removed phase coordinates, by the proved decoder image
and the independently established coordinate left inverse. -/
theorem map_reducedPrefix_compress_eq_compressed (epsilon : ℝ) (count : ℕ)
    (bound : count ≤ M.atomCount) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (reducedPrefixKernel schedule hpath presentations
      (actualSelectedOverlapIndices schedule hpath presentations selection)
      epsilon count bound bottom).map
        (compressPrefix schedule hpath presentations selection count bound) =
      compressedPrefixKernel (d := d) schedule hpath presentations selection epsilon count bound bottom := by
  rw [← map_compressedPrefix_decode_eq_reduced
      schedule hpath presentations selection epsilon count bound bottom,
    Measure.map_map (measurable_compressPrefix schedule hpath presentations selection count bound)
      (measurable_decodeCompressedPrefix schedule hpath presentations selection count bound)]
  have inverse :
      compressPrefix (d := d) schedule hpath presentations selection count bound ∘
        decodeCompressedPrefix schedule hpath presentations selection count bound = id := by
    funext compressed
    exact compressPrefix_decode schedule hpath presentations selection count bound compressed
  rw [inverse, Measure.map_id]

end

end Boltzmann.Molecule.CompressedPrefixIntertwining
