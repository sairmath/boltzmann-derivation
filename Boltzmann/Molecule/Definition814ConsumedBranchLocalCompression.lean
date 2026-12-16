module

public import Boltzmann.Molecule.Definition814MaskedOverlapLocalDisintegration

/-!
# Literal complementary branch coordinates after selected-clock deferral

Only selected Bool phase coordinates are removed. The complementary subtype
and the signed real clock remain unchanged. Decoding copies the selected
coordinates from the supplied original incoming pair and retains every
complementary phase and the supplied clock. No radial or flux law is
normalized here: that law belongs to the separately deferred clock block.

The independent selected compressed law is the original complementary copy
product, mapped to reference clock zero. Its Dirac comparison uses only the
already proved normalization of those vector-copy factors. Empty masks and
empty complements use the same definitions in every natural dimension.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ConsumedBranchLocalCompression

open Classical MeasureTheory ProbabilityTheory MaskedOverlapLocalDisintegration
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {d : ℕ}

abbrev CompressedOutput (d : ℕ) (mask : Finset Bool) := RemainingPhases d mask × ℝ

/-- Remove precisely the selected phase coordinates; retain the actual clock. -/
def compressOutput (mask : Finset Bool)
    (output : (PhasePoint d × PhasePoint d) × ℝ) : CompressedOutput d mask :=
  ((pairMaskSplit d mask output.1).2, output.2)

/-- Restore selected original branches from the actual incoming pair. -/
def decodeOutput (mask : Finset Bool) (incoming : PhasePoint d × PhasePoint d)
    (output : CompressedOutput d mask) : (PhasePoint d × PhasePoint d) × ℝ :=
  ((pairMaskSplit d mask).symm ((pairMaskSplit d mask incoming).1, output.1), output.2)

theorem measurable_compressOutput (mask : Finset Bool) :
    Measurable (compressOutput (d := d) mask) :=
  (measurable_snd.comp ((pairMaskSplit d mask).measurable.comp measurable_fst)).prodMk
    measurable_snd

/-- Both the causal incoming phases and retained output coordinates vary. -/
theorem measurable_decodeOutput (mask : Finset Bool) :
    Measurable (fun point : (PhasePoint d × PhasePoint d) × CompressedOutput d mask =>
      decodeOutput mask point.1 point.2) :=
  ((pairMaskSplit d mask).symm.measurable.comp
    ((measurable_fst.comp ((pairMaskSplit d mask).measurable.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)

theorem measurable_decodeOutput_fixed (mask : Finset Bool)
    (incoming : PhasePoint d × PhasePoint d) :
    Measurable (decodeOutput mask incoming) :=
  (measurable_decodeOutput mask).comp (measurable_const.prodMk measurable_id)

theorem compressOutput_decodeOutput (mask : Finset Bool)
    (incoming : PhasePoint d × PhasePoint d) (output : CompressedOutput d mask) :
    compressOutput mask (decodeOutput mask incoming output) = output := by
  apply Prod.ext
  · exact congrArg Prod.snd ((pairMaskSplit d mask).apply_symm_apply
      ((pairMaskSplit d mask incoming).1, output.1))
  · rfl

/-- Recovery requires only agreement on the coordinates actually removed. -/
theorem decodeOutput_compressOutput_of_selected_agree (mask : Finset Bool)
    (incoming : PhasePoint d × PhasePoint d) (output : (PhasePoint d × PhasePoint d) × ℝ)
    (agree : ∀ branch : Selected mask,
      pairCoordinates d output.1 branch.val = pairCoordinates d incoming branch.val) :
    decodeOutput mask incoming (compressOutput mask output) = output := by
  apply Prod.ext
  · change (pairMaskSplit d mask).symm
      ((pairMaskSplit d mask incoming).1, (pairMaskSplit d mask output.1).2) = output.1
    have selected : (pairMaskSplit d mask incoming).1 =
        (pairMaskSplit d mask output.1).1 := by
      funext branch
      exact (agree branch).symm
    rw [selected]
    exact (pairMaskSplit d mask).symm_apply_apply output.1
  · rfl

theorem decodeOutput_compressOutput_empty (incoming : PhasePoint d × PhasePoint d)
    (output : (PhasePoint d × PhasePoint d) × ℝ) :
    decodeOutput ∅ incoming (compressOutput ∅ output) = output := by
  apply decodeOutput_compressOutput_of_selected_agree ∅ incoming output
  intro branch
  exact False.elim (Finset.notMem_empty branch.val branch.property)

theorem decodeOutput_selected (mask : Finset Bool)
    (incoming : PhasePoint d × PhasePoint d) (output : CompressedOutput d mask)
    (branch : Selected mask) :
    pairCoordinates d (decodeOutput mask incoming output).1 branch.val =
      pairCoordinates d incoming branch.val :=
  pairMaskSplit_symm_selected mask _ _ branch

theorem decodeOutput_remaining (mask : Finset Bool)
    (incoming : PhasePoint d × PhasePoint d) (output : CompressedOutput d mask)
    (branch : Remaining mask) :
    pairCoordinates d (decodeOutput mask incoming output).1 branch.val = output.1 branch :=
  pairMaskSplit_symm_remaining mask _ _ branch

theorem decodeOutput_time (mask : Finset Bool)
    (incoming : PhasePoint d × PhasePoint d) (output : CompressedOutput d mask) :
    (decodeOutput mask incoming output).2 = output.2 := rfl

theorem compressOutput_remaining (mask : Finset Bool)
    (output : (PhasePoint d × PhasePoint d) × ℝ) (branch : Remaining mask) :
    (compressOutput mask output).1 branch = pairCoordinates d output.1 branch.val := rfl

theorem compressOutput_time (mask : Finset Bool)
    (output : (PhasePoint d × PhasePoint d) × ℝ) :
    (compressOutput mask output).2 = output.2 := rfl

/-- The original complementary copy product, with reference clock zero. -/
def selectedCompressedMeasure (mask : Finset Bool)
    (incoming : PhasePoint d × PhasePoint d) : Measure (CompressedOutput d mask) :=
  (remainingCopyMeasure mask incoming).map (fun remaining => (remaining, (0 : ℝ)))

theorem selectedCompressedMeasure_eq_dirac (mask : Finset Bool)
    (incoming : PhasePoint d × PhasePoint d) :
    selectedCompressedMeasure mask incoming =
      Measure.dirac ((pairMaskSplit d mask incoming).2, (0 : ℝ)) := by
  unfold selectedCompressedMeasure
  rw [remainingCopyMeasure_eq_dirac]
  exact Measure.map_dirac' (measurable_id.prodMk measurable_const) _

/-- Parameter measurability follows from exact complementary copy recovery. -/
def selectedCompressedKernel (d : ℕ) (mask : Finset Bool) :
    Kernel (PhasePoint d × PhasePoint d) (CompressedOutput d mask) where
  toFun incoming := selectedCompressedMeasure mask incoming
  measurable' := by
    simp_rw [selectedCompressedMeasure_eq_dirac]
    exact (Kernel.deterministic
      (fun incoming : PhasePoint d × PhasePoint d =>
        ((pairMaskSplit d mask incoming).2, (0 : ℝ)))
      ((measurable_snd.comp (pairMaskSplit d mask).measurable).prodMk
        measurable_const)).measurable

theorem selectedCompressedKernel_apply (mask : Finset Bool)
    (incoming : PhasePoint d × PhasePoint d) :
    selectedCompressedKernel d mask incoming =
      (remainingCopyMeasure mask incoming).map (fun remaining => (remaining, (0 : ℝ))) := rfl

theorem isSFiniteKernel_selectedCompressedKernel (d : ℕ) (mask : Finset Bool) :
    IsSFiniteKernel (selectedCompressedKernel d mask) := by
  have kernel_eq : selectedCompressedKernel d mask = Kernel.deterministic
      (fun incoming : PhasePoint d × PhasePoint d =>
        ((pairMaskSplit d mask incoming).2, (0 : ℝ)))
      ((measurable_snd.comp (pairMaskSplit d mask).measurable).prodMk
        measurable_const) := by
    apply Kernel.ext
    intro incoming
    exact selectedCompressedMeasure_eq_dirac mask incoming
  rw [kernel_eq]
  infer_instance

theorem map_selectedCompressedKernel_decodeOutput (mask : Finset Bool)
    (incoming : PhasePoint d × PhasePoint d) :
    (selectedCompressedKernel d mask incoming).map (decodeOutput mask incoming) =
      Measure.dirac (incoming, (0 : ℝ)) := by
  change (selectedCompressedMeasure mask incoming).map _ = _
  rw [selectedCompressedMeasure_eq_dirac,
    Measure.map_dirac' (measurable_decodeOutput_fixed mask incoming)]
  apply congrArg Measure.dirac
  apply Prod.ext
  · exact (pairMaskSplit d mask).symm_apply_apply incoming
  · rfl

/-- An empty mask preserves any original source law, including the zero law. -/
theorem map_compressOutput_decodeOutput_empty (incoming : PhasePoint d × PhasePoint d)
    (source : Measure ((PhasePoint d × PhasePoint d) × ℝ)) :
    (source.map (compressOutput ∅)).map (decodeOutput ∅ incoming) = source := by
  rw [Measure.map_map (measurable_decodeOutput_fixed ∅ incoming)
    (measurable_compressOutput ∅)]
  have inverse : decodeOutput ∅ incoming ∘ compressOutput ∅ =
      (id : ((PhasePoint d × PhasePoint d) × ℝ) → _) := by
    funext output
    exact decodeOutput_compressOutput_empty incoming output
  rw [inverse, Measure.map_id]

end

end Boltzmann.Molecule.ConsumedBranchLocalCompression
