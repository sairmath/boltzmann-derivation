module

public import Boltzmann.Molecule.Definition814ConsumedBranchLocalCompression
public import Boltzmann.Molecule.Definition73ReducedOverlapPrefix

/-!
# Actual compressed local laws retain exactly the unconsumed branches

At an actual touched O atom the original complement copy measure is kept,
with the reference clock zero belonging to the independently reduced law.
At every untouched C/O atom the EXISTING true local phase-time law is mapped
to its exact complement/time coordinates. Only actual consumed branches
are absent from this carrier.

The decoder fills precisely those branches from the TRUE current causal
incoming pair. Its pushforward is proved equal to the existing reduced
local law, at every original earlier history, without a source-equivalence
or independent-phase premise. The separate finite original clock block
will restore one radial/flux factor and signed time per selected O atom.
No full contact law or future killing mass is normalized here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCompressedLocalKernel

open Classical MeasureTheory ProbabilityTheory
open ConsumedMaskScheduleGrouping ReducedOverlapPrefix
open ConsumedBranchLocalCompression
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (selection : Finset M.Atom) (index : Fin M.atomCount)

/-- Independent local law on the literal UNCONSUMED original Bool phase
coordinates and signed time. Selected original copies are decoded later.
The untouched case retains the entire actual C/O law, with its true mass. -/
def compressedLocalKernel (epsilon : ℝ) :
    Kernel (Definition73GrowingHistoryPrefix d M index.val)
      (CompressedOutput d (branchesAtIndex schedule hpath presentations selection index)) :=
  if (branchesAtIndex schedule hpath presentations selection index).Nonempty then
    (selectedCompressedKernel d (branchesAtIndex schedule hpath presentations selection index)).comap
      (fun history => schedule.definition73CausalHistoryIncomingPhasePair
        hpath presentations index (definition73GrowingHistoryPhaseProjection index.val history))
      ((schedule.measurable_definition73CausalHistoryIncomingPhasePair
        hpath presentations index).comp
          (measurable_definition73GrowingHistoryPhaseProjection index.val))
  else
    (schedule.definition73GrowingHistoryLocalKernel hpath presentations index epsilon).map
      (compressOutput (branchesAtIndex schedule hpath presentations selection index))

/-- Both independently specified local cases are genuinely s-finite.
This does not assert unit mass of any original C/O phase-time source. -/
theorem isSFiniteKernel_compressedLocalKernel (epsilon : ℝ) :
    IsSFiniteKernel (compressedLocalKernel (d := d)
      schedule hpath presentations selection index epsilon) := by
  unfold compressedLocalKernel
  split_ifs
  · letI := isSFiniteKernel_selectedCompressedKernel d
      (branchesAtIndex schedule hpath presentations selection index)
    infer_instance
  · letI := schedule.isSFiniteKernel_definition73GrowingHistoryLocalKernel
      (d := d) hpath presentations index epsilon
    infer_instance

/-- Decoding the independent compressed local law recovers EXACTLY the
existing reduced local law. The actual mask supplies the touched selection;
no desired source law is used in either definition or as a premise. -/
theorem map_compressedLocal_decode_eq_reduced (epsilon : ℝ)
    (history : Definition73GrowingHistoryPrefix d M index.val) :
    (compressedLocalKernel schedule hpath presentations selection index epsilon history).map
        (decodeOutput (branchesAtIndex schedule hpath presentations selection index)
          (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
            (definition73GrowingHistoryPhaseProjection index.val history))) =
      reducedLocalKernel schedule hpath presentations
        (actualSelectedOverlapIndices schedule hpath presentations selection)
        index epsilon history := by
  let mask := branchesAtIndex schedule hpath presentations selection index
  let incoming := schedule.definition73CausalHistoryIncomingPhasePair
    hpath presentations index (definition73GrowingHistoryPhaseProjection index.val history)
  by_cases touched : mask.Nonempty
  · have member : index ∈ actualSelectedOverlapIndices
        schedule hpath presentations selection :=
      (mem_actualSelectedOverlapIndices schedule hpath presentations selection index).2 touched
    rw [compressedLocalKernel, ite_eq_left touched, Kernel.comap_apply,
      map_selectedCompressedKernel_decodeOutput,
      reducedLocalKernel_of_mem schedule hpath presentations
        (actualSelectedOverlapIndices schedule hpath presentations selection) index epsilon member,
      Kernel.deterministic_apply]
    rfl
  · have absent : index ∉ actualSelectedOverlapIndices
        schedule hpath presentations selection := by
      intro member
      exact touched ((mem_actualSelectedOverlapIndices
        schedule hpath presentations selection index).1 member)
    have empty : mask = ∅ := Finset.not_nonempty_iff_eq_empty.mp touched
    rw [compressedLocalKernel, ite_eq_right touched,
      Kernel.map_apply _ (measurable_compressOutput mask),
      reducedLocalKernel_of_not_mem schedule hpath presentations
        (actualSelectedOverlapIndices schedule hpath presentations selection) index epsilon absent]
    change (((schedule.definition73GrowingHistoryLocalKernel
      hpath presentations index epsilon history).map (compressOutput mask)).map
      (decodeOutput mask incoming)) = _
    rw [empty]
    exact map_compressOutput_decodeOutput_empty incoming
      (schedule.definition73GrowingHistoryLocalKernel
        hpath presentations index epsilon history)

/-- SAME complete local-output test under the proved exact decoder image.
Every unconsumed phase and the original local signed clock remain visible. -/
theorem lintegral_compressedLocal_decode_eq_reduced (epsilon : ℝ)
    (history : Definition73GrowingHistoryPrefix d M index.val)
    {Q : Definition73LocalPhaseTimeOutput d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ output,
      Q (decodeOutput (branchesAtIndex schedule hpath presentations selection index)
        (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
          (definition73GrowingHistoryPhaseProjection index.val history)) output)
      ∂compressedLocalKernel schedule hpath presentations selection index epsilon history) =
      ∫⁻ output, Q output ∂reducedLocalKernel schedule hpath presentations
        (actualSelectedOverlapIndices schedule hpath presentations selection)
        index epsilon history := by
  rw [← map_compressedLocal_decode_eq_reduced
    schedule hpath presentations selection index epsilon history]
  exact (lintegral_map hQ (measurable_decodeOutput_fixed
    (branchesAtIndex schedule hpath presentations selection index)
    (schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
      (definition73GrowingHistoryPhaseProjection index.val history)))).symm

end

end Boltzmann.Molecule.ActualCompressedLocalKernel
