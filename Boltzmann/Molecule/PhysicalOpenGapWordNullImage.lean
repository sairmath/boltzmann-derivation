module

public import Boltzmann.Molecule.PhysicalOpenGapCollisionWordBranch

/-!
# Genuine physical open-gap branches send source-null sets to null sets

Locked source: arXiv:2408.07818v3, Appendix A, printed pages 186--188,
especially the actual fixed-branch changes of variables in (A.1)--(A.2).
The existing physical gated word preserves full physical volume between
its exact source and target. Its genuine partial inverse therefore
preserves the reverse restricted measures as well.

An arbitrary OUTER-null set, intersected with the genuine source, has
outer-null forward image. The proof uses the exact inverse-preimage image
identity and inverse restricted measure preservation, not an assumed
global integral law, a measurable exceptional set, or injectivity away
from the source. Both physical clocks, original labels and all coordinates
are unchanged. No selected-flow or word-family partition is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set

noncomputable section

/-- The SAME physical gated word inverse preserves the exact target/source
restricted volumes; its inverse identity is used only on the source. -/
theorem measurePreserving_definition73PhysicalOpenGapCollisionWordBranch_symm_restrict
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2}) :
    let branch := definition73PhysicalOpenGapCollisionWordBranch
      (d := d) he labels initialClock queryClock word
    MeasurePreserving branch.symm (volume.restrict branch.target)
      (volume.restrict branch.source) := by
  let branch := definition73PhysicalOpenGapCollisionWordBranch
    (d := d) he labels initialClock queryClock word
  have data := definition73PhysicalOpenGapCollisionWordBranch_measurableData
    (d := d) he labels initialClock queryClock word
  have forward := measurePreserving_definition73PhysicalOpenGapCollisionWordBranch_restrict
    hd he labels initialClock queryClock word
  refine ⟨data.2.1, ?_⟩
  change (volume.restrict branch.target).map branch.symm = volume.restrict branch.source
  rw [← forward.map_eq, Measure.map_map data.2.1 data.1]
  calc
    (volume.restrict branch.source).map (branch.symm ∘ branch) =
        (volume.restrict branch.source).map id := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem data.2.2.1] with initial member
      exact branch.left_inv member
    _ = volume.restrict branch.source := Measure.map_id

/-- Arbitrary outer-null inputs have outer-null forward image on the
genuine source of the SAME physical open-gap branch. No measurability of
the exceptional set or global inverse identity is required. -/
theorem volume_definition73PhysicalOpenGapCollisionWordBranch_image_inter_source_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (exceptional : Set (Configuration d M.lineCount))
    (hexceptional : volume exceptional = 0) :
    let branch := definition73PhysicalOpenGapCollisionWordBranch
      (d := d) he labels initialClock queryClock word
    volume (branch '' (exceptional ∩ branch.source)) = 0 := by
  let branch := definition73PhysicalOpenGapCollisionWordBranch
    (d := d) he labels initialClock queryClock word
  have inverse := measurePreserving_definition73PhysicalOpenGapCollisionWordBranch_symm_restrict
    hd he labels initialClock queryClock word
  have sourceNull : (volume.restrict branch.source) exceptional = 0 :=
    le_antisymm ((Measure.restrict_apply_le branch.source exceptional).trans_eq hexceptional) bot_le
  have pulledNull : (volume.restrict branch.target) (branch.symm ⁻¹' exceptional) = 0 :=
    inverse.quasiMeasurePreserving.preimage_null sourceNull
  have intersectionNull := Measure.measure_inter_eq_zero_of_restrict pulledNull
  change volume (branch '' (exceptional ∩ branch.source)) = 0
  rw [Set.inter_comm exceptional branch.source, branch.image_source_inter_eq']
  simpa only [Set.inter_comm] using intersectionNull

end

end Boltzmann.Molecule
