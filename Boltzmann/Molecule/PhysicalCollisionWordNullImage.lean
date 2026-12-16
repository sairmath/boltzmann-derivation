module

public import Boltzmann.Molecule.PhysicalCollisionWordInverseIntegral

/-!
# Unrestricted physical collision words send source-null sets to null sets

Locked source: arXiv:2408.07818v3, Definition 3.7 and the complete
Proposition 4.5 proof in Appendix A, printed pages 27 and 186--188.
Every genuine finite physical collision word has the actual restricted
inverse volume law, independently of chronological ordering and of any
governing rule. Therefore its source-restricted image of an arbitrary
OUTER-null input set is outer-null.

The exact original labels, both physical clocks and all complementary
coordinates are retained. No measurability of the null set, global inverse
identity, E-only contact gate, selected-flow partition or integral law is
assumed. This is the unrestricted-word analogue of the gated E result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set

noncomputable section

/-- Arbitrary outer-null inputs have outer-null forward image on the
genuine source of the SAME unrestricted physical collision word. -/
theorem volume_definition73PhysicalCollisionWordBranch_image_inter_source_eq_zero
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) (initialClock queryClock : ℝ)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (exceptional : Set (Configuration d M.lineCount))
    (hexceptional : volume exceptional = 0) :
    let branch := definition73PhysicalCollisionWordBranch
      (d := d) he labels initialClock queryClock word
    volume (branch '' (exceptional ∩ branch.source)) = 0 := by
  let branch := definition73PhysicalCollisionWordBranch
    (d := d) he labels initialClock queryClock word
  have inverse := measurePreserving_definition73PhysicalCollisionWordBranch_symm_restrict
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
