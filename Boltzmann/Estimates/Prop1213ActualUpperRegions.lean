module

public import Boltzmann.Estimates.Prop1213ActualThinConvexity

/-!
# Actual regions for the whole molecule and upper thin tails

Construct the ascent region geometry from the actual empty-deletion view
and its proved parent-thin order. Remark 10.5 is discharged by actual line
convexity. The whole target and every strict upper thin tail therefore need
no supplied region certificate, target root clause or all-layer forest.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The whole current molecule, as the unchanged refinement's survivor set,
has all ascent geometry from bottom physical layer through the top. -/
theorem q1213_actual_survivors_ascent_region
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (gamma : ℕ)
    (empty : R.deleted = ∅)
    (parent : ∀ first second, data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first)) :
    q1213AscentRegion data R gamma R.survivors data.layers.bounds.bottom data.layers.bounds.top 0 := by
  refine ⟨AtomLayer.le_upper _, ?_, Finset.Subset.refl _, ?_, ?_, ?_⟩
  · exact q1213_actual_thin_region_remark105 data wf R empty parent R.survivors (fun _ => True)
      (fun atom => by simpa only [and_true] using R.mem_survivors atom)
      (fun _ _ _ _ _ _ _ => trivial)
  · intro atom _
    exact ⟨AtomLayer.lower_le _, AtomLayer.le_upper _⟩
  · exact fun _ _ _ => Nat.zero_le _
  · exact fun _ _ _ _ _ _ => Finset.filter_subset _ _

/-- Every actual strict upper thin tail has its literal bottom cut and
proved line uniqueness; it runs to the same physical top/root set. -/
theorem q1213_actual_upper_tail_ascent_region
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement) (gamma : ℕ)
    (empty : R.deleted = ∅)
    (parent : ∀ first second, data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (zeta : ThinLayer data.layers.bounds) :
    q1213AscentRegion data R gamma (R.atomsThinIoi zeta) zeta.layer data.layers.bounds.top (zeta.index + 1) := by
  refine ⟨AtomLayer.le_upper _, ?_, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · refine q1213_actual_thin_region_remark105 data wf R empty parent _ (fun thin => zeta.Lt thin)
      (fun atom => R.mem_atomsThinIoi zeta atom) ?_
    intro first middle last above _ increasing _
    change zeta.layer.val < first.layer.val ∨
      (zeta.layer.val = first.layer.val ∧ zeta.index < first.index) at above
    change first.layer.val < middle.layer.val ∨
      (first.layer.val = middle.layer.val ∧ first.index ≤ middle.index) at increasing
    change zeta.layer.val < middle.layer.val ∨
      (zeta.layer.val = middle.layer.val ∧ zeta.index < middle.index)
    omega
  · intro atom member
    have above := ((R.mem_atomsThinIoi zeta atom).mp member).2
    have lower : zeta.layer.val ≤ (data.layers.atomLayer atom).val := by
      change zeta.layer.val < (data.layers.atomLayer atom).val ∨
        (zeta.layer.val = (data.layers.atomLayer atom).val ∧ zeta.index < R.index atom) at above
      omega
    exact ⟨lower, AtomLayer.le_upper _⟩
  · intro atom member equal
    have above := ((R.mem_atomsThinIoi zeta atom).mp member).2
    change zeta.layer.val < (data.layers.atomLayer atom).val ∨
      (zeta.layer.val = (data.layers.atomLayer atom).val ∧ zeta.index < R.index atom) at above
    omega
  · intro layer index above _ _ bottom atom member
    obtain ⟨retained, thin⟩ := (R.mem_atomsAtThin ⟨layer, index⟩ atom).mp member
    apply (R.mem_atomsThinIoi zeta atom).mpr
    refine ⟨retained, ?_⟩
    rw [thin]
    change zeta.layer.val < layer.val ∨ (zeta.layer.val = layer.val ∧ zeta.index < index)
    by_cases equal : layer.val = zeta.layer.val
    · have cut := bottom equal
      omega
    · omega

end Boltzmann.HardSphere
