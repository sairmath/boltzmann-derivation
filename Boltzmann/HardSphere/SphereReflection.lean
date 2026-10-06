module

public import Boltzmann.HardSphere.SphereMeasure

/-!
# Reversing the collision normal preserves the sphere measure

This is the single measure-theoretic fact the gain/loss exchange was missing.
The substitution behind that exchange swaps the two velocities and reverses the
normal; the velocity factors are handled by the product-swap measure
preservation in Mathlib and the kernel is invariant under the substitution, but
the normal factor needed invariance of the collision sphere measure under
`ω ↦ -ω`.

The proof goes through the characterization of `Measure.toSphere`: for a
measurable subset of the sphere, its measure is the dimension times the ambient
measure of the open unit-interval dilation of its image.  Reversing the normal
negates that image, dilation commutes with negation because the scalars are
positive reals, and ambient Lebesgue measure is negation invariant.

The final assembly raises the heartbeat limit.  That is not hiding a hard proof:
the steps are the three lemmas below plus one `congr`, and the cost is in
unfolding `Measure.toSphere` twice inside a `Measure.ext` argument.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory Metric Set
open scoped Pointwise

noncomputable section

variable {d : ℕ}

/-- Reversing a collision normal, as a map of the sphere to itself. -/
def collisionNormalNeg (ω : CollisionNormal d) : CollisionNormal d :=
  ⟨-(ω : Boltzmann.Velocity d), by simp [mem_sphere_iff_norm, norm_neg]⟩

theorem measurable_collisionNormalNeg :
    Measurable (collisionNormalNeg (d := d)) :=
  (measurable_neg.comp measurable_subtype_coe).subtype_mk

/-- The ambient image of a preimage under reversal is the negation of the
ambient image. -/
theorem image_coe_preimage_collisionNormalNeg (s : Set (CollisionNormal d)) :
    (Subtype.val '' (collisionNormalNeg ⁻¹' s)) = (-(Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨collisionNormalNeg ω, hω, by simp [collisionNormalNeg]⟩
  · intro hx
    obtain ⟨y, hy, hval⟩ : -x ∈ Subtype.val '' s := hx
    refine ⟨collisionNormalNeg y, ?_, ?_⟩
    · show collisionNormalNeg (collisionNormalNeg y) ∈ s
      simpa [collisionNormalNeg] using hy
    · simp [collisionNormalNeg, hval]

/-- Dilating by positive scalars commutes with negation. -/
theorem smul_set_neg_Ioo (A : Set (Boltzmann.Velocity d)) :
    (Ioo (0 : ℝ) 1) • (-A) = -((Ioo (0 : ℝ) 1) • A) := by
  ext x
  simp only [Set.mem_smul, Set.mem_neg]
  constructor
  · rintro ⟨r, hr, a, ha, rfl⟩
    exact ⟨r, hr, -a, ha, by simp⟩
  · rintro ⟨r, hr, a, ha, hx⟩
    refine ⟨r, hr, -a, by simpa using ha, ?_⟩
    rw [smul_neg, hx, neg_neg]

/-- The ambient measure of the dilation is unchanged by negation. -/
theorem volume_smul_neg (A : Set (Boltzmann.Velocity d)) :
    volume ((Ioo (0 : ℝ) 1) • (-A)) = volume ((Ioo (0 : ℝ) 1) • A) := by
  rw [smul_set_neg_Ioo]
  exact Measure.measure_neg volume _

set_option maxHeartbeats 1000000 in
/-- Reversing the collision normal preserves the collision sphere measure.

The heartbeat limit is raised because the argument unfolds `Measure.toSphere`
twice inside a `Measure.ext`, not because the proof is delicate. -/
theorem map_collisionNormalNeg :
    Measure.map (collisionNormalNeg (d := d)) (collisionSphereMeasure d) =
      collisionSphereMeasure d := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_collisionNormalNeg hs, collisionSphereMeasure,
    Measure.toSphere_apply' _ (measurable_collisionNormalNeg hs),
    Measure.toSphere_apply' _ hs, image_coe_preimage_collisionNormalNeg]
  congr 1
  exact volume_smul_neg _

/-- The reversal is measure preserving, in the packaged form downstream change
of variables expects. -/
theorem measurePreserving_collisionNormalNeg :
    MeasurePreserving (collisionNormalNeg (d := d)) (collisionSphereMeasure d)
      (collisionSphereMeasure d) :=
  ⟨measurable_collisionNormalNeg, map_collisionNormalNeg⟩

end

end Boltzmann.HardSphere
