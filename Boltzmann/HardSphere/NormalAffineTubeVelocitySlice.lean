module

public import Boltzmann.HardSphere.TranslatedNormalSlabVolume

/-!
# Fixed-angle normal-velocity affine tubes give translated slabs

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the joint angular-volume argument after (9.28),
complete printed pages 78--79.

At a fixed actual angular normal omega, project the normal component
inner(u,omega)*omega minus the fixed affine center b perpendicular to a
fixed unit axis nu. If the projected omega p is nonzero, the original tube
forces a scalar slab of width delta/norm(p), with its full translated
center inner(Pnu(b),p)/norm(p)^2. The original velocity ball and Lebesgue
measure are unchanged. No small relative-normal velocity or small flux is
inferred from the translated slab. Small p is a genuine angular region
requiring the separate polar-cap estimate, not a null set to discard.
This is a fixed-angle slice bound, not the full joint or source estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NormalAffineTubeVelocitySlice

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem affine_scalar_bound
    {d : ℕ} (p q : Velocity d) (c delta : ℝ) (hp : p ≠ 0)
    (bound : ‖c • p - q‖ ≤ delta) :
    |c - ⟪q, p⟫_ℝ / ‖p‖ ^ 2| ≤ delta / ‖p‖ := by
  have positive : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have identity : (c - ⟪q, p⟫_ℝ / ‖p‖ ^ 2) * ‖p‖ ^ 2 =
      ⟪c • p - q, p⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt positive]
  have product_bound : |c - ⟪q, p⟫_ℝ / ‖p‖ ^ 2| * ‖p‖ ^ 2 ≤
      delta * ‖p‖ := by
    calc
      _ = |(c - ⟪q, p⟫_ℝ / ‖p‖ ^ 2) * ‖p‖ ^ 2| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖p‖)]
      _ = |⟪c • p - q, p⟫_ℝ| := congrArg abs identity
      _ ≤ ‖c • p - q‖ * ‖p‖ := abs_real_inner_le_norm _ _
      _ ≤ delta * ‖p‖ := mul_le_mul_of_nonneg_right bound (norm_nonneg p)
  apply (le_div_iff₀ positive).mpr
  apply (mul_le_mul_iff_right₀ positive).mp
  nlinarith [product_bound]

/-- Preserve the affine center when reducing the normal component's
perpendicular tube to an actual-omega scalar slab. -/
theorem normal_affine_tube_scalar_constraint
    {d : ℕ} (nu omega : CollisionNormal d) (u b : Velocity d)
    (delta : ℝ)
    (nondegenerate : (omega : Velocity d) -
      ⟪(omega : Velocity d), (nu : Velocity d)⟫_ℝ • (nu : Velocity d) ≠ 0)
    (tube :
      ‖(⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) - b) -
        ⟪⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) - b,
          (nu : Velocity d)⟫_ℝ • (nu : Velocity d)‖ ≤ delta) :
    let p : Velocity d := (omega : Velocity d) -
      ⟪(omega : Velocity d), (nu : Velocity d)⟫_ℝ • (nu : Velocity d)
    let q : Velocity d := b - ⟪b, (nu : Velocity d)⟫_ℝ • (nu : Velocity d)
    |⟪u, (omega : Velocity d)⟫_ℝ - ⟪q, p⟫_ℝ / ‖p‖ ^ 2| ≤ delta / ‖p‖ := by
  let p : Velocity d := (omega : Velocity d) -
    ⟪(omega : Velocity d), (nu : Velocity d)⟫_ℝ • (nu : Velocity d)
  let q : Velocity d := b - ⟪b, (nu : Velocity d)⟫_ℝ • (nu : Velocity d)
  apply affine_scalar_bound p q ⟪u, (omega : Velocity d)⟫_ℝ delta nondegenerate
  have identity : ⟪u, (omega : Velocity d)⟫_ℝ • p - q =
      (⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) - b) -
        ⟪⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) - b,
          (nu : Velocity d)⟫_ℝ • (nu : Velocity d) := by
    dsimp only [p, q]
    simp only [inner_sub_left, real_inner_smul_left]
    module
  rw [identity]
  exact tube

/-- The normal affine-tube velocity slice is bounded by the original
native translated-slab theorem. The fixed center and velocity are arbitrary. -/
theorem volume_normal_affine_tube_velocity_le
    {d : ℕ} (hd : 0 < d) (nu omega : CollisionNormal d) (v₁ b : Velocity d)
    (R delta : ℝ) (hR : 0 ≤ R) (hdelta : 0 ≤ delta)
    (nondegenerate : (omega : Velocity d) -
      ⟪(omega : Velocity d), (nu : Velocity d)⟫_ℝ • (nu : Velocity d) ≠ 0) :
    let p : Velocity d := (omega : Velocity d) -
      ⟪(omega : Velocity d), (nu : Velocity d)⟫_ℝ • (nu : Velocity d)
    volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
      ‖(⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) - b) -
        ⟪⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) - b,
          (nu : Velocity d)⟫_ℝ • (nu : Velocity d)‖ ≤ delta} ≤
      ENNReal.ofReal (2 * (delta / ‖p‖)) * ENNReal.ofReal (2 * R) ^ (d - 1) := by
  let p : Velocity d := (omega : Velocity d) -
    ⟪(omega : Velocity d), (nu : Velocity d)⟫_ℝ • (nu : Velocity d)
  let q : Velocity d := b - ⟪b, (nu : Velocity d)⟫_ℝ • (nu : Velocity d)
  have contained :
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
        ‖(⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) - b) -
          ⟪⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ • (omega : Velocity d) - b,
            (nu : Velocity d)⟫_ℝ • (nu : Velocity d)‖ ≤ delta} ⊆
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
        |⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ - ⟪q, p⟫_ℝ / ‖p‖ ^ 2| ≤
          delta / ‖p‖} := by
    intro v₂ hv₂
    exact ⟨hv₂.1, normal_affine_tube_scalar_constraint nu omega (v₁ - v₂) b
      delta nondegenerate hv₂.2⟩
  exact (measure_mono contained).trans
    (TranslatedNormalSlabVolume.volume_shifted_normal_velocity_le
      hd omega v₁ (⟪q, p⟫_ℝ / ‖p‖ ^ 2) R (delta / ‖p‖)
      hR (div_nonneg hdelta (norm_nonneg p)))

end

end Boltzmann.HardSphere.NormalAffineTubeVelocitySlice
