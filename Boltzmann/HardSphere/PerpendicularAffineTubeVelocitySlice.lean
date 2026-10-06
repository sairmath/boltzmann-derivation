module

public import Boltzmann.HardSphere.TranslatedNormalSlabVolume

/-!
# Fixed-angle perpendicular affine tubes give native velocity slabs

Source: the locked arXiv:2408.07818v3,
Proposition 9.3(1), the joint angular-volume step after (9.28), complete
printed pages 78--79.

Choose one fixed unit eta perpendicular to the tube axis nu. Testing the
literal projected perpendicular-velocity tube against eta gives a scalar
constraint with direction k = eta - inner(eta,omega)*omega. Its translated
center is retained exactly. At k != 0, literal normalization and the
existing native translated-slab theorem bound the original v2 ball.

The direction norm is exactly the sine-type cap variable with pole eta.
An actual eta is constructed in every dimension at least two using a
reflection of two distinct coordinate units, so its existence is not an
extra geometric premise. No angular-dependent measurable choice, uniform
angle bound, small-flux assertion, joint integral, source law, or complete
Proposition 9.3 estimate is supplied here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.PerpendicularAffineTubeVelocitySlice

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- In dimension at least two, construct a fixed actual unit normal
orthogonal to the given axis by reflecting two distinct coordinate units. -/
theorem exists_collisionNormal_orthogonal
    {d : ℕ} (hd : 2 ≤ d) (nu : CollisionNormal d) :
    ∃ eta : CollisionNormal d,
      ⟪(eta : Velocity d), (nu : Velocity d)⟫_ℝ = 0 := by
  classical
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have different : i ≠ j := by
    intro equal
    have values := congrArg Fin.val equal
    norm_num [i, j] at values
  let e₀ : Velocity d := EuclideanSpace.single i (1 : ℝ)
  let e₁ : Velocity d := EuclideanSpace.single j (1 : ℝ)
  have same_norm : ‖e₀‖ = ‖(nu : Velocity d)‖ := by
    simp only [e₀, PiLp.norm_single, Real.norm_eq_abs, abs_one,
      CollisionNormal.norm_coe]
  let A : Velocity d ≃ₗᵢ[ℝ] Velocity d :=
    Submodule.reflection (Submodule.span ℝ {e₀ - (nu : Velocity d)})ᗮ
  have axis_image : A e₀ = (nu : Velocity d) :=
    Submodule.reflection_sub same_norm
  have unit : ‖A e₁‖ = 1 := by
    rw [A.norm_map]
    simp only [e₁, PiLp.norm_single, Real.norm_eq_abs, abs_one]
  let eta : CollisionNormal d := ⟨A e₁, by
    simpa only [Metric.mem_sphere, dist_zero_right] using unit⟩
  refine ⟨eta, ?_⟩
  change ⟪A e₁, (nu : Velocity d)⟫_ℝ = 0
  rw [← axis_image, A.inner_map_map]
  simp only [e₀, EuclideanSpace.inner_single_right, e₁,
    PiLp.single_eq_of_ne 2 different, conj_trivial, mul_zero]

/-- The slab direction degenerates exactly at the double polar cap
centered at eta. Both vectors are literal unit collision normals. -/
theorem perpendicular_direction_norm_eq_polar
    {d : ℕ} (eta omega : CollisionNormal d) :
    ‖(eta : Velocity d) -
        ⟪(eta : Velocity d), (omega : Velocity d)⟫_ℝ • (omega : Velocity d)‖ =
      ‖(omega : Velocity d) -
        ⟪(omega : Velocity d), (eta : Velocity d)⟫_ℝ • (eta : Velocity d)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, sq_abs, CollisionNormal.norm_coe,
    one_pow, mul_one, real_inner_comm (eta : Velocity d) (omega : Velocity d)]

/-- Testing the actual tube against the fixed orthogonal unit eta keeps
the full affine center. This implication also holds when k = 0. -/
theorem perpendicular_affine_tube_scalar_constraint
    {d : ℕ} (nu eta omega : CollisionNormal d)
    (orthogonal : ⟪(eta : Velocity d), (nu : Velocity d)⟫_ℝ = 0)
    (u b : Velocity d) (delta : ℝ)
    (tube :
      ‖((u - ⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) - b) -
        ⟪(u - ⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) - b,
          (nu : Velocity d)⟫_ℝ • (nu : Velocity d)‖ ≤ delta) :
    let k : Velocity d := (eta : Velocity d) -
      ⟪(eta : Velocity d), (omega : Velocity d)⟫_ℝ • (omega : Velocity d)
    |⟪u, k⟫_ℝ - ⟪b, (eta : Velocity d)⟫_ℝ| ≤ delta := by
  let k : Velocity d := (eta : Velocity d) -
    ⟪(eta : Velocity d), (omega : Velocity d)⟫_ℝ • (omega : Velocity d)
  let y : Velocity d :=
    (u - ⟪u, (omega : Velocity d)⟫_ℝ • (omega : Velocity d)) - b
  have orthogonal' : ⟪(nu : Velocity d), (eta : Velocity d)⟫_ℝ = 0 := by
    rw [real_inner_comm (eta : Velocity d) (nu : Velocity d), orthogonal]
  have identity :
      ⟪y - ⟪y, (nu : Velocity d)⟫_ℝ • (nu : Velocity d),
        (eta : Velocity d)⟫_ℝ = ⟪u, k⟫_ℝ - ⟪b, (eta : Velocity d)⟫_ℝ := by
    dsimp only [y, k]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, orthogonal', mul_zero, sub_zero,
      real_inner_comm (eta : Velocity d) (omega : Velocity d)]
    ring
  calc
    |⟪u, k⟫_ℝ - ⟪b, (eta : Velocity d)⟫_ℝ| =
        |⟪y - ⟪y, (nu : Velocity d)⟫_ℝ • (nu : Velocity d),
          (eta : Velocity d)⟫_ℝ| := congrArg abs identity.symm
    _ ≤ ‖y - ⟪y, (nu : Velocity d)⟫_ℝ • (nu : Velocity d)‖ *
        ‖(eta : Velocity d)‖ := abs_real_inner_le_norm _ _
    _ = ‖y - ⟪y, (nu : Velocity d)⟫_ℝ • (nu : Velocity d)‖ := by
      rw [CollisionNormal.norm_coe, mul_one]
    _ ≤ delta := tube

/-- At a nondegenerate angle, the perpendicular affine-tube slice has
the existing native translated-slab bound. The original velocity cutoff
and both fixed vectors are unchanged; neither fixed vector is bounded. -/
theorem volume_perpendicular_affine_tube_velocity_le
    {d : ℕ} (hd : 0 < d) (nu eta omega : CollisionNormal d)
    (orthogonal : ⟪(eta : Velocity d), (nu : Velocity d)⟫_ℝ = 0)
    (v₁ b : Velocity d) (R delta : ℝ) (hR : 0 ≤ R) (hdelta : 0 ≤ delta)
    (nondegenerate : (eta : Velocity d) -
      ⟪(eta : Velocity d), (omega : Velocity d)⟫_ℝ • (omega : Velocity d) ≠ 0) :
    let k : Velocity d := (eta : Velocity d) -
      ⟪(eta : Velocity d), (omega : Velocity d)⟫_ℝ • (omega : Velocity d)
    volume {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
      ‖((v₁ - v₂) - ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ •
          (omega : Velocity d) - b) -
        ⟪(v₁ - v₂) - ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ •
          (omega : Velocity d) - b, (nu : Velocity d)⟫_ℝ •
            (nu : Velocity d)‖ ≤ delta} ≤
      ENNReal.ofReal (2 * (delta / ‖k‖)) * ENNReal.ofReal (2 * R) ^ (d - 1) := by
  let k : Velocity d := (eta : Velocity d) -
    ⟪(eta : Velocity d), (omega : Velocity d)⟫_ℝ • (omega : Velocity d)
  have norm_ne : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr nondegenerate
  have normalized : ‖(‖k‖⁻¹ : ℝ) • k‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg k)), inv_mul_cancel₀ norm_ne]
  let normal : CollisionNormal d := ⟨(‖k‖⁻¹ : ℝ) • k, by
    simpa only [Metric.mem_sphere, dist_zero_right] using normalized⟩
  have contained :
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
        ‖((v₁ - v₂) - ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ •
            (omega : Velocity d) - b) -
          ⟪(v₁ - v₂) - ⟪v₁ - v₂, (omega : Velocity d)⟫_ℝ •
            (omega : Velocity d) - b, (nu : Velocity d)⟫_ℝ •
              (nu : Velocity d)‖ ≤ delta} ⊆
      {v₂ : Velocity d | ‖v₂‖ ≤ R ∧
        |⟪v₁ - v₂, (normal : Velocity d)⟫_ℝ -
          ⟪b, (eta : Velocity d)⟫_ℝ / ‖k‖| ≤ delta / ‖k‖} := by
    intro v₂ hv₂
    refine ⟨hv₂.1, ?_⟩
    have scalar := perpendicular_affine_tube_scalar_constraint
      nu eta omega orthogonal (v₁ - v₂) b delta hv₂.2
    have identity :
        ⟪v₁ - v₂, (normal : Velocity d)⟫_ℝ -
            ⟪b, (eta : Velocity d)⟫_ℝ / ‖k‖ =
          (⟪v₁ - v₂, k⟫_ℝ - ⟪b, (eta : Velocity d)⟫_ℝ) / ‖k‖ := by
      change ⟪v₁ - v₂, (‖k‖⁻¹ : ℝ) • k⟫_ℝ -
        ⟪b, (eta : Velocity d)⟫_ℝ / ‖k‖ = _
      rw [real_inner_smul_right]
      simp only [div_eq_mul_inv]
      ring
    rw [identity, abs_div, abs_of_nonneg (norm_nonneg k)]
    exact div_le_div_of_nonneg_right scalar (norm_nonneg k)
  exact (measure_mono contained).trans
    (TranslatedNormalSlabVolume.volume_shifted_normal_velocity_le
      hd normal v₁ (⟪b, (eta : Velocity d)⟫_ℝ / ‖k‖) R (delta / ‖k‖)
      hR (div_nonneg hdelta (norm_nonneg k)))

end

end Boltzmann.HardSphere.PerpendicularAffineTubeVelocitySlice
