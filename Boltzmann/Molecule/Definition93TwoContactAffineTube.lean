module

public import Boltzmann.Molecule.Definition93TwoContactTimeSeparation
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The affine velocity tube forced by two original contacts

Source: the locked arXiv:2408.07818v3,
Proposition 9.3(1), equations (9.27)--(9.29), complete printed pages 78--79.

The two literal contact errors have difference `A + (t₂ - t₁) • w`,
where `A = x₁ - x₇ + t₁ • (v₁ - v₇)` and `w = vⱼ - v₇`.
An exact Gram identity yields the perpendicular tube width without any
division by the time gap. In particular, equal or negative times are
allowed; only the displayed direction `A` must be nonzero.

The last theorem exhibits a literal point on the corresponding affine
line for `v₁ - vⱼ`. These are pointwise statements, not an exterior-norm
assertion, a volume estimate, a source decomposition, or Proposition 9.3.
Both original contact hypotheses are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TwoContactAffineTube

open scoped InnerProductSpace

noncomputable section

/-- The literal orthogonal remainder has the exact Gram square. -/
theorem projection_gram_identity
    {d : ℕ} (A w : Velocity d) (hA : A ≠ 0) :
    ‖A‖ ^ 2 * ‖w - (⟪A, w⟫_ℝ / ‖A‖ ^ 2) • A‖ ^ 2 =
      ‖A‖ ^ 2 * ‖w‖ ^ 2 - ⟪A, w⟫_ℝ ^ 2 := by
  have hnorm : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm A w]
  field_simp [hnorm]
  ring

/-- Adding any multiple of the second vector to the first preserves its
Gram determinant. No time ordering or nonzero vector is needed here. -/
theorem gram_add_smul_right
    {d : ℕ} (A w : Velocity d) (s : ℝ) :
    ‖A + s • w‖ ^ 2 * ‖w‖ ^ 2 - ⟪A + s • w, w⟫_ℝ ^ 2 =
      ‖A‖ ^ 2 * ‖w‖ ^ 2 - ⟪A, w⟫_ℝ ^ 2 := by
  simp only [norm_add_sq_real, inner_add_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The two original contact inequalities force a tube around the
nonzero direction `x₁ - x₇ + t₁ • (v₁ - v₇)`. The radius is derived from
the contacts themselves, not supplied as a separate tube hypothesis. -/
theorem relative_velocity_perpendicular_le_of_two_contacts
    {d : ℕ} (x₁ xⱼ x₇ : Position d) (v₁ vⱼ v₇ : Velocity d)
    (t₁ t₂ epsilon : ℝ)
    (contact₁ : ‖xⱼ - x₁ + t₁ • (vⱼ - v₁)‖ ≤ epsilon)
    (contact₂ : ‖xⱼ - x₇ + t₂ • (vⱼ - v₇)‖ ≤ epsilon)
    (direction_nonzero : x₁ - x₇ + t₁ • (v₁ - v₇) ≠ 0) :
    let A : Velocity d := x₁ - x₇ + t₁ • (v₁ - v₇)
    let w : Velocity d := vⱼ - v₇
    ‖w - (⟪A, w⟫_ℝ / ‖A‖ ^ 2) • A‖ ≤
      2 * epsilon * ‖w‖ / ‖A‖ := by
  let A : Velocity d := x₁ - x₇ + t₁ • (v₁ - v₇)
  let w : Velocity d := vⱼ - v₇
  let error₁ : Position d := xⱼ - x₁ + t₁ • (vⱼ - v₁)
  let error₂ : Position d := xⱼ - x₇ + t₂ • (vⱼ - v₇)
  let E : Velocity d := error₂ - error₁
  let P : Velocity d := w - (⟪A, w⟫_ℝ / ‖A‖ ^ 2) • A
  change ‖P‖ ≤ 2 * epsilon * ‖w‖ / ‖A‖
  have hA : A ≠ 0 := direction_nonzero
  have hnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have epsilon_nonneg : 0 ≤ epsilon := (norm_nonneg _).trans contact₁
  have error_identity : E = A + (t₂ - t₁) • w := by
    dsimp only [E, error₁, error₂, A, w]
    module
  have error_bound : ‖E‖ ≤ 2 * epsilon := by
    calc
      ‖E‖ ≤ ‖error₂‖ + ‖error₁‖ := norm_sub_le _ _
      _ ≤ epsilon + epsilon := add_le_add contact₂ contact₁
      _ = 2 * epsilon := (two_mul epsilon).symm
  have error_sq : ‖E‖ ^ 2 ≤ (2 * epsilon) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg E) (by positivity)).mpr error_bound
  have squared : (‖A‖ * ‖P‖) ^ 2 ≤ (2 * epsilon * ‖w‖) ^ 2 := by
    calc
      (‖A‖ * ‖P‖) ^ 2 = ‖A‖ ^ 2 * ‖P‖ ^ 2 := mul_pow _ _ _
      _ = ‖A‖ ^ 2 * ‖w‖ ^ 2 - ⟪A, w⟫_ℝ ^ 2 :=
        projection_gram_identity A w hA
      _ = ‖E‖ ^ 2 * ‖w‖ ^ 2 - ⟪E, w⟫_ℝ ^ 2 := by
        rw [error_identity]
        exact (gram_add_smul_right A w (t₂ - t₁)).symm
      _ ≤ ‖E‖ ^ 2 * ‖w‖ ^ 2 := sub_le_self _ (sq_nonneg _)
      _ ≤ (2 * epsilon) ^ 2 * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right error_sq (sq_nonneg _)
      _ = (2 * epsilon * ‖w‖) ^ 2 := (mul_pow _ _ _).symm
  have unsquared : ‖A‖ * ‖P‖ ≤ 2 * epsilon * ‖w‖ :=
    (sq_le_sq₀ (mul_nonneg (norm_nonneg A) (norm_nonneg P))
      (by positivity)).mp squared
  apply (le_div_iff₀ hnorm).mpr
  calc
    ‖P‖ * ‖A‖ = ‖A‖ * ‖P‖ := mul_comm _ _
    _ ≤ 2 * epsilon * ‖w‖ := unsquared

/-- The same bound for `u = v₁ - vⱼ`, with an explicit comparison point
on the affine line through `v₁ - v₇` in direction `A`. -/
theorem relative_velocity_affine_tube_of_two_contacts
    {d : ℕ} (x₁ xⱼ x₇ : Position d) (v₁ vⱼ v₇ : Velocity d)
    (t₁ t₂ epsilon : ℝ)
    (contact₁ : ‖xⱼ - x₁ + t₁ • (vⱼ - v₁)‖ ≤ epsilon)
    (contact₂ : ‖xⱼ - x₇ + t₂ • (vⱼ - v₇)‖ ≤ epsilon)
    (direction_nonzero : x₁ - x₇ + t₁ • (v₁ - v₇) ≠ 0) :
    let A : Velocity d := x₁ - x₇ + t₁ • (v₁ - v₇)
    ‖(v₁ - vⱼ) -
        ((v₁ - v₇) - (⟪A, vⱼ - v₇⟫_ℝ / ‖A‖ ^ 2) • A)‖ ≤
      2 * epsilon * ‖vⱼ - v₇‖ / ‖A‖ := by
  let A : Velocity d := x₁ - x₇ + t₁ • (v₁ - v₇)
  let coefficient : ℝ := ⟪A, vⱼ - v₇⟫_ℝ / ‖A‖ ^ 2
  change ‖(v₁ - vⱼ) - ((v₁ - v₇) - coefficient • A)‖ ≤
    2 * epsilon * ‖vⱼ - v₇‖ / ‖A‖
  have identity : (v₁ - vⱼ) - ((v₁ - v₇) - coefficient • A) =
      -((vⱼ - v₇) - coefficient • A) := by
    module
  rw [identity, norm_neg]
  exact relative_velocity_perpendicular_le_of_two_contacts
    x₁ xⱼ x₇ v₁ vⱼ v₇ t₁ t₂ epsilon contact₁ contact₂ direction_nonzero

end

end Boltzmann.Molecule.TwoContactAffineTube
