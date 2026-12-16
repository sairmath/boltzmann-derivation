module

public import Boltzmann.HardSphere.NativeHemisphereFrameSmooth

/-!
# A two-point estimate for the actual hemisphere frame


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3,
printed pages 81--82, the frame control before (9.45). This is the
centered estimate underlying the actual derivative bound, with the
comparison point quantified over every nonzero displacement. Only the
base point lies in the closed hemisphere opposite the reference normal.
The comparison point need not lie in that hemisphere, and its reflection
difference may vanish: the genuine total rank-one formula is retained.

The canonical output-normal reference is unchanged and is matched
explicitly to the frame reference at both nonzero displacements. The
proof uses normalization and the actual reflection formula, not a
derivative bound integrated along a path. No path-avoidance assumption,
global injectivity, source identity or change of variables is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeHemisphereFrameLipschitz

open NormedSpace MeasurableNormalReflection ActualOutputNormal
open NativeHemisphereFrameSmooth

noncomputable section

private theorem normalized_norm_le_one {d : ℕ} (x : Velocity d) :
    ‖normalize x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp only [hx, normalize_zero_eq_zero, norm_zero, zero_le_one]
  · exact (norm_normalize hx).le

private theorem centered_normalization_bound {d : ℕ} {x : Velocity d}
    (hx : x ≠ 0) (y : Velocity d) :
    ‖normalize y - normalize x‖ ≤ 2 * ‖y - x‖ / ‖x‖ := by
  have identity :
      ‖x‖ • (normalize y - normalize x) =
        (‖x‖ - ‖y‖) • normalize y + (y - x) := by
    rw [smul_sub, sub_smul, norm_smul_normalize, norm_smul_normalize]
    abel
  have reverseTriangle : |‖x‖ - ‖y‖| ≤ ‖y - x‖ := by
    simpa only [norm_sub_rev] using abs_norm_sub_norm_le x y
  have scaled : ‖x‖ * ‖normalize y - normalize x‖ ≤ 2 * ‖y - x‖ := by
    calc
      ‖x‖ * ‖normalize y - normalize x‖ =
          ‖‖x‖ • (normalize y - normalize x)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
      _ = ‖(‖x‖ - ‖y‖) • normalize y + (y - x)‖ := congrArg norm identity
      _ ≤ ‖(‖x‖ - ‖y‖) • normalize y‖ + ‖y - x‖ := norm_add_le _ _
      _ = |‖x‖ - ‖y‖| * ‖normalize y‖ + ‖y - x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |‖x‖ - ‖y‖| * 1 + ‖y - x‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_left (normalized_norm_le_one y) (abs_nonneg _)) le_rfl
      _ ≤ ‖y - x‖ + ‖y - x‖ := by
        simpa only [mul_one] using add_le_add reverseTriangle le_rfl
      _ = 2 * ‖y - x‖ := by ring
  apply (le_div_iff₀ (norm_pos_iff.mpr hx)).2
  simpa only [mul_comm] using scaled

private theorem reflection_rank_one_formula {d : ℕ}
    (nref n : CollisionNormal d) (u : Velocity d) :
    normalReflection nref n u =
      u - (2 * inner ℝ (normalize ((nref : Velocity d) - (n : Velocity d))) u) •
        normalize ((nref : Velocity d) - (n : Velocity d)) := by
  rw [normalReflection_apply]
  simp only [NormedSpace.normalize, real_inner_smul_left, smul_smul]
  apply congrArg (fun c : ℝ => u - c • ((nref : Velocity d) - (n : Velocity d)))
  simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
  ring

private theorem rank_one_difference_bound {d : ℕ}
    (u m n : Velocity d) (hm : ‖m‖ ≤ 1) (hn : ‖n‖ ≤ 1) :
    ‖(u - (2 * inner ℝ m u) • m) - (u - (2 * inner ℝ n u) • n)‖ ≤
      4 * ‖u‖ * ‖m - n‖ := by
  have split :
      (u - (2 * inner ℝ m u) • m) - (u - (2 * inner ℝ n u) • n) =
        (-2 : ℝ) •
          ((inner ℝ m u) • (m - n) + (inner ℝ (m - n) u) • n) := by
    rw [inner_sub_left]
    module
  have firstInner : |inner ℝ m u| ≤ ‖u‖ := by
    calc
      |inner ℝ m u| ≤ ‖m‖ * ‖u‖ := abs_real_inner_le_norm m u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hm (norm_nonneg u)
      _ = ‖u‖ := one_mul _
  have secondInner : |inner ℝ (m - n) u| ≤ ‖m - n‖ * ‖u‖ :=
    abs_real_inner_le_norm _ _
  calc
    ‖(u - (2 * inner ℝ m u) • m) - (u - (2 * inner ℝ n u) • n)‖ =
        2 * ‖(inner ℝ m u) • (m - n) + (inner ℝ (m - n) u) • n‖ := by
      rw [split, norm_smul]
      norm_num
    _ ≤ 2 * (‖(inner ℝ m u) • (m - n)‖ + ‖(inner ℝ (m - n) u) • n‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = 2 * (|inner ℝ m u| * ‖m - n‖ + |inner ℝ (m - n) u| * ‖n‖) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * (‖u‖ * ‖m - n‖ + (‖m - n‖ * ‖u‖) * 1) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add
        (mul_le_mul_of_nonneg_right firstInner (norm_nonneg _))
        (mul_le_mul secondInner hn (norm_nonneg _) (by positivity))
    _ = 4 * ‖u‖ * ‖m - n‖ := by ring

/-- A centered two-point bound for the actual canonical-normal frame.
Only the nonzero base point has an opposite-hemisphere hypothesis; the
other point is any nonzero displacement, without a path condition. -/
theorem norm_normalReflection_outputNormal_sub_le
    {d : ℕ} (n0 nref : CollisionNormal d) (u : Velocity d)
    {X Y : Velocity d} (hX : X ≠ 0) (hY : Y ≠ 0)
    (hemX : inner ℝ (nref : Velocity d) X ≤ 0) :
    ‖normalReflection nref (outputNormal n0 0 Y) u -
        normalReflection nref (outputNormal n0 0 X) u‖ ≤
      (16 * ‖u‖ / ‖X‖) * ‖Y - X‖ := by
  have canonicalX : outputNormal n0 0 X = outputNormal nref 0 X := by
    apply Subtype.ext
    rw [outputNormal_coe_of_ne n0 0 X hX, outputNormal_coe_of_ne nref 0 X hX]
  have canonicalY : outputNormal n0 0 Y = outputNormal nref 0 Y := by
    apply Subtype.ext
    rw [outputNormal_coe_of_ne n0 0 Y hY, outputNormal_coe_of_ne nref 0 Y hY]
  rw [canonicalY, canonicalX]
  let delta : Velocity d → Velocity d := fun Z => (nref : Velocity d) - normalize Z
  have directionX : (outputNormal nref 0 X : Velocity d) = normalize X := by
    simpa only [NormedSpace.normalize, sub_zero] using outputNormal_coe_of_ne nref 0 X hX
  have directionY : (outputNormal nref 0 Y : Velocity d) = normalize Y := by
    simpa only [NormedSpace.normalize, sub_zero] using outputNormal_coe_of_ne nref 0 Y hY
  have denominatorSquared : (2 : ℝ) ≤ ‖delta X‖ ^ 2 := by
    simpa only [delta, directionX] using normalReflection_denominator_ge_two nref hX hemX
  have denominator : (1 : ℝ) ≤ ‖delta X‖ := by
    nlinarith [norm_nonneg (delta X)]
  have deltaNonzero : delta X ≠ 0 := by
    intro equal
    rw [equal, norm_zero] at denominator
    norm_num at denominator
  have differenceNorm : ‖delta Y - delta X‖ = ‖normalize Y - normalize X‖ := by
    have same : delta Y - delta X = -(normalize Y - normalize X) := by
      dsimp only [delta]
      abel
    rw [same, norm_neg]
  have normalizedDelta :
      ‖normalize (delta Y) - normalize (delta X)‖ ≤
        2 * ‖normalize Y - normalize X‖ := by
    calc
      ‖normalize (delta Y) - normalize (delta X)‖ ≤
          2 * ‖delta Y - delta X‖ / ‖delta X‖ :=
        centered_normalization_bound deltaNonzero (delta Y)
      _ ≤ 2 * ‖delta Y - delta X‖ := div_le_self (by positivity) denominator
      _ = 2 * ‖normalize Y - normalize X‖ := by rw [differenceNorm]
  calc
    ‖normalReflection nref (outputNormal nref 0 Y) u -
        normalReflection nref (outputNormal nref 0 X) u‖ ≤
        4 * ‖u‖ * ‖normalize (delta Y) - normalize (delta X)‖ := by
      rw [reflection_rank_one_formula, reflection_rank_one_formula, directionY, directionX]
      exact rank_one_difference_bound u _ _
        (normalized_norm_le_one (delta Y)) (normalized_norm_le_one (delta X))
    _ ≤ 4 * ‖u‖ * (2 * ‖normalize Y - normalize X‖) :=
      mul_le_mul_of_nonneg_left normalizedDelta (by positivity)
    _ ≤ 4 * ‖u‖ * (2 * (2 * ‖Y - X‖ / ‖X‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (centered_normalization_bound hX Y) (by norm_num))
        (by positivity)
    _ = (16 * ‖u‖ / ‖X‖) * ‖Y - X‖ := by ring

end

end Boltzmann.HardSphere.NativeHemisphereFrameLipschitz
