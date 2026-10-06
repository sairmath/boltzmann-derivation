module

public import Boltzmann.HardSphere.NativeHemisphereFrameSmooth

/-!
# Quantitative derivative of the actual opposite-hemisphere frame


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, the local frame estimate needed before (9.45). The map is
the existing total normal reflection, not a replacement frame. A centered
normalization estimate, the rank-one reflection formula and the actual
hemisphere denominator bound give the constant sixteen. The derivative
bound is then obtained from the already-proved local smoothness and the
centered norm estimate; no Lipschitz or derivative premise is supplied.

The native perpendicular-sphere specialization retains its ambient unit
vector, including dimension two. This file proves no determinant bound,
injectivity, source transformation, boundary trace or Delta identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeHemisphereFrameDerivative

open Filter NormedSpace MeasurableNormalReflection ActualOutputNormal
open NativePerpendicularSphereProfile NativeHemisphereFrameSmooth
open scoped Topology

noncomputable section

private theorem norm_normalize_le_one {d : ℕ} (x : Velocity d) :
    ‖normalize x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp only [hx, normalize_zero_eq_zero, norm_zero, zero_le_one]
  · exact (norm_normalize hx).le

private theorem norm_normalize_sub_le {d : ℕ} {x : Velocity d}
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
          (mul_le_mul_of_nonneg_left (norm_normalize_le_one y) (abs_nonneg _)) le_rfl
      _ ≤ ‖y - x‖ + ‖y - x‖ := by
        simpa only [mul_one] using add_le_add reverseTriangle le_rfl
      _ = 2 * ‖y - x‖ := by ring
  apply (le_div_iff₀ (norm_pos_iff.mpr hx)).2
  simpa only [mul_comm] using scaled

private theorem normalReflection_normalized_apply {d : ℕ}
    (nref n : CollisionNormal d) (u : Velocity d) :
    normalReflection nref n u =
      u - (2 * inner ℝ (normalize ((nref : Velocity d) - (n : Velocity d))) u) •
        normalize ((nref : Velocity d) - (n : Velocity d)) := by
  rw [normalReflection_apply]
  simp only [NormedSpace.normalize, real_inner_smul_left, smul_smul]
  apply congrArg (fun c : ℝ => u - c • ((nref : Velocity d) - (n : Velocity d)))
  simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
  ring

private theorem rank_one_reflection_difference_le {d : ℕ}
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

/-- The actual total frame has derivative norm at most sixteen times the
length of its fixed input divided by the nonzero displacement. The
hemisphere hypothesis controls the genuine reflection denominator. -/
theorem norm_fderiv_normalReflection_outputNormal_le
    {d : ℕ} (nref : CollisionNormal d) (u : Velocity d) {X : Velocity d}
    (hX : X ≠ 0) (hhem : inner ℝ (nref : Velocity d) X ≤ 0) :
    ‖fderiv ℝ (fun Y : Velocity d =>
      normalReflection nref (outputNormal nref 0 Y) u) X‖ ≤ 16 * ‖u‖ / ‖X‖ := by
  let delta : Velocity d → Velocity d := fun Y => (nref : Velocity d) - normalize Y
  have directionX : (outputNormal nref 0 X : Velocity d) = normalize X := by
    simpa only [NormedSpace.normalize, sub_zero] using outputNormal_coe_of_ne nref 0 X hX
  have denominatorSquared : (2 : ℝ) ≤ ‖delta X‖ ^ 2 := by
    simpa only [delta, directionX] using normalReflection_denominator_ge_two nref hX hhem
  have denominator : (1 : ℝ) ≤ ‖delta X‖ := by
    nlinarith [norm_nonneg (delta X)]
  have deltaNonzero : delta X ≠ 0 := by
    intro equal
    rw [equal, norm_zero] at denominator
    norm_num at denominator
  have differentiable : DifferentiableAt ℝ
      (fun Y : Velocity d => normalReflection nref (outputNormal nref 0 Y) u) X :=
    (contDiffAt_normalReflection_outputNormal nref u hX hhem).differentiableAt (by simp)
  refine differentiable.hasFDerivAt.le_of_lip' (by positivity) ?_
  filter_upwards [eventually_ne_nhds hX] with Y hY
  have directionY : (outputNormal nref 0 Y : Velocity d) = normalize Y := by
    simpa only [NormedSpace.normalize, sub_zero] using outputNormal_coe_of_ne nref 0 Y hY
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
        norm_normalize_sub_le deltaNonzero (delta Y)
      _ ≤ 2 * ‖delta Y - delta X‖ := div_le_self (by positivity) denominator
      _ = 2 * ‖normalize Y - normalize X‖ := by rw [differenceNorm]
  calc
    ‖normalReflection nref (outputNormal nref 0 Y) u -
        normalReflection nref (outputNormal nref 0 X) u‖ ≤
        4 * ‖u‖ * ‖normalize (delta Y) - normalize (delta X)‖ := by
      rw [normalReflection_normalized_apply, normalReflection_normalized_apply,
        directionY, directionX]
      exact rank_one_reflection_difference_le u _ _
        (norm_normalize_le_one (delta Y)) (norm_normalize_le_one (delta X))
    _ ≤ 4 * ‖u‖ * (2 * ‖normalize Y - normalize X‖) :=
      mul_le_mul_of_nonneg_left normalizedDelta (by positivity)
    _ ≤ 4 * ‖u‖ * (2 * (2 * ‖Y - X‖ / ‖X‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_normalize_sub_le hX Y) (by norm_num))
        (by positivity)
    _ = (16 * ‖u‖ / ‖X‖) * ‖Y - X‖ := by ring

/-- In particular, the ambient realization of the actual native
perpendicular-sphere transport has derivative norm at most sixteen
divided by the displacement norm. No sphere-family smoothness premise
or replacement frame is used. -/
theorem norm_fderiv_perpendicularSphereReflection_outputNormal_le
    {d : ℕ} (nref : CollisionNormal d)
    (theta : Metric.sphere (0 : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) 1)
    {X : Velocity d} (hX : X ≠ 0)
    (hhem : inner ℝ (nref : Velocity d) X ≤ 0) :
    ‖fderiv ℝ (fun Y : Velocity d =>
      ((perpendicularSphereReflection nref (outputNormal nref 0 Y) theta :
        (Submodule.span ℝ {(outputNormal nref 0 Y : Velocity d)})ᗮ) : Velocity d)) X‖ ≤
      16 / ‖X‖ := by
  change ‖fderiv ℝ (fun Y : Velocity d =>
    normalReflection nref (outputNormal nref 0 Y)
      ((theta : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) : Velocity d)) X‖ ≤ 16 / ‖X‖
  have unit : ‖((theta : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) : Velocity d)‖ = 1 := by
    change ‖(theta : (Submodule.span ℝ {(nref : Velocity d)})ᗮ)‖ = 1
    exact norm_eq_of_mem_sphere theta
  simpa only [unit, mul_one] using norm_fderiv_normalReflection_outputNormal_le nref
    ((theta : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) : Velocity d) hX hhem

end

end Boltzmann.HardSphere.NativeHemisphereFrameDerivative
