module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic

/-!
# The triangle-excess comparison in the supplied BFK proof

This module expands Lemma 3 of `latex/BFK.tex` in a real inner product space.
The distance is to the closed segment, including its endpoints.  The constant
is explicit and independent of the points or the dimension.
-/

@[expose] public section

namespace Boltzmann.HardSphere.BFK

open scoped InnerProductSpace
open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The extra length incurred by traveling from `x` to `y` through `z`. -/
def triangleExcess (x y z : E) : ℝ := dist x z + dist z y - dist x y

omit [InnerProductSpace ℝ E] in
theorem triangleExcess_nonneg (x y z : E) : 0 ≤ triangleExcess x y z := by
  exact sub_nonneg.mpr (dist_triangle x z y)

/-- A quadratic upper estimate for the increment of a Euclidean norm. -/
theorem norm_increment_mul_le (a w : E) :
    2 * ‖a‖ * (‖a + w‖ - ‖a‖) ≤ 2 * ⟪a, w⟫_ℝ + ‖w‖ ^ 2 := by
  have h := norm_add_sq_real a w
  nlinarith [sq_nonneg (‖a + w‖ - ‖a‖)]

private theorem weighted_sum_norm_sq (a b : E) :
    ‖‖b‖ • a + ‖a‖ • b‖ ^ 2 =
      ‖a‖ * ‖b‖ * ((‖a‖ + ‖b‖) ^ 2 - ‖a - b‖ ^ 2) := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    real_inner_smul_left, real_inner_smul_right]
  ring

private theorem weighted_point_mem_segment (x y z : E)
    (ha : 0 < ‖z - x‖) (hb : 0 < ‖z - y‖) :
    (‖z - y‖ / (‖z - x‖ + ‖z - y‖)) • x +
        (‖z - x‖ / (‖z - x‖ + ‖z - y‖)) • y ∈ segment ℝ x y := by
  apply mem_segment_iff_div.mpr
  refine ⟨‖z - y‖, ‖z - x‖, hb.le, ha.le, by linarith, ?_⟩
  simp only [add_comm]

/-- Quantitative form of BFK Lemma 3.  A displacement controlled by the
distance to the closed segment increases triangle excess by at most
`(1 + C)^2`.  No assumption on where the orthogonal projection falls is
needed, and coincident endpoints are included. -/
theorem triangleExcess_le_mul_of_dist_le_infDist (x y z g : E)
    {C : ℝ} (hC : 0 ≤ C)
    (hclose : dist z g ≤ C * infDist z (segment ℝ x y)) :
    triangleExcess x y g ≤ (1 + C) ^ 2 * triangleExcess x y z := by
  by_cases hzx : z = x
  · subst z
    rw [infDist_zero_of_mem (left_mem_segment ℝ x y), mul_zero] at hclose
    have hxg : x = g := dist_le_zero.mp hclose
    subst g
    simp [triangleExcess]
  by_cases hzy : z = y
  · subst z
    rw [infDist_zero_of_mem (right_mem_segment ℝ x y), mul_zero] at hclose
    have hyg : y = g := dist_le_zero.mp hclose
    subst g
    simp [triangleExcess]
  let a : E := z - x
  let b : E := z - y
  let w : E := g - z
  let A : ℝ := ‖a‖
  let B : ℝ := ‖b‖
  let W : E := B • a + A • b
  let S : ℝ := A + B
  let L : ℝ := dist x y
  let D : ℝ := triangleExcess x y z
  let Dg : ℝ := triangleExcess x y g
  have hA : 0 < A := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
  have hB : 0 < B := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
  have hS : 0 < S := add_pos hA hB
  have hAB : 0 < A * B := mul_pos hA hB
  have hL : 0 ≤ L := dist_nonneg
  have hD : 0 ≤ D := triangleExcess_nonneg x y z
  have hDdef : D = S - L := by
    simp [D, S, A, B, a, b, L, triangleExcess, dist_eq_norm, norm_sub_rev]
  have hSL : L ≤ S := by linarith
  have hW : ‖W‖ ^ 2 = A * B * (S ^ 2 - L ^ 2) := by
    have hab : a - b = y - x := by dsimp [a, b]; abel
    simpa only [W, A, B, S, L, hab, dist_eq_norm, norm_sub_rev] using
      weighted_sum_norm_sq a b
  let p : E := (B / S) • x + (A / S) • y
  have hp : p ∈ segment ℝ x y := weighted_point_mem_segment x y z hA hB
  have hpW : z - p = (1 / S) • W := by
    have hmul : S • (z - p) = W := by
      have hcA : S * (A / S) = A := by field_simp
      have hcB : S * (B / S) = B := by field_simp
      dsimp only [p, W, a, b]
      simp only [smul_sub, smul_add, smul_smul, hcA, hcB]
      dsimp only [S]
      module
    calc
      z - p = (1 / S) • (S • (z - p)) := by
        rw [smul_smul, one_div_mul_cancel hS.ne', one_smul]
      _ = (1 / S) • W := by rw [hmul]
  have hdistp : dist z p = ‖W‖ / S := by
    rw [dist_eq_norm, hpW, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hS)]
    ring
  have hw : S * ‖w‖ ≤ C * ‖W‖ := by
    have h := hclose.trans (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hp) hC)
    rw [hdistp] at h
    have hnorm : dist z g = ‖w‖ := by simp [w, dist_eq_norm, norm_sub_rev]
    rw [hnorm, ← mul_div_assoc] at h
    have hh := (le_div_iff₀ hS).mp h
    nlinarith
  have ha := norm_increment_mul_le a w
  have hb := norm_increment_mul_le b w
  have hincrement : 2 * (A * B) * (Dg - D) ≤
      2 * ⟪W, w⟫_ℝ + S * ‖w‖ ^ 2 := by
    have haddA : a + w = g - x := by dsimp [a, w]; abel
    have haddB : b + w = g - y := by dsimp [b, w]; abel
    have hnorm : Dg - D = (‖a + w‖ - A) + (‖b + w‖ - B) := by
      simp [Dg, D, triangleExcess, dist_eq_norm, haddA, haddB,
        A, B, a, b, norm_sub_rev]
      ring
    have hinner : ⟪W, w⟫_ℝ = B * ⟪a, w⟫_ℝ + A * ⟪b, w⟫_ℝ := by
      simp [W, inner_add_left, real_inner_smul_left]
    rw [hnorm, hinner]
    change 2 * A * (‖a + w‖ - A) ≤ _ at ha
    change 2 * B * (‖b + w‖ - B) ≤ _ at hb
    have ha' := mul_le_mul_of_nonneg_left ha hB.le
    have hb' := mul_le_mul_of_nonneg_left hb hA.le
    dsimp only [S]
    nlinarith only [ha', hb']
  have hquad : 2 * S * ‖W‖ * ‖w‖ + S ^ 2 * ‖w‖ ^ 2 ≤
      (2 * C + C ^ 2) * ‖W‖ ^ 2 := by
    have hlinear := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * ‖W‖ by positivity)
    have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ S * ‖w‖) hw 2
    nlinarith only [hlinear, hsquare]
  have hbound : 2 * (A * B) * S * (Dg - D) ≤
      (2 * C + C ^ 2) * ‖W‖ ^ 2 := by
    have hinner := real_inner_le_norm W w
    have hh := mul_le_mul_of_nonneg_left hincrement hS.le
    have hi := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 2 * S by positivity)
    nlinarith only [hh, hi, hquad]
  have hfactor : 0 ≤ (2 * C + C ^ 2) * (A * B) := by positivity
  have hsq : S ^ 2 - L ^ 2 ≤ 2 * S * D := by
    rw [hDdef]
    nlinarith only [sq_nonneg (S - L)]
  have hbound' : (2 * C + C ^ 2) * ‖W‖ ^ 2 ≤
      (2 * (A * B) * S) * ((2 * C + C ^ 2) * D) := by
    rw [hW]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hfactor]
  have hfinal := hbound.trans hbound'
  have hpositive : 0 < 2 * (A * B) * S := by positivity
  have hcancel := le_of_mul_le_mul_left hfinal hpositive
  change Dg ≤ (1 + C) ^ 2 * D
  nlinarith only [hcancel]

end Boltzmann.HardSphere.BFK
