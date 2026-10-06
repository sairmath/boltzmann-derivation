module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# The BFK supporting-reflection length estimate

This file proves the non-strict assertion of Lemma 2 of `latex/BFK.tex`
by discrete integration by parts. The normal at each intermediate vertex
points out of a convex obstacle, and the comparison point lies in its
supporting half-space. No dimension or finite-dimensionality assumption is
needed for this part of the argument.

The source's unconditional strict assertion is not used: one reflection at
the comparison point gives equality. Strictness requires a positive radial
jump, for example strict incoming incidence and strict supporting separation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The outward specular reflection formula has nonnegative radial jump
relative to every point on the inward side of its supporting plane. -/
theorem specularReflection_radialJump_nonneg
    (p g incoming outgoing normal : E)
    (incoming_nonpos : ⟪incoming, normal⟫_ℝ ≤ 0)
    (support : ⟪g - p, normal⟫_ℝ ≤ 0)
    (reflection : outgoing = incoming -
      (2 * ⟪incoming, normal⟫_ℝ) • normal) :
    0 ≤ ⟪p - g, outgoing - incoming⟫_ℝ := by
  have hs : 0 ≤ ⟪p - g, normal⟫_ℝ := by
    have he : ⟪g - p, normal⟫_ℝ = -⟪p - g, normal⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  rw [reflection]
  have he : incoming - (2 * ⟪incoming, normal⟫_ℝ) • normal - incoming =
      -(2 * ⟪incoming, normal⟫_ℝ) • normal := by module
  rw [he, real_inner_smul_right]
  exact mul_nonneg (by linarith) hs

/-- Strict incoming incidence and strict separation from the supporting
plane make the radial jump strictly positive. -/
theorem specularReflection_radialJump_pos
    (p g incoming outgoing normal : E)
    (incoming_neg : ⟪incoming, normal⟫_ℝ < 0)
    (support : ⟪g - p, normal⟫_ℝ < 0)
    (reflection : outgoing = incoming -
      (2 * ⟪incoming, normal⟫_ℝ) • normal) :
    0 < ⟪p - g, outgoing - incoming⟫_ℝ := by
  have hs : 0 < ⟪p - g, normal⟫_ℝ := by
    have he : ⟪g - p, normal⟫_ℝ = -⟪p - g, normal⟫_ℝ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  rw [reflection]
  have he : incoming - (2 * ⟪incoming, normal⟫_ℝ) • normal - incoming =
      -(2 * ⟪incoming, normal⟫_ℝ) • normal := by module
  rw [he, real_inner_smul_right]
  exact mul_pos (by linarith) hs

private theorem affine_step_radial_identity
    (x y g v : E) (length : ℝ) (unit : ‖v‖ = 1)
    (step : y = x + length • v) :
    length = ⟪y - g, v⟫_ℝ - ⟪x - g, v⟫_ℝ := by
  rw [step]
  have he : x + length • v - g = (x - g) + length • v := by module
  rw [he, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unit]
  ring

/-- Exact discrete integration by parts for a finite unit-speed polygonal
path. The sum on the right records its radial jumps at all internal vertices.
There are `n + 1` edges and `n` internal vertices. -/
theorem polygonalPath_length_radial_identity
    (n : ℕ) (x velocity : ℕ → E) (length : ℕ → ℝ) (g : E)
    (unit : ∀ i ≤ n, ‖velocity i‖ = 1)
    (step : ∀ i ≤ n, x (i + 1) = x i + length i • velocity i) :
    ∑ i ∈ Finset.range (n + 1), length i =
      ⟪x (n + 1) - g, velocity n⟫_ℝ - ⟪x 0 - g, velocity 0⟫_ℝ -
        ∑ i ∈ Finset.range n,
          ⟪x (i + 1) - g, velocity (i + 1) - velocity i⟫_ℝ := by
  induction n with
  | zero =>
      simpa using affine_step_radial_identity (x 0) (x 1) g (velocity 0)
        (length 0) (unit 0 (by omega)) (step 0 (by omega))
  | succ n ih =>
      have hi := ih (fun i h => unit i (by omega)) (fun i h => step i (by omega))
      have he := affine_step_radial_identity (x (n + 1)) (x (n + 1 + 1)) g
        (velocity (n + 1)) (length (n + 1)) (unit (n + 1) (by omega))
        (step (n + 1) (by omega))
      rw [Finset.sum_range_succ, hi, Finset.sum_range_succ, inner_sub_right]
      linarith

private theorem edge_distance_eq_length
    (x y v : E) (length : ℝ) (unit : ‖v‖ = 1)
    (nonneg : 0 ≤ length) (step : y = x + length • v) :
    dist x y = length := by
  rw [dist_comm, dist_eq_norm, step, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg nonneg, unit, mul_one]

/-- The radial jumps account quantitatively for the length deficit. This is
the endpoint Cauchy--Schwarz estimate applied to the exact telescoping identity;
no sign assumption on the jumps is needed. -/
theorem polygonalPath_length_add_radialJumps_le
    (n : ℕ) (x velocity : ℕ → E) (length : ℕ → ℝ) (g : E)
    (unit : ∀ i ≤ n, ‖velocity i‖ = 1)
    (nonneg : ∀ i ≤ n, 0 ≤ length i)
    (step : ∀ i ≤ n, x (i + 1) = x i + length i • velocity i) :
    (∑ i ∈ Finset.range (n + 1), dist (x i) (x (i + 1))) +
      (∑ i ∈ Finset.range n,
        ⟪x (i + 1) - g, velocity (i + 1) - velocity i⟫_ℝ) ≤
      dist (x 0) g + dist g (x (n + 1)) := by
  have he := polygonalPath_length_radial_identity n x velocity length g unit step
  have hlast := real_inner_le_norm (x (n + 1) - g) (velocity n)
  have hfirst := real_inner_le_norm (g - x 0) (velocity 0)
  rw [unit n (by omega), mul_one] at hlast
  rw [unit 0 (by omega), mul_one, ← neg_sub (x 0) g, inner_neg_left,
    norm_neg] at hfirst
  have hd : (∑ i ∈ Finset.range (n + 1), dist (x i) (x (i + 1))) =
      ∑ i ∈ Finset.range (n + 1), length i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n := by simpa using Finset.mem_range.mp hi
    exact edge_distance_eq_length (x i) (x (i + 1)) (velocity i) (length i)
      (unit i hi') (nonneg i hi') (step i hi')
  rw [hd, dist_eq_norm, dist_eq_norm, norm_sub_rev g (x (n + 1))]
  linarith

/-- Lemma 2's non-strict length estimate for an actual finite specular path.
Each internal vertex has its own outward normal. The comparison point is in
every corresponding inward supporting half-space; hence a point in the
common intersection of the reflecting convex obstacles satisfies `support`.
The conclusion is the sum of actual edge distances, not a separately supplied
length bound. Degenerate zero-length edges are permitted. -/
theorem finite_specular_path_length_le
    (n : ℕ) (x velocity normal : ℕ → E) (length : ℕ → ℝ) (g : E)
    (unit : ∀ i ≤ n, ‖velocity i‖ = 1)
    (nonneg : ∀ i ≤ n, 0 ≤ length i)
    (step : ∀ i ≤ n, x (i + 1) = x i + length i • velocity i)
    (incoming : ∀ i < n, ⟪velocity i, normal i⟫_ℝ ≤ 0)
    (support : ∀ i < n, ⟪g - x (i + 1), normal i⟫_ℝ ≤ 0)
    (reflection : ∀ i < n, velocity (i + 1) = velocity i -
      (2 * ⟪velocity i, normal i⟫_ℝ) • normal i) :
    ∑ i ∈ Finset.range (n + 1), dist (x i) (x (i + 1)) ≤
      dist (x 0) g + dist g (x (n + 1)) := by
  have he := polygonalPath_length_add_radialJumps_le n x velocity length g unit nonneg step
  have hj : 0 ≤ ∑ i ∈ Finset.range n,
      ⟪x (i + 1) - g, velocity (i + 1) - velocity i⟫_ℝ := by
    apply Finset.sum_nonneg
    intro i hi
    exact specularReflection_radialJump_nonneg (x (i + 1)) g (velocity i)
      (velocity (i + 1)) (normal i) (incoming i (Finset.mem_range.mp hi))
      (support i (Finset.mem_range.mp hi)) (reflection i (Finset.mem_range.mp hi))
  linarith

/-- The length estimate is strict if one internal reflection is strictly
incoming and the comparison point is strictly behind its supporting plane.
Both strict hypotheses are explicit; the mere existence of a reflection is
not sufficient. -/
theorem finite_specular_path_length_lt_of_strict_support
    (n : ℕ) (x velocity normal : ℕ → E) (length : ℕ → ℝ) (g : E)
    (unit : ∀ i ≤ n, ‖velocity i‖ = 1)
    (nonneg : ∀ i ≤ n, 0 ≤ length i)
    (step : ∀ i ≤ n, x (i + 1) = x i + length i • velocity i)
    (incoming : ∀ i < n, ⟪velocity i, normal i⟫_ℝ ≤ 0)
    (support : ∀ i < n, ⟪g - x (i + 1), normal i⟫_ℝ ≤ 0)
    (reflection : ∀ i < n, velocity (i + 1) = velocity i -
      (2 * ⟪velocity i, normal i⟫_ℝ) • normal i)
    (strict : ∃ i < n, ⟪velocity i, normal i⟫_ℝ < 0 ∧
      ⟪g - x (i + 1), normal i⟫_ℝ < 0) :
    ∑ i ∈ Finset.range (n + 1), dist (x i) (x (i + 1)) <
      dist (x 0) g + dist g (x (n + 1)) := by
  have he := polygonalPath_length_add_radialJumps_le n x velocity length g unit nonneg step
  have hj : 0 < ∑ i ∈ Finset.range n,
      ⟪x (i + 1) - g, velocity (i + 1) - velocity i⟫_ℝ := by
    apply Finset.sum_pos'
    · intro i hi
      exact specularReflection_radialJump_nonneg (x (i + 1)) g (velocity i)
        (velocity (i + 1)) (normal i) (incoming i (Finset.mem_range.mp hi))
        (support i (Finset.mem_range.mp hi)) (reflection i (Finset.mem_range.mp hi))
    · obtain ⟨i, hi, hin, hs⟩ := strict
      exact ⟨i, Finset.mem_range.mpr hi,
        specularReflection_radialJump_pos (x (i + 1)) g (velocity i)
          (velocity (i + 1)) (normal i) hin hs (reflection i hi)⟩
  linarith

/-- Obstacle-carrier form of the BFK length bound. A common-intersection point
is passed through each actual obstacle's supporting-plane law. Convexity is
used geometrically to obtain that law, and need not be assumed a second time
after it has been supplied. -/
theorem finite_specular_path_length_le_of_common_intersection
    (n : ℕ) (x velocity normal : ℕ → E) (length : ℕ → ℝ)
    (obstacle : ℕ → Set E) (g : E)
    (unit : ∀ i ≤ n, ‖velocity i‖ = 1)
    (nonneg : ∀ i ≤ n, 0 ≤ length i)
    (step : ∀ i ≤ n, x (i + 1) = x i + length i • velocity i)
    (incoming : ∀ i < n, ⟪velocity i, normal i⟫_ℝ ≤ 0)
    (supportingPlane : ∀ i < n, ∀ z ∈ obstacle i,
      ⟪z - x (i + 1), normal i⟫_ℝ ≤ 0)
    (reflection : ∀ i < n, velocity (i + 1) = velocity i -
      (2 * ⟪velocity i, normal i⟫_ℝ) • normal i)
    (commonIntersection : ∀ i < n, g ∈ obstacle i) :
    ∑ i ∈ Finset.range (n + 1), dist (x i) (x (i + 1)) ≤
      dist (x 0) g + dist g (x (n + 1)) := by
  apply finite_specular_path_length_le n x velocity normal length g unit nonneg step incoming
  · intro i hi
    exact supportingPlane i hi g (commonIntersection i hi)
  · exact reflection

/-- A genuine nontrivial specular reflection can have equality in Lemma 2.
Take the outward normal `u`, comparison/reflection point `p`, and both path
endpoints `p + u`. Both edge lengths are one, the incoming velocity is `-u`,
and the outgoing velocity is `u`. Thus the source's unconditional strict
sentence fails even for a strictly incoming collision. -/
theorem one_reflection_at_comparison_point_has_equality
    (p u : E) (unit : ‖u‖ = 1) :
    ⟪-u, u⟫_ℝ < 0 ∧
      u = -u - (2 * ⟪-u, u⟫_ℝ) • u ∧
      (p + u) + (1 : ℝ) • (-u) = p ∧
      p + (1 : ℝ) • u = p + u ∧
      dist (p + u) p = 1 ∧ dist p (p + u) = 1 ∧
      ¬(dist (p + u) p + dist p (p + u) <
        dist (p + u) p + dist p (p + u)) := by
  have hi : ⟪-u, u⟫_ℝ = -1 := by
    rw [inner_neg_left, real_inner_self_eq_norm_sq, unit]
    norm_num
  have hd : dist (p + u) p = 1 := by
    simpa [dist_eq_norm] using unit
  refine ⟨by rw [hi]; norm_num, ?_, ?_, by simp, hd, ?_, lt_irrefl _⟩
  · rw [hi]
    module
  · simp
  · rwa [dist_comm]

end Boltzmann.HardSphere
