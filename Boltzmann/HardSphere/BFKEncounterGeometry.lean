module

public import Boltzmann.HardSphere.BFKNondegeneracy
public import Boltzmann.HardSphere.BFKTriangleExcess

/-!
# Geometric comparison points for consecutive complete collision blocks

This module combines Lemmas 1 and 3 of `latex/BFK.tex`.  The selected pair
maximizes the actual distance to a collision cylinder.  The comparison point
lies strictly inside every selected cylinder, which supplies the strictness
needed in the final counting argument even when the metric projection is on
the boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere.BFK

open Metric
open scoped NNReal

/-- Each hard-sphere collision cylinder is convex in Euclidean configuration
space. -/
theorem convex_cylinder {N d : ℕ} (i j : Fin N) :
    Convex ℝ (cylinder (d := d) i j) := by
  intro x hx y hy a b ha hb hab
  change ‖(a • x + b • y) i - (a • x + b • y) j‖ ≤ 1
  have he : (a • x + b • y) i - (a • x + b • y) j =
      a • (x i - x j) + b • (y i - y j) := by
    simp only [PiLp.add_apply, PiLp.smul_apply]
    module
  rw [he]
  have hh := norm_add_le (a • (x i - x j)) (b • (y i - y j))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb] at hh
  have hx' : ‖x i - x j‖ ≤ 1 := hx
  have hy' : ‖y i - y j‖ ≤ 1 := hy
  nlinarith [mul_le_mul_of_nonneg_left hx' ha,
    mul_le_mul_of_nonneg_left hy' hb]

/-- A positive finite maximum is attained by an actual selected particle
pair, with its unordered graph incidence retained. -/
theorem exists_pair_infDist_eq_max {N d : ℕ} (G : SimpleGraph (Fin N))
    (z : Configuration N d) (hpositive : 0 < maxCylinderDistance G z) :
    ∃ i j, G.Adj i j ∧ infDist z (cylinder i j) =
      (maxCylinderDistance G z : ℝ) := by
  classical
  have hN : Nonempty (Fin N × Fin N) := by
    by_contra h
    have : IsEmpty (Fin N × Fin N) := not_nonempty_iff.mp h
    have : maxCylinderDistance G z = 0 := by simp [maxCylinderDistance]
    rw [this] at hpositive
    exact (lt_irrefl _ hpositive)
  let := hN
  obtain ⟨⟨i, j⟩, _, heq⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin N × Fin N)) Finset.univ_nonempty
    (fun ij => if G.Adj ij.1 ij.2 then infNndist z (cylinder ij.1 ij.2) else 0)
  change maxCylinderDistance G z =
    (if G.Adj i j then infNndist z (cylinder i j) else 0) at heq
  by_cases hij : G.Adj i j
  · rw [ite_eq_left hij] at heq
    refine ⟨i, j, hij, ?_⟩
    exact congrArg (fun r : ℝ≥0 => (r : ℝ)) heq.symm
  · rw [ite_eq_right hij] at heq
    exact ((ne_of_gt hpositive) heq).elim

/-- The comparison-point construction for the last step of the BFK proof.
The same selected pair and the same strict-interior point work for every two
encounters with that cylinder.  The coefficient depends only on `N`. -/
theorem exists_strict_comparison_point {N d : ℕ}
    (G : SimpleGraph (Fin N)) (z : Configuration N d)
    (hpositive : 0 < maxCylinderDistance G z) :
    ∃ (i j : Fin N) (g : Configuration N d),
      G.Adj i j ∧ g ∈ cylinderIntersection G ∧
      (∀ k l, G.Adj k l → ‖g k - g l‖ < 1) ∧
      ∀ x ∈ cylinder i j, ∀ y ∈ cylinder i j,
        triangleExcess x y g ≤ (1 + 4 * (N : ℝ) * Real.sqrt N) ^ 2 *
          triangleExcess x y z := by
  obtain ⟨i, j, hij, hmax⟩ := exists_pair_infDist_eq_max G z hpositive
  have hpos : 0 < (maxCylinderDistance G z : ℝ) := by exact_mod_cast hpositive
  obtain ⟨g, hg, hstrict, hdist⟩ := exists_strict_cylinderIntersection_dist_le_sqrt G z hpos
    (fun k l hkl => infDist_cylinder_le_max G z k l hkl)
  refine ⟨i, j, g, hij, hg, hstrict, ?_⟩
  intro x hx y hy
  apply triangleExcess_le_mul_of_dist_le_infDist x y z g (by positivity)
  have hsegment : segment ℝ x y ⊆ cylinder i j := (convex_cylinder i j).segment_subset hx hy
  have hdist' := infDist_le_infDist_of_subset (x := z) hsegment
    (show (segment ℝ x y).Nonempty from ⟨x, left_mem_segment ℝ x y⟩)
  calc
    dist z g ≤ 4 * (N : ℝ) * Real.sqrt N * (maxCylinderDistance G z : ℝ) := hdist
    _ = 4 * (N : ℝ) * Real.sqrt N * infDist z (cylinder i j) := by rw [hmax]
    _ ≤ 4 * (N : ℝ) * Real.sqrt N * infDist z (segment ℝ x y) :=
      mul_le_mul_of_nonneg_left hdist' (by positivity)

end Boltzmann.HardSphere.BFK
