module

public import Boltzmann.HardSphere.CollisionPolarDyadicLinearBound
public import Boltzmann.HardSphere.DyadicLogDepth

/-!
# An exact logarithmic bound for the actual polar inverse integral

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the joint angular-volume step following (9.28),
complete printed pages 78--79.

Choose a genuine finite dyadic depth reaching the unchanged real width
rho, using the already proved exact logarithmic depth bound. Compress
the native finite cap-and-shell sum and use only ENNReal monotonicity.
Neither V nor C is canceled or assumed finite, so zero and infinity
remain covered. The native collision-sphere integral is then bounded
by this same explicit expression.

This proves a finite-selection logarithmic estimate, not a source-cut
identity, a distributional Delta estimate or closure of Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.CollisionPolarLogBound

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Some actual finite cap-and-shell expression is bounded by the exact
logarithmic cost of reaching the original real width. -/
theorem exists_finite_dyadic_bound_le_log
    {d : ℕ} (hd : 2 ≤ d) (V C : ℝ≥0∞)
    {rho : ℝ} (hrho : 0 < rho) (hrhoOne : rho ≤ 1) :
    let q : ℕ → ℝ := fun k => ((2 : ℝ) ^ k)⁻¹
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    ∃ N : ℕ,
      V * ((d : ℝ≥0∞) * ENNReal.ofReal 2 * ENNReal.ofReal (2 * q N) ^ (d - 1)) +
        ∑ k ∈ Finset.range N,
          (C * (ENNReal.ofReal (q (k + 1)))⁻¹) *
            ((d : ℝ≥0∞) * ENNReal.ofReal 2 * ENNReal.ofReal (2 * q k) ^ (d - 1)) ≤
        D * (V * ENNReal.ofReal rho + (2 : ℝ≥0∞) *
          ENNReal.ofReal (1 + Real.log (rho⁻¹) / Real.log 2) * C) := by
  obtain ⟨N, width, count⟩ := DyadicLogDepth.exists_dyadic_depth_le_log hrho hrhoOne
  have widthENN : ENNReal.ofReal (((2 : ℝ) ^ N)⁻¹) ≤ ENNReal.ofReal rho :=
    ENNReal.ofReal_le_ofReal width
  have countENN : (N : ℝ≥0∞) ≤
      ENNReal.ofReal (1 + Real.log (rho⁻¹) / Real.log 2) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal count
  refine ⟨N, (CollisionPolarDyadicLinearBound.finite_dyadic_bound_le_linear
    hd V C N).trans ?_⟩
  exact mul_le_mul_right
    (add_le_add (mul_le_mul_right widthENN V)
      (mul_le_mul_left (mul_le_mul_right countENN (2 : ℝ≥0∞)) C)) _

/-- The actual collision-sphere inverse-angle integral obeys the same
explicit logarithmic bound, including all ENNReal boundary values. -/
theorem lintegral_min_inv_perpendicular_le_log
    {d : ℕ} (hd : 2 ≤ d) (axis : CollisionNormal d)
    (V C : ℝ≥0∞) {rho : ℝ} (hrho : 0 < rho) (hrhoOne : rho ≤ 1) :
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    let s : CollisionNormal d → ℝ := fun omega =>
      ‖(omega : Velocity d) -
        ⟪(omega : Velocity d), (axis : Velocity d)⟫_ℝ • (axis : Velocity d)‖
    (∫⁻ omega, min V (C * (ENNReal.ofReal (s omega))⁻¹)
      ∂collisionSphereMeasure d) ≤
      D * (V * ENNReal.ofReal rho + (2 : ℝ≥0∞) *
        ENNReal.ofReal (1 + Real.log (rho⁻¹) / Real.log 2) * C) := by
  obtain ⟨N, bound⟩ := exists_finite_dyadic_bound_le_log hd V C hrho hrhoOne
  have positive_dimension : 0 < d := by omega
  exact (CollisionPolarDyadicSlices.lintegral_min_inv_perpendicular_le_finite_dyadic
    positive_dimension axis V C N).trans bound

end

end Boltzmann.HardSphere.CollisionPolarLogBound
