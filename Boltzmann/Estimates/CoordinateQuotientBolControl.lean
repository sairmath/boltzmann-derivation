module

public import Boltzmann.Kinetic.BolNorm
public import Boltzmann.Estimates.ParameterizedSpatialDerivative

/-!
# Exact coordinate-quotient normalization of the actual increment norm

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the actual spatial increment and the derivative step following
the local comparison (A.10). This module is a static normalization bridge,
not a derivative convergence or gradient Bol-norm theorem.

The ordinary norm uses its original closed unit cells and every velocity.
Its extended nonnegative homogeneity is proved through the exact supremum
and lattice sum, allowing infinite values. The actual coordinate quotient
uses the existing positive radius 1/(n+1) and the genuine unit Euclidean
coordinate vector. Its shift has exactly that radius and is at most one.
The finite positive real scale is normalized before the final multiplication
by the arbitrary extended bound. No cancellation of an infinite value is
used, and no norm finiteness, measurability, differentiability, cover, or
quotient bound is inserted as an additional premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

/-- Exact extended homogeneity of the literal ordinary Bol norm, including
zero scalars, infinite scalars and infinite local or total norms. -/
theorem bolNorm_const_mul {d : ℕ} (beta : ℝ) (a : ℝ≥0∞)
    (f : PhasePoint d → ℝ≥0∞) :
    bolNorm beta (fun z ↦ a * f z) = a * bolNorm beta f := by
  have hlocal (k : Fin d → ℤ) :
      bolLocalSup beta (fun z ↦ a * f z) k = a * bolLocalSup beta f k := by
    unfold bolLocalSup bolIntegrand
    rw [ENNReal.mul_iSup]
    apply iSup_congr
    intro z
    exact mul_left_comm _ _ _
  unfold bolNorm
  simp_rw [hlocal]
  exact ENNReal.tsum_mul_left

/-- A genuine small-shift ordinary increment estimate controls EVERY actual
coordinate difference quotient with the same extended constant. The exact
finite positive radius is canceled, not the possibly infinite bound. -/
theorem bolNorm_spatialCoordinateDifferenceQuotient_le_of_smallShift_bound
    {d : ℕ} {beta : ℝ} {B : ℝ≥0∞} (F : PhasePoint d → ℝ)
    (hincrement : ∀ h : Position d, ‖h‖ ≤ 1 →
      bolNorm beta (fun z : PhasePoint d ↦
        ENNReal.ofReal |F (z.1 + h, z.2) - F z|) ≤ ENNReal.ofReal ‖h‖ * B)
    (i : Fin d) (n : ℕ) :
    bolNorm beta (fun z : PhasePoint d ↦
      ENNReal.ofReal |spatialCoordinateDifferenceQuotient F i n z|) ≤ B := by
  let r : ℝ := ((n : ℝ) + 1)⁻¹
  let h : Position d := r • EuclideanSpace.single i 1
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrone : r ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hnorm : ‖h‖ = r := by
    simp [h, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hh : ‖h‖ ≤ 1 := hnorm.trans_le hrone
  have hinv : 0 ≤ r⁻¹ := (inv_pos.mpr hr).le
  have hbound := hincrement h hh
  rw [hnorm] at hbound
  change bolNorm beta (fun z : PhasePoint d ↦
    ENNReal.ofReal |r⁻¹ * (F (z.1 + h, z.2) - F z)|) ≤ B
  simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hr), ENNReal.ofReal_mul hinv]
  rw [bolNorm_const_mul]
  calc
    _ ≤ ENNReal.ofReal r⁻¹ * (ENNReal.ofReal r * B) := mul_le_mul' le_rfl hbound
    _ = B := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hinv,
        inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul]

end

end Boltzmann.Estimates
