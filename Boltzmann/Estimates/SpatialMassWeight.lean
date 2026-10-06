module

public import Boltzmann.Basic.PhaseSpace
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Integrable spatial mass-localization weights

This module provides an implementation localization device for future
weighted mass estimates in the infinite spatial domain of the Boltzmann
equation (1.13). Source context: Definition 1.4 and Theorem 1, printed
pages 5--7, and the complete Proposition A.1 proof, printed pages 188--189
of the locked arXiv:2408.07818v3 paper. This auxiliary weight is not
identified with the source Bol norm and no mass propagation is claimed.

The weight is the literal real function
  w_a(x) = (1 + norm(a * x)) ^ (-(d + 1)).
For a > 0 it is integrable against the existing spatial volume measure.
It lies between zero and one, tends pointwise to one as a tends to zero,
and obeys an exact exponential translation bound for every a >= 0.
The latter follows from the triangle/product inequality and log(1+t) <= t;
there is no assumed translation estimate, decay coefficient, or mass bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Kinetic

open MeasureTheory Filter
open scoped Topology

/-- A real spatial localization weight, defined for every real scale a. -/
def spatialMassWeight {d : ℕ} (a : ℝ) (x : Boltzmann.Position d) : ℝ :=
  (1 + ‖a • x‖) ^ (-((d : ℝ) + 1))

/-- The localization weight is nonnegative at every scale and position. -/
theorem spatialMassWeight_nonneg {d : ℕ} (a : ℝ) (x : Boltzmann.Position d) :
    0 ≤ spatialMassWeight a x :=
  Real.rpow_nonneg (by positivity) _

/-- The localization weight never exceeds one, including scale zero. -/
theorem spatialMassWeight_le_one {d : ℕ} (a : ℝ) (x : Boltzmann.Position d) :
    spatialMassWeight a x ≤ 1 := by
  have bound := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 1 by norm_num)
    (show (1 : ℝ) ≤ 1 + ‖a • x‖ from le_add_of_nonneg_right (norm_nonneg _))
    (show -((d : ℝ) + 1) ≤ 0 from neg_nonpos.mpr (by positivity))
  simpa only [spatialMassWeight, Real.one_rpow] using bound

/-- Positive scales give genuine spatial integrability; the decay exponent
is the actual dimension plus one, not a separate integrability premise. -/
theorem integrable_spatialMassWeight {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (spatialMassWeight (d := d) a) volume := by
  have unscaled : Integrable
      (fun x : Boltzmann.Position d ↦ (1 + ‖x‖) ^ (-((d : ℝ) + 1))) volume := by
    apply integrable_one_add_norm
    simp only [Boltzmann.Position, finrank_euclideanSpace_fin]
    linarith
  exact unscaled.comp_smul (ne_of_gt ha)

/-- At every fixed position the real localization weights tend to one as
the scale tends to zero, with no spatial integrability assumption. -/
theorem tendsto_spatialMassWeight_zero {d : ℕ} (x : Boltzmann.Position d) :
    Tendsto (fun a : ℝ ↦ spatialMassWeight a x) (𝓝 0) (𝓝 1) := by
  have continuous : Continuous (fun a : ℝ ↦ spatialMassWeight a x) := by
    unfold spatialMassWeight
    apply Continuous.rpow_const (by fun_prop)
    intro a
    left
    positivity
  have limit : Tendsto (fun a : ℝ ↦ spatialMassWeight a x)
      (𝓝 0) (𝓝 (spatialMassWeight 0 x)) := continuous.continuousAt
  simpa [spatialMassWeight] using limit

/-- Exact translation control for every nonnegative scale. This is a
pointwise spatial estimate and does not assert any solution-mass bound. -/
theorem spatialMassWeight_add_le {d : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (x y : Boltzmann.Position d) :
    spatialMassWeight a (x + y) ≤ spatialMassWeight a x *
      Real.exp (((d : ℝ) + 1) * a * ‖y‖) := by
  have hx : 0 < 1 + ‖a • x‖ := by positivity
  have hxy : 0 < 1 + ‖a • (x + y)‖ := by positivity
  have hy : 0 < 1 + ‖a • y‖ := by positivity
  have triangle : ‖a • x‖ ≤ ‖a • (x + y)‖ + ‖a • y‖ := by
    simpa only [smul_add, add_sub_cancel_right] using
      norm_sub_le (a • (x + y)) (a • y)
  have product : 1 + ‖a • x‖ ≤
      (1 + ‖a • (x + y)‖) * (1 + ‖a • y‖) := by
    nlinarith [mul_nonneg (norm_nonneg (a • (x + y))) (norm_nonneg (a • y))]
  have logProduct := Real.log_le_log hx product
  rw [Real.log_mul (ne_of_gt hxy) (ne_of_gt hy)] at logProduct
  have logBound : Real.log (1 + ‖a • x‖) ≤
      Real.log (1 + ‖a • (x + y)‖) + ‖a • y‖ := by
    have logOne := Real.log_le_sub_one_of_pos hy
    linarith
  have scaled := mul_le_mul_of_nonneg_left logBound
    (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity)
  have normScale : ‖a • y‖ = a * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  rw [normScale] at scaled
  unfold spatialMassWeight
  rw [Real.rpow_def_of_pos hxy, Real.rpow_def_of_pos hx, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

end Boltzmann.Kinetic

end
