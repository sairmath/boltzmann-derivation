module

public import Boltzmann.Basic.PhaseSpace

/-!
# Exact residence time of a real affine phase difference

Locked arXiv:2408.07818v3,
Proposition 9.3(1), printed pages 78--79, the large relative-velocity
case following (9.28).

Projecting the original affine vector x + t*v onto its nonzero velocity
places every residence time in a fixed interval centered at
-inner(v,x)/norm(v)^2, with radius r/norm(v). Its native real volume is
exactly ofReal(2*r/norm(v)), so the residence set has that upper bound.
The original norm, real radius, sign of time and coefficient two are kept.

The statements allow every real radius. If the radius is negative, the
residence set and the displayed interval are empty and ofReal totalizes
the bound to zero. No positive physical dimension, supplied covering
interval, layer width, source measure, integrability, collision indicator,
or full Proposition 9.3 conclusion is assumed or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AffineTimeResidence

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

/-- Cauchy--Schwarz gives the exact fixed interval containing the affine
residence set. The center depends only on the original x and v, not t. -/
theorem residence_subset_Icc
    {d : ℕ} (x : Position d) (v : Velocity d) (velocity_nonzero : v ≠ 0)
    (r : ℝ) :
    {time : ℝ | ‖x + time • v‖ ≤ r} ⊆
      Set.Icc (-⟪v, x⟫_ℝ / ‖v‖ ^ 2 - r / ‖v‖)
        (-⟪v, x⟫_ℝ / ‖v‖ ^ 2 + r / ‖v‖) := by
  intro time residence
  have speed_pos : 0 < ‖v‖ := norm_pos_iff.mpr velocity_nonzero
  have square_pos : 0 < ‖v‖ ^ 2 := pow_pos speed_pos 2
  have projection_identity :
      time - (-⟪v, x⟫_ℝ / ‖v‖ ^ 2) = ⟪v, x + time • v⟫_ℝ / ‖v‖ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      add_div, mul_div_cancel_right₀ _ square_pos.ne']
    ring
  have projection_bound : |⟪v, x + time • v⟫_ℝ| ≤ ‖v‖ * r :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left residence (norm_nonneg v))
  have centered : |time - (-⟪v, x⟫_ℝ / ‖v‖ ^ 2)| ≤ r / ‖v‖ := by
    calc
      _ = |⟪v, x + time • v⟫_ℝ| / ‖v‖ ^ 2 := by
        rw [projection_identity, abs_div, abs_of_pos square_pos]
      _ ≤ (‖v‖ * r) / ‖v‖ ^ 2 :=
        div_le_div_of_nonneg_right projection_bound square_pos.le
      _ = r / ‖v‖ := by
        simpa only [pow_two] using (mul_div_mul_left r ‖v‖ speed_pos.ne')
  obtain ⟨lower, upper⟩ := abs_le.mp centered
  exact ⟨by linarith, by linarith⟩

/-- Measurability and the native one-dimensional time-volume bound,
with the exact coefficient two and no replacement velocity scale. -/
theorem residence_measurable_volume
    {d : ℕ} (x : Position d) (v : Velocity d) (velocity_nonzero : v ≠ 0)
    (r : ℝ) :
    MeasurableSet {time : ℝ | ‖x + time • v‖ ≤ r} ∧
      volume {time : ℝ | ‖x + time • v‖ ≤ r} ≤
        ENNReal.ofReal (2 * r / ‖v‖) := by
  have norm_continuous : Continuous (fun time : ℝ => ‖x + time • v‖) :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  refine ⟨(isClosed_le norm_continuous continuous_const).measurableSet, ?_⟩
  calc
    _ ≤ volume (Set.Icc (-⟪v, x⟫_ℝ / ‖v‖ ^ 2 - r / ‖v‖)
        (-⟪v, x⟫_ℝ / ‖v‖ ^ 2 + r / ‖v‖)) :=
      measure_mono (residence_subset_Icc x v velocity_nonzero r)
    _ = ENNReal.ofReal (2 * r / ‖v‖) := by
      rw [Real.volume_Icc]
      congr 1
      ring

end

end Boltzmann.Molecule.AffineTimeResidence
