module

public import Boltzmann.HardSphere.NativeSphereSlopeCoordinates
public import Boltzmann.HardSphere.NativeSphereHeightSubstitution

/-!
# Exact native sphere height law



Locked arXiv:2408.07818v3, P9.3(2) Case2, printed81, (9.39)--(9.40).
The proved native slope integral and proved scalar Jacobian compose into
the actual sphere-height integral, with density (1-a^2)^((d-3)/2).
The intrinsic perpendicular sphere is not probability-normalized, and
dimension two keeps its native two-point sphere and exponent -1/2.

The complete arbitrary measurable sphere test is retained, including
infinite integrals. The explicit geometric chart is proved on (-1,1).
Its total extension outside that interval has no measure contribution.
This is a whole-sphere measure identity, not evaluation of an almost-
everywhere conditional identity at a prescribed height, nor a physical
collision-source or Dirac-as-function identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeSphereExactHeightLaw

open MeasureTheory Set NativeSphereSlopeCoordinates
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Total sphere-valued height chart. Its literal geometric formula is
proved on the open height interval; only that interval is integrated. -/
def heightChart {d : ℕ} (n : CollisionNormal d) (a : ℝ)
    (theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1) :
    CollisionNormal d :=
  slopeChart n (a / Real.sqrt (1 - a ^ 2)) theta

/-- The actual height component and intrinsic perpendicular radius,
without replacing the sphere or its native normalization. -/
theorem heightChart_coe {d : ℕ} (n : CollisionNormal d) {a : ℝ}
    (ha : a ∈ Set.Ioo (-1) 1)
    (theta : Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1) :
    (heightChart n a theta : Velocity d) = a • (n : Velocity d) +
      Real.sqrt (1 - a ^ 2) • (((theta :
        (Submodule.span ℝ {(n : Velocity d)})ᗮ)) : Velocity d) := by
  have positive : 0 < 1 - a ^ 2 := by
    have bound := mul_self_lt_mul_self (abs_nonneg a) (abs_lt.mpr ha)
    nlinarith [sq_abs a]
  let b := Real.sqrt (1 - a ^ 2)
  have hb : 0 < b := Real.sqrt_pos.mpr positive
  have square : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt positive.le
  have scaled : 1 + (a / b) ^ 2 = (b⁻¹) ^ 2 := by
    field_simp
    nlinarith [square]
  have root : Real.sqrt (1 + (a / b) ^ 2) = b⁻¹ := by
    rw [scaled, Real.sqrt_sq (inv_nonneg.mpr hb.le)]
  change (Real.sqrt (1 + (a / b) ^ 2))⁻¹ •
    ((a / b) • (n : Velocity d) + (((theta :
      (Submodule.span ℝ {(n : Velocity d)})ᗮ)) : Velocity d)) =
    a • (n : Velocity d) + b • (((theta :
      (Submodule.span ℝ {(n : Velocity d)})ᗮ)) : Velocity d)
  rw [root, inv_inv, smul_add, smul_smul]
  have cancel : b * (a / b) = a := by field_simp
  rw [cancel]

private theorem inverse_height_slope (u : ℝ) :
    (u / Real.sqrt (1 + u ^ 2)) /
      Real.sqrt (1 - (u / Real.sqrt (1 + u ^ 2)) ^ 2) = u := by
  let e : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univUnitBall
  have inverse := e.left_inv (show u ∈ e.source from Set.mem_univ u)
  simpa only [e, OpenPartialHomeomorph.univUnitBall_apply,
    OpenPartialHomeomorph.univUnitBall_symm_apply, Real.norm_eq_abs,
    sq_abs, smul_eq_mul, div_eq_mul_inv, mul_comm] using inverse

/-- Exact native sphere disintegration in height and intrinsic angle.
The SAME measurable test may have infinite integral. The measure law is
derived from the actual native cone and real Jacobian, not assumed. -/
theorem lintegral_sphere_eq_height
    {d : ℕ} (hd : 2 ≤ d) (n : CollisionNormal d)
    {H : CollisionNormal d → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ omega, H omega ∂collisionSphereMeasure d) =
      ∫⁻ a : ℝ in Set.Ioo (-1) 1,
        ∫⁻ theta : Metric.sphere
            (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1,
          ENNReal.ofReal ((1 - a ^ 2) ^ (((d : ℝ) - 3) / 2)) *
            H (heightChart n a theta)
          ∂((volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere) := by
  let S := Metric.sphere (0 : (Submodule.span ℝ {(n : Velocity d)})ᗮ) 1
  let sigma : Measure S :=
    (volume : Measure (Submodule.span ℝ {(n : Velocity d)})ᗮ).toSphere
  let J : ℝ → ℝ≥0∞ := fun a => ∫⁻ theta : S, H (heightChart n a theta) ∂sigma
  have chart (u : ℝ) (theta : S) :
      heightChart n (u / Real.sqrt (1 + u ^ 2)) theta = slopeChart n u theta := by
    unfold heightChart
    rw [inverse_height_slope]
  calc
    _ = ∫⁻ u : ℝ, ∫⁻ theta : S,
        ENNReal.ofReal ((1 + u ^ 2) ^ (-((d : ℝ) / 2))) * H (slopeChart n u theta)
        ∂sigma := lintegral_sphere_eq_slope hd n hH
    _ = ∫⁻ u : ℝ, ENNReal.ofReal ((1 + u ^ 2) ^ (-((d : ℝ) / 2))) *
        J (u / Real.sqrt (1 + u ^ 2)) := by
      apply lintegral_congr
      intro u
      dsimp only [J]
      simp_rw [chart]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ a : ℝ in Set.Ioo (-1) 1,
        ENNReal.ofReal ((1 - a ^ 2) ^ (((d : ℝ) - 3) / 2)) * J a :=
      NativeSphereHeightSubstitution.lintegral_slope_eq_height d J
    _ = _ := by
      apply lintegral_congr
      intro a
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

end

end Boltzmann.HardSphere.NativeSphereExactHeightLaw
