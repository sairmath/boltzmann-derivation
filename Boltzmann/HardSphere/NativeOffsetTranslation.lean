module

public import Boltzmann.HardSphere.NativePerpendicularAffineJacobian
public import Boltzmann.HardSphere.NativePositiveOffsetIncidence

/-!
# Native translated offset fibers before the zero-offset limit


Locked arXiv:2408.07818v3, P9.3(2), Case 3, printed82, the equator
identity between (9.44) and (9.45). The exact positive-offset incidence
law is first rewritten on a fixed native perpendicular volume: its
epsilon^(d-1) factor cancels the actual perpendicular Haar dilation.
This supplies the untranslated carrier needed for a genuine epsilon
limit. It does not set epsilon=0 in a positive-offset theorem or trace
an almost-everywhere height law at zero.

Both laws preserve the SAME arbitrary measurable paired test, including
infinite values, all native sphere/volume normalizations, and the exact
height density and open radius threshold. No finiteness or conditional
law is inserted. Zero-offset convergence remains a separate step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeOffsetTranslation

open MeasureTheory NativeSphereExactHeightLaw ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Cancel the genuine positive perpendicular dilation, retaining the
original native perpendicular measure and the same translated test. -/
theorem lintegral_scaled_offset_eq_translation
    {d : ℕ} (eta : CollisionNormal d) {epsilon : ℝ} (he : 0 < epsilon)
    {F : Velocity d → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      (∫⁻ tau : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
        F (epsilon • ((eta : Velocity d) + (tau : Velocity d)))) =
      ∫⁻ w : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
        F (epsilon • (eta : Velocity d) + (w : Velocity d)) := by
  let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
  let H : K × K → ℝ≥0∞ :=
    fun p => F (epsilon • (eta : Velocity d) + (p.2 : Velocity d))
  have hH : Measurable H := hF.comp (by fun_prop)
  have native := NativePerpendicularAffineJacobian.lintegral_same_joint_test
    eta epsilon 0 he.ne' (0 : K) hH
  have unscaled :
      (∫⁻ tau : K, F (epsilon • ((eta : Velocity d) + (tau : Velocity d)))) =
        (ENNReal.ofReal (epsilon ^ (d - 1)))⁻¹ *
          ∫⁻ w : K, F (epsilon • (eta : Velocity d) + (w : Velocity d)) := by
    simpa only [H, sub_zero, zero_add, abs_of_pos he, Submodule.coe_smul,
      smul_add] using native
  rw [unscaled, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos he _)).ne'
      ENNReal.ofReal_ne_top, one_mul]

/-- Exact positive-offset incidence on translated native fibers. This
form is suitable for a real zero-offset limit, not a formal substitution. -/
theorem lintegral_translated_offset_eq_ambient
    {d : ℕ} (hd : 2 ≤ d) (n0 : CollisionNormal d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {F : CollisionNormal d × Velocity d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ eta, ∫⁻ w : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
      F (eta, epsilon • (eta : Velocity d) + (w : Velocity d))
      ∂(volume : Measure (Submodule.span ℝ {(eta : Velocity d)})ᗮ)
      ∂collisionSphereMeasure d) =
      ∫⁻ z : Velocity d in {z | epsilon < ‖z‖},
        ENNReal.ofReal (‖z‖⁻¹) *
          ENNReal.ofReal ((1 - (epsilon / ‖z‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
            ∫⁻ theta : Metric.sphere
                (0 : (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ) 1,
              F (heightChart (outputNormal n0 0 z) (epsilon / ‖z‖) theta, z)
              ∂((volume : Measure
                (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ).toSphere) := by
  have native := NativePositiveOffsetIncidence.lintegral_positive_offset_eq_ambient
    hd n0 he hF
  have factor : ENNReal.ofReal (epsilon ^ ((d : ℝ) - 1)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) := by
    have exponent : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_one] using
        (Nat.cast_sub (R := ℝ) (show 1 ≤ d by omega)).symm
    rw [exponent, Real.rpow_natCast]
  rw [factor] at native
  refine Eq.trans ?_ native
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro eta
  exact (lintegral_scaled_offset_eq_translation eta he
    (hF.comp (measurable_const.prodMk measurable_id))).symm

end

end Boltzmann.HardSphere.NativeOffsetTranslation
