module

public import Boltzmann.Molecule.Definition73RadialContactMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The literal positive-flux radial weight



Locked arXiv:2408.07818v3, (9.31)--(9.32), printed page 80. Positive
normal flux supplies r dr, whereas native velocity volume supplies
r^(d-1) dr dSigma. Their exact quotient is r^(-(d-2)), with the
unnormalized collision sphere and no factor two. This is an identity
for the SAME measurable nonnegative velocity test, allowing infinity.
It does not yet identify the perpendicular collision source or its
varying-normal kernel, and does not assert a fixed-output singular trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.PositiveFluxPolarWeight

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The native radial density times the printed inverse power is exactly
the positive normal-flux radius, with real exponents preserved. -/
theorem radial_density_mul_printed_weight {d : ℕ} (dimension : 2 ≤ d)
    {r : ℝ} (positiveRadius : 0 < r) :
    r ^ (d - 1) * r ^ (-((d : ℝ) - 2)) = r := by
  rw [← Real.rpow_natCast, ← Real.rpow_add positiveRadius,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have exponent : (d : ℝ) - 1 + -((d : ℝ) - 2) = 1 := by ring
  rw [exponent, Real.rpow_one]

/-- Exact positive radial flux to native output volume for the same test.
No sphere normalization, transverse finiteness or coarea premise is added. -/
theorem lintegral_positive_radial_flux {d : ℕ} (dimension : 2 ≤ d)
    (v : Velocity d) {H : Velocity d → ℝ≥0∞} (measurableH : Measurable H) :
    (∫⁻ omega : CollisionNormal d, ∫⁻ r : Ioi (0 : ℝ),
      ENNReal.ofReal r.1 * H (v + r.1 • (omega : Velocity d))
      ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))
      ∂collisionSphereMeasure d) =
    ∫⁻ y : Velocity d, ENNReal.ofReal (‖y - v‖ ^ (-((d : ℝ) - 2))) * H y := by
  let F : Velocity d → ℝ≥0∞ :=
    fun y => ENNReal.ofReal (‖y - v‖ ^ (-((d : ℝ) - 2))) * H y
  have measurableF : Measurable F := by fun_prop
  have shifted : MeasurePreserving
      (fun p : CollisionNormal d × Ioi (0 : ℝ) =>
        v + p.2.1 • (p.1 : Velocity d))
      ((collisionSphereMeasure d).prod (Measure.volumeIoiPow (d - 1)))
      (volume : Measure (Velocity d)) :=
    (measurePreserving_add_left (volume : Measure (Velocity d)) v).comp
      (Molecule.measurePreserving_definition73Polar (by omega : 0 < d))
  calc
    _ = ∫⁻ p : CollisionNormal d × Ioi (0 : ℝ),
        F (v + p.2.1 • (p.1 : Velocity d))
        ∂((collisionSphereMeasure d).prod (Measure.volumeIoiPow (d - 1))) := by
      rw [lintegral_prod
        (fun p : CollisionNormal d × Ioi (0 : ℝ) =>
          F (v + p.2.1 • (p.1 : Velocity d)))
        (measurableF.comp shifted.measurable).aemeasurable]
      apply lintegral_congr
      intro omega
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
        (by fun_prop)
        (show Measurable (fun r : Ioi (0 : ℝ) =>
          F (v + r.1 • (omega : Velocity d))) from
            measurableF.comp (by fun_prop))]
      apply lintegral_congr
      intro r
      have normRadius : ‖v + r.1 • (omega : Velocity d) - v‖ = r.1 := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos r.2, CollisionNormal.norm_coe, mul_one]
      dsimp only [F, Pi.mul_apply]
      rw [normRadius, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg r.2.le _),
        radial_density_mul_printed_weight dimension r.2]
    _ = _ := shifted.lintegral_comp measurableF

end

end Boltzmann.HardSphere.PositiveFluxPolarWeight
