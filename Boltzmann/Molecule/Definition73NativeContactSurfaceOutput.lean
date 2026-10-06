module

public import Boltzmann.Molecule.Definition73NativeContactSurfaceAngular
public import Boltzmann.HardSphere.ActualPositiveFluxOutput

/-!
# The actual contact surface in native output/perpendicular coordinates



Locked arXiv:2408.07818v3, P9.3(2), printed80, (9.31)--(9.33).
This is the exact change of variables on the independently constructed
contact-surface measure. The original signed time is untouched. Native
partner velocity and unnormalized angular measure are disintegrated into
the actual positive-flux output and native perpendicular volume. The SAME
entire surface-parameter test is retained, including infinite values.
The radius power epsilon^(d-1) and real inverse velocity power -(d-2)
are explicit. Tonelli measurability is proved, not assumed.

The totalized direction at zero displacement does not assert a conditional
law at that individual output. This local identity does not prescribe a
bottom endpoint, reverse the original clock, or close the two-atom estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeContactSurfaceOutput

open MeasureTheory FixedTopContactSurface
open HardSphere.NativePerpendicularProfile HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Native output coordinates for an arbitrary complete surface test,
with the literal original signed time outside the velocity substitution. -/
theorem lintegral_surfaceParameterMeasure_eq_output
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (omega0 : HardSphere.CollisionNormal d)
    {H : SurfaceParameters d → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ parameters, H parameters ∂surfaceParameterMeasure epsilon anchor) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ y : Velocity d,
          ENNReal.ofReal (‖y - anchor.2‖ ^ (-((d : ℝ) - 2))) *
            nativePerpendicularProfile
              (fun coordinates => H (coordinates.2.1,
                (time, epsilon • (coordinates.1 : Velocity d))))
              (outputNormal omega0 anchor.2 y) y := by
  let W : (Velocity d × ℝ) × HardSphere.CollisionNormal d → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (max (-HardSphere.collisionCoefficient anchor.2 p.1.1
      (p.2 : Velocity d)) 0) *
      H (p.1.1, (p.1.2, epsilon • (p.2 : Velocity d)))
  have hW : Measurable W := by
    have flux : Measurable (fun p : (Velocity d × ℝ) × HardSphere.CollisionNormal d =>
        ENNReal.ofReal (max (-HardSphere.collisionCoefficient anchor.2 p.1.1
          (p.2 : Velocity d)) 0)) := by
      unfold HardSphere.collisionCoefficient
      fun_prop
    exact flux.mul (hH.comp (by fun_prop))
  have angularProfile : Measurable (fun p : Velocity d × ℝ =>
      ∫⁻ omega : HardSphere.CollisionNormal d, W (p, omega)
        ∂HardSphere.collisionSphereMeasure d) :=
    hW.lintegral_prod_right' (ν := HardSphere.collisionSphereMeasure d)
  rw [NativeContactSurfaceAngular.lintegral_surfaceParameterMeasure_eq_angular he anchor hH]
  congr 1
  change (∫⁻ u : Velocity d, ∫⁻ time : ℝ,
    ∫⁻ omega : HardSphere.CollisionNormal d, W ((u, time), omega)
      ∂HardSphere.collisionSphereMeasure d) = _
  calc
    _ = ∫⁻ time : ℝ, ∫⁻ u : Velocity d,
        ∫⁻ omega : HardSphere.CollisionNormal d, W ((u, time), omega)
          ∂HardSphere.collisionSphereMeasure d :=
      lintegral_lintegral_swap angularProfile.aemeasurable
    _ = ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ∫⁻ u : Velocity d, W ((u, time), omega)
          ∂(volume : Measure (Velocity d))
          ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro time
      have test : Measurable (fun p : Velocity d × HardSphere.CollisionNormal d =>
          W ((p.1, time), p.2)) := hW.comp (by fun_prop)
      exact lintegral_lintegral_swap test.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro time
      have test : Measurable
          (fun coordinates : HardSphere.CollisionNormal d × Velocity d × Velocity d =>
            H (coordinates.2.1, (time, epsilon • (coordinates.1 : Velocity d)))) :=
        hH.comp (by fun_prop)
      exact HardSphere.ActualPositiveFluxOutput.lintegral_actual_positive_flux_output
        hd anchor.2 omega0 test

end

end Boltzmann.Molecule.NativeContactSurfaceOutput
