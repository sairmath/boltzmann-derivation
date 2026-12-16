module

public import Boltzmann.Molecule.Definition73NativeContactSurfaceAngular
public import Boltzmann.Molecule.Definition73FixedTopSlotSurface

/-!
# Positive clock-gap levels under the actual single-contact surface law


The original slot-zero surface decoder retains its signed real clock.
The native angular surface identity therefore reduces each positive
clock-gap level to two real-time singletons. The flux, radius power and
unnormalized sphere remain unchanged; no finite velocity or clock tail
is imposed. This is a single-contact measure statement, not a two-contact
law or an assertion about every prescribed physical boundary fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualContactClockBoundary

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface
open scoped ENNReal

noncomputable section

/-- Every positive absolute clock-gap level is null for the actual native
surface parameter measure, with arbitrary fixed anchor and comparison time. -/
theorem surfaceParameterMeasure_clock_level_eq_zero
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    surfaceParameterMeasure epsilon anchor
      {p : SurfaceParameters d |
        |s - (slotSurfaceDecoder epsilon 0 anchor p).1| = r} = 0 := by
  let level : Set (SurfaceParameters d) :=
    {p | |s - (slotSurfaceDecoder epsilon 0 anchor p).1| = r}
  have measurableLevel : MeasurableSet level :=
    measurableSet_eq_fun
      ((measurable_const.sub (measurable_slotSurfaceDecoder epsilon 0 anchor).fst).abs)
      measurable_const
  let H : SurfaceParameters d → ℝ≥0∞ := level.indicator 1
  have hH : Measurable H := measurable_const.indicator measurableLevel
  have avoid : ∀ᵐ time : ℝ ∂volume, |s - time| ≠ r := by
    filter_upwards [(volume : Measure ℝ).ae_ne (s - r),
      (volume : Measure ℝ).ae_ne (s + r)] with time minus plus
    intro equal
    rcases (abs_eq hr.le).mp equal with equal | equal
    · apply minus
      linarith
    · apply plus
      linarith
  have innerZero (u : Velocity d) :
      (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ENNReal.ofReal (max (-HardSphere.collisionCoefficient anchor.2 u
          (omega : Velocity d)) 0) *
          H (u, (time, epsilon • (omega : Velocity d)))
        ∂HardSphere.collisionSphereMeasure d) = 0 := by
    calc
      _ = ∫⁻ _time : ℝ, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [avoid] with time outsideTime
        have zeroAt (omega : HardSphere.CollisionNormal d) :
            H (u, (time, epsilon • (omega : Velocity d))) = 0 := by
          have outside : (u, (time, epsilon • (omega : Velocity d))) ∉ level := by
            simpa only [level, Set.mem_ofPred_eq, slotSurfaceDecoder,
              orientJoint_time, surfaceDecoder_time] using outsideTime
          exact Set.indicator_of_notMem outside _
        simp only [zeroAt, mul_zero, lintegral_zero]
      _ = 0 := lintegral_zero
  calc
    _ = ∫⁻ p, H p ∂surfaceParameterMeasure epsilon anchor :=
      (lintegral_indicator_one measurableLevel).symm
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ u : Velocity d, ∫⁻ time : ℝ,
          ∫⁻ omega : HardSphere.CollisionNormal d,
            ENNReal.ofReal (max (-HardSphere.collisionCoefficient anchor.2 u
              (omega : Velocity d)) 0) *
              H (u, (time, epsilon • (omega : Velocity d)))
            ∂HardSphere.collisionSphereMeasure d :=
      NativeContactSurfaceAngular.lintegral_surfaceParameterMeasure_eq_angular he anchor hH
    _ = 0 := by simp only [innerZero, lintegral_zero, mul_zero]

end

end Boltzmann.Molecule.ActualContactClockBoundary
