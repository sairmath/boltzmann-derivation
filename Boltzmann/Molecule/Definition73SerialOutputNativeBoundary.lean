module

public import Boltzmann.Molecule.Definition73SerialOutputClockOrder
public import Boltzmann.Molecule.Definition73SerialOutputBoundaryChart
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Native original boundary position in the actual serial output source



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1, printed page
80, (9.33)--(9.34). After the proved native clock/output ordering, the
common output velocity is changed to the actual second bottom-first
position. The inverse absolute time-gap power is the genuine native
Jacobian. Both epsilon^(d-1) factors and both complete joints in the
SAME test remain unchanged.

The equal-clock diagonal is discarded only under ordinary real time
volume, using its null singletons. No contact-source almost-everywhere
restriction, finite-profile premise, singular-fiber identification or
every-fixed conditional law is used. Both signed clocks are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SerialOutputNativeBoundary

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface SlotZeroOutputJoint
open HardSphere.ActualOutputNormal SerialOutputBoundaryChart
open scoped ENNReal

noncomputable section

/-- The actual two-surface source in native clocks, final velocity and
final position, with its exact Jacobian and literal dependent joints. -/
theorem lintegral_two_surfaces_eq_native_boundary
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ parametersF : SurfaceParameters d,
      let jointF := slotSurfaceDecoder epsilon 0 anchor parametersF
      ∫⁻ parametersG : SurfaceParameters d,
        Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.1 parametersG)
        ∂surfaceParameterMeasure epsilon jointF.2.1.1
      ∂surfaceParameterMeasure epsilon anchor) =
    ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
      ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
        (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
          ∫⁻ xG : Position d,
            let yF := recoverFirstOutput timeF timeG anchor yG xG
            ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
              ENNReal.ofReal (‖yG - yF‖ ^ (-((d : ℝ) - 2))) *
                ∫⁻ wF : (Submodule.span ℝ
                    {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ,
                  let jointF := outputJoint epsilon anchor timeF
                    (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
                  ∫⁻ wG : (Submodule.span ℝ
                      {(outputNormal omega0 yF yG : Velocity d)})ᗮ,
                    Q (jointF, outputJoint epsilon jointF.2.1.1 timeG
                      (outputNormal omega0 yF yG) (yG + (wG : Velocity d)) yG) := by
  rw [SerialOutputClockOrder.lintegral_two_surfaces_eq_clock_order
    hd he anchor omega0 hQ]
  congr 1
  apply lintegral_congr
  intro timeF
  apply lintegral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne timeF] with timeG different
  apply lintegral_congr
  intro yG
  exact lintegral_same_output_boundary_test timeF timeG different.symm anchor yG
    (fun yF _ =>
      ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
        ENNReal.ofReal (‖yG - yF‖ ^ (-((d : ℝ) - 2))) *
          ∫⁻ wF : (Submodule.span ℝ
              {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ,
            let jointF := outputJoint epsilon anchor timeF
              (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
            ∫⁻ wG : (Submodule.span ℝ
                {(outputNormal omega0 yF yG : Velocity d)})ᗮ,
              Q (jointF, outputJoint epsilon jointF.2.1.1 timeG
                (outputNormal omega0 yF yG) (yG + (wG : Velocity d)) yG))

end

end Boltzmann.Molecule.SerialOutputNativeBoundary
