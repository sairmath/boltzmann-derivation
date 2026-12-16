module

public import Boltzmann.Molecule.Definition73NativeContactSurfaceOutput
public import Boltzmann.Molecule.Definition73SlotZeroOutputJoint

/-!
# The whole original contact joint in actual output coordinates



Locked arXiv:2408.07818v3, P9.3(2), printed80, (9.31)--(9.33).
The independently constructed original contact surface is expressed in
native output/perpendicular coordinates while keeping the SAME full
ContactJoint test. Both original ordered pairs and the signed clock are
retained. The first bottom velocity in the complete decoder is literally
the output variable, by the proved actual collision algebra, including
the harmless zero-displacement totalization. No fixed-bottom conditioning
or source/alignment law is postulated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SlotZeroOutputIntegral

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface
open SlotZeroOutputJoint HardSphere.NativePerpendicularProfile
open HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Full original joint identity, not only a first-output marginal. -/
theorem lintegral_slot_zero_surface_eq_output
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ parameters, Q (slotSurfaceDecoder epsilon 0 anchor parameters)
      ∂surfaceParameterMeasure epsilon anchor) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ y : Velocity d,
          ENNReal.ofReal (‖y - anchor.2‖ ^ (-((d : ℝ) - 2))) *
            ∫⁻ w : (Submodule.span ℝ
                {(outputNormal omega0 anchor.2 y : Velocity d)})ᗮ,
              Q (outputJoint epsilon anchor time (outputNormal omega0 anchor.2 y)
                (y + (w : Velocity d)) y) := by
  have hH : Measurable (fun parameters : SurfaceParameters d =>
      Q (slotSurfaceDecoder epsilon 0 anchor parameters)) :=
    hQ.comp (measurable_slotSurfaceDecoder epsilon 0 anchor)
  refine (NativeContactSurfaceOutput.lintegral_surfaceParameterMeasure_eq_output
    hd he anchor omega0 hH).trans ?_
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
  apply lintegral_congr
  intro time
  apply lintegral_congr
  intro y
  apply congrArg (fun value : ℝ≥0∞ =>
    ENNReal.ofReal (‖y - anchor.2‖ ^ (-((d : ℝ) - 2))) * value)
  change (∫⁻ w : (Submodule.span ℝ
      {(outputNormal omega0 anchor.2 y : Velocity d)})ᗮ,
    Q (slotSurfaceDecoder epsilon 0 anchor
      (y + (w : Velocity d), (time, epsilon •
        (outputNormal omega0 anchor.2 y : Velocity d))))) = _
  apply lintegral_congr
  intro w
  exact congrArg Q (slotSurfaceDecoder_zero_perpendicular_eq_outputJoint
    he anchor time omega0 y w)

end

end Boltzmann.Molecule.SlotZeroOutputIntegral
