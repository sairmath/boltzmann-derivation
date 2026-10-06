module

public import Boltzmann.Molecule.Definition73SlotZeroOutputIntegral
public import Boltzmann.Molecule.Definition73ContactSurfaceProfileMeasurable

/-!
# Both actual serial contact surfaces in native output coordinates



Locked arXiv:2408.07818v3, P9.3(2), Case1, printed79--80,
(9.30)--(9.33). Each surface is transformed by its proved actual
positive-flux output law. The second anchor is exactly the first decoded
bottom-first phase, including its signed-time position shear. Both full
original joints remain in the SAME measurable nonnegative test.

The two radius factors are displayed separately at their original
integration levels; neither is dropped or normalized. The two native
perpendicular volumes and both real inverse velocity powers are literal.
The outer profile measurability follows from the original surface source,
so no independent second-source or finite output-profile hypothesis occurs.
This is not a fixed-bottom conditional law or a remaining-time limit exchange.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SerialTwoContactOutput

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface
open SlotZeroOutputJoint HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Actual serial source in both output/perpendicular coordinates, retaining
the complete dependent anchor, original clocks and arbitrary whole test. -/
theorem lintegral_two_surfaces_eq_outputs
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ parametersF : SurfaceParameters d,
      let jointF := slotSurfaceDecoder epsilon 0 anchor parametersF
      ∫⁻ parametersG : SurfaceParameters d,
        Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.1 parametersG)
        ∂surfaceParameterMeasure epsilon jointF.2.1.1
      ∂surfaceParameterMeasure epsilon anchor) =
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      ∫⁻ timeF : ℝ, ∫⁻ yF : Velocity d,
        ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
          ∫⁻ wF : (Submodule.span ℝ
              {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ,
            let jointF := outputJoint epsilon anchor timeF
              (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
            ENNReal.ofReal (epsilon ^ (d - 1)) *
              ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
                ENNReal.ofReal (‖yG - jointF.2.1.1.2‖ ^ (-((d : ℝ) - 2))) *
                  ∫⁻ wG : (Submodule.span ℝ
                      {(outputNormal omega0 jointF.2.1.1.2 yG : Velocity d)})ᗮ,
                    Q (jointF, outputJoint epsilon jointF.2.1.1 timeG
                      (outputNormal omega0 jointF.2.1.1.2 yG)
                      (yG + (wG : Velocity d)) yG) := by
  let H : ContactJoint d → ℝ≥0∞ := fun jointF =>
    ∫⁻ parametersG : SurfaceParameters d,
      Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.1 parametersG)
      ∂surfaceParameterMeasure epsilon jointF.2.1.1
  have hH : Measurable H :=
    ContactSurfaceProfileMeasurable.measurable_surface_profile epsilon 0
      (fun jointF : ContactJoint d => jointF.2.1.1) measurable_snd.fst.fst hQ
  change (∫⁻ parametersF : SurfaceParameters d,
    H (slotSurfaceDecoder epsilon 0 anchor parametersF)
    ∂surfaceParameterMeasure epsilon anchor) = _
  rw [SlotZeroOutputIntegral.lintegral_slot_zero_surface_eq_output hd he anchor omega0 hH]
  congr 1
  apply lintegral_congr
  intro timeF
  apply lintegral_congr
  intro yF
  congr 1
  apply lintegral_congr
  intro wF
  let jointF := outputJoint epsilon anchor timeF
    (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
  have sectionMeasurable : Measurable (fun jointG : ContactJoint d => Q (jointF, jointG)) :=
    hQ.comp (measurable_const.prodMk measurable_id)
  exact SlotZeroOutputIntegral.lintegral_slot_zero_surface_eq_output
    hd he jointF.2.1.1 omega0 sectionMeasurable

end

end Boltzmann.Molecule.SerialTwoContactOutput
