module

public import Boltzmann.Molecule.NativePartnerEquatorSurface
public import Boltzmann.Molecule.Definition73ContactSurfaceProfileMeasurable

/-!
# Two actual dependent contact surfaces in native partner-equator coordinates


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.43)--(9.45). The first actual slot-zero surface is
followed by the second slot-zero surface anchored at the first joint's
actual bottom SECOND phase. Each surface is replaced by the proved
native partner-equator integral for the SAME complete paired test.

The first conditional surface profile is measurably derived from the
actual anchor-independent surface base. The second application is to
the measurable section at each actual first joint. Both radius factors
remain explicit in their natural nested positions, together with both
inverse displacement norms, native equator spheres, positive scalar
fluxes, signed clocks, and all four phases of each joint.

No source, contact, alignment, measurable-profile, finite-test or L1
premise is added. Dimension two retains the native atomic perpendicular
unit sphere. This is a two-contact integral identity, not a prescribed
physical boundary law, a Case 3 Jacobian bound, or unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeTwoPartnerEquatorSurface

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface SlotZeroOutputJoint
open HardSphere HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Apply the genuine partner-equator law twice while retaining the
actual first bottom-second phase as the second contact's anchor. -/
theorem lintegral_two_surfaces_eq_partner_equators
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (omega0 : CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ parametersF : SurfaceParameters d,
      let jointF := slotSurfaceDecoder epsilon 0 anchor parametersF
      ∫⁻ parametersG : SurfaceParameters d,
        Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.2 parametersG)
        ∂surfaceParameterMeasure epsilon jointF.2.1.2
      ∂surfaceParameterMeasure epsilon anchor) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ timeF : ℝ, ∫⁻ uF : Velocity d, ENNReal.ofReal (‖uF‖⁻¹) *
          ∫⁻ thetaF : Metric.sphere
              (0 : (Submodule.span ℝ {(outputNormal omega0 0 uF : Velocity d)})ᗮ) 1,
            (let omegaF : CollisionNormal d :=
              ⟨((thetaF : (Submodule.span ℝ
                {(outputNormal omega0 0 uF : Velocity d)})ᗮ) : Velocity d), by
                simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
                  using thetaF.property⟩
             ∫⁻ aF : ℝ, ENNReal.ofReal aF *
               (let jointF := outputJoint epsilon anchor timeF omegaF
                  (anchor.2 + aF • (omegaF : Velocity d) + uF)
                  (anchor.2 + aF • (omegaF : Velocity d))
                let anchorG := jointF.2.1.2
                ENNReal.ofReal (epsilon ^ (d - 1)) *
                  ∫⁻ timeG : ℝ, ∫⁻ uG : Velocity d, ENNReal.ofReal (‖uG‖⁻¹) *
                    ∫⁻ thetaG : Metric.sphere
                        (0 : (Submodule.span ℝ
                          {(outputNormal omega0 0 uG : Velocity d)})ᗮ) 1,
                      (let omegaG : CollisionNormal d :=
                        ⟨((thetaG : (Submodule.span ℝ
                          {(outputNormal omega0 0 uG : Velocity d)})ᗮ) : Velocity d), by
                          simpa only [Metric.mem_sphere, dist_zero_right,
                            Submodule.norm_coe] using thetaG.property⟩
                       ∫⁻ aG : ℝ, ENNReal.ofReal aG *
                         Q (jointF, outputJoint epsilon anchorG timeG omegaG
                           (anchorG.2 + aG • (omegaG : Velocity d) + uG)
                           (anchorG.2 + aG • (omegaG : Velocity d))))
                      ∂((volume : Measure
                        (Submodule.span ℝ
                          {(outputNormal omega0 0 uG : Velocity d)})ᗮ).toSphere)))
            ∂((volume : Measure
              (Submodule.span ℝ {(outputNormal omega0 0 uF : Velocity d)})ᗮ).toSphere) := by
  let H : ContactJoint d → ℝ≥0∞ := fun jointF =>
    ∫⁻ parametersG : SurfaceParameters d,
      Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.2 parametersG)
      ∂surfaceParameterMeasure epsilon jointF.2.1.2
  have hH : Measurable H :=
    ContactSurfaceProfileMeasurable.measurable_surface_profile epsilon 0
      (fun jointF : ContactJoint d => jointF.2.1.2) measurable_snd.fst.snd hQ
  change (∫⁻ parametersF : SurfaceParameters d,
    H (slotSurfaceDecoder epsilon 0 anchor parametersF)
      ∂surfaceParameterMeasure epsilon anchor) = _
  rw [NativePartnerEquatorSurface.lintegral_surface_eq_partner_equator
    hd he anchor omega0 hH]
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
  apply lintegral_congr
  intro timeF
  apply lintegral_congr
  intro uF
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (‖uF‖⁻¹) * value)
  apply lintegral_congr
  intro thetaF
  dsimp only
  apply lintegral_congr
  intro aF
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal aF * value)
  let omegaF : CollisionNormal d :=
    ⟨((thetaF : (Submodule.span ℝ
      {(outputNormal omega0 0 uF : Velocity d)})ᗮ) : Velocity d), by
      simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
        using thetaF.property⟩
  let jointF := outputJoint epsilon anchor timeF omegaF
    (anchor.2 + aF • (omegaF : Velocity d) + uF)
    (anchor.2 + aF • (omegaF : Velocity d))
  have sectionMeasurable : Measurable (fun jointG : ContactJoint d => Q (jointF, jointG)) :=
    hQ.comp (measurable_const.prodMk measurable_id)
  exact NativePartnerEquatorSurface.lintegral_surface_eq_partner_equator
    hd he jointF.2.1.2 omega0 sectionMeasurable

end

end Boltzmann.Molecule.NativeTwoPartnerEquatorSurface
