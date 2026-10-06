module

public import Boltzmann.Molecule.Definition73SerialOutputNativeBoundary
public import Boltzmann.Molecule.Definition73SerialBoundaryProfileMeasurable
public import Boltzmann.Molecule.Definition73NativeBoundaryClockOrder

/-!
# Actual serial source with the native boundary phase outside both clocks



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1, printed pages
79--80, (9.33)--(9.34). The proved two-surface source is regrouped as a
native final-phase integral followed by both original signed clocks.
The SAME complete joint test, actual dependent second anchor, two native
perpendicular integrals and both radius factors are retained literally.

The weighted profile is genuinely measurable by its proved passive-parameter
theorem. The inverse time-gap factor is brought inside position integration
only off the clock diagonal, discarded under ordinary real time volume.
No source-almost-everywhere restriction, profile/finiteness premise, singular
fiber law or every-fixed conditional assertion is introduced. The full test
and profiles may take the value infinity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SerialBoundaryPhaseSource

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface SlotZeroOutputJoint
open HardSphere.ActualOutputNormal SerialOutputBoundaryChart
open scoped ENNReal

noncomputable section

/-- The actual two-contact surface source in native boundary-phase order,
with both unchanged signed clocks and the exact weighted full joint profile. -/
theorem lintegral_two_surfaces_eq_boundary_phase
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ parametersF : SurfaceParameters d,
      let jointF := slotSurfaceDecoder epsilon 0 anchor parametersF
      ∫⁻ parametersG : SurfaceParameters d,
        Q (jointF, slotSurfaceDecoder epsilon 0 jointF.2.1.1 parametersG)
        ∂surfaceParameterMeasure epsilon jointF.2.1.1
      ∂surfaceParameterMeasure epsilon anchor) =
    ∫⁻ boundary : PhasePoint d,
      ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
          let yF := recoverFirstOutput timeF timeG anchor boundary.2 boundary.1
          (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
            (ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
              ENNReal.ofReal (‖boundary.2 - yF‖ ^ (-((d : ℝ) - 2))) *
                ∫⁻ wF : (Submodule.span ℝ
                    {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ,
                  let jointF := outputJoint epsilon anchor timeF
                    (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
                  ∫⁻ wG : (Submodule.span ℝ
                      {(outputNormal omega0 yF boundary.2 : Velocity d)})ᗮ,
                    Q (jointF, outputJoint epsilon jointF.2.1.1 timeG
                      (outputNormal omega0 yF boundary.2)
                      (boundary.2 + (wG : Velocity d)) boundary.2)) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hcc : c * c ≠ ∞ := ENNReal.mul_ne_top hc hc
  let profile : (ℝ × ℝ) × PhasePoint d → ℝ≥0∞ := fun p =>
    let yF := recoverFirstOutput p.1.1 p.1.2 anchor p.2.2 p.2.1
    ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2))) *
      ENNReal.ofReal (‖p.2.2 - yF‖ ^ (-((d : ℝ) - 2))) *
        ∫⁻ wF : (Submodule.span ℝ
            {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ,
          let jointF := outputJoint epsilon anchor p.1.1
            (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
          ∫⁻ wG : (Submodule.span ℝ
              {(outputNormal omega0 yF p.2.2 : Velocity d)})ᗮ,
            Q (jointF, outputJoint epsilon jointF.2.1.1 p.1.2
              (outputNormal omega0 yF p.2.2) (p.2.2 + (wG : Velocity d)) p.2.2)
  let weighted : (ℝ × ℝ) × PhasePoint d → ℝ≥0∞ := fun p =>
    (ENNReal.ofReal (|p.1.2 - p.1.1| ^ d))⁻¹ * profile p
  have liftedTest : Measurable
      (fun p : Unit × (ContactJoint d × ContactJoint d) => Q p.2) :=
    hQ.comp measurable_snd
  have lifted := SerialBoundaryProfileMeasurable.measurable_serial_boundary_profile
    epsilon omega0 (fun _ : Unit => anchor) measurable_const liftedTest
  have sectionMeasurable : Measurable
      (fun p : (ℝ × ℝ) × PhasePoint d => ((), p)) :=
    measurable_const.prodMk measurable_id
  have restricted := lifted.comp sectionMeasurable
  have hw : Measurable weighted := restricted
  calc
    _ = (c * c) * ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
        (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
          ∫⁻ xG : Position d, profile ((timeF, timeG), (xG, yG)) :=
      SerialOutputNativeBoundary.lintegral_two_surfaces_eq_native_boundary
        hd he anchor omega0 hQ
    _ = (c * c) * ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
        ∫⁻ xG : Position d, weighted ((timeF, timeG), (xG, yG)) := by
      congr 1
      apply lintegral_congr
      intro timeF
      apply lintegral_congr_ae
      filter_upwards [(volume : Measure ℝ).ae_ne timeF] with timeG different
      apply lintegral_congr
      intro yG
      have gap_ne : timeG - timeF ≠ 0 := sub_ne_zero.mpr different
      have finiteGap : (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ ≠ ∞ :=
        ENNReal.inv_ne_top.mpr
          (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (abs_pos.mpr gap_ne) d))
      exact (lintegral_const_mul' _
        (fun xG : Position d => profile ((timeF, timeG), (xG, yG))) finiteGap).symm
    _ = (c * c) * ∫⁻ boundary : PhasePoint d, ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
        weighted ((timeF, timeG), boundary) :=
      congrArg (fun value : ℝ≥0∞ => (c * c) * value)
        (NativeBoundaryClockOrder.lintegral_clocks_velocity_position_eq_boundary_clocks hw)
    _ = _ := (lintegral_const_mul' (c * c)
      (fun boundary : PhasePoint d => ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
        weighted ((timeF, timeG), boundary)) hcc).symm

end

end Boltzmann.Molecule.SerialBoundaryPhaseSource
