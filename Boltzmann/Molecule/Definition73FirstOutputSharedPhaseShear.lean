module

public import Boltzmann.Molecule.Definition73SlotZeroOutputIntegral
public import Boltzmann.Molecule.Definition73SlotZeroOutputProfileMeasurable

/-!
# The actual first contact with native shared-phase volume



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed80--81,
(9.35)--(9.37). Integrate the first original top anchor over its native
phase volume before changing to the first recovered bottom phase. The
actual slot-zero contact surface and output/perpendicular formula retain
the COMPLETE original ContactJoint in the SAME measurable test.

After native nonnegative Tonelli, translate the anchor position by
xAnchor = xShared + time * (vShared - vAnchor). This has coefficient one;
the decoded first bottom phase is exactly the integrated shared phase.
The original signed time, both ordered pairs, intrinsic perpendicular
measure, epsilon radius power and real inverse velocity power remain.

No source identity, profile measurability, finite integral, contact support
or alignment is supplied. This gives ordinary shared-phase volume at the
full first-contact joint level. It does NOT reverse a subsequent contact
on a singular prescribed first-contact slice, nor assert an every-fixed
physical density or the remaining Case 2 source composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FirstOutputSharedPhaseShear

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface
open CollisionJointReversal SlotZeroOutputJoint
open HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- The whole actual reverse-C joint, integrated in both original top
phases, has native volume on its shared first bottom phase. The full joint
test is unchanged; the position shear contributes no scalar factor. -/
theorem lintegral_reverseContact_eq_shared_phase
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ anchor : PhasePoint d, ∫⁻ partner : PhasePoint d, ∫⁻ output,
      Q (output.1, (output.2, (anchor, partner)))
        ∂reverseContactKernel d epsilon (anchor, partner)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ shared : PhasePoint d,
          ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
            ∫⁻ w : (Submodule.span ℝ
                {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
              Q (outputJoint epsilon
                (shared.1 + time • (shared.2 - velocity), velocity) time
                (outputNormal omega0 velocity shared.2)
                (shared.2 + (w : Velocity d)) shared.2) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let profile : PhasePoint d × (ℝ × Velocity d) → ℝ≥0∞ := fun p =>
    ∫⁻ w : (Submodule.span ℝ
        {(outputNormal omega0 p.1.2 p.2.2 : Velocity d)})ᗮ,
      Q (outputJoint epsilon p.1 p.2.1 (outputNormal omega0 p.1.2 p.2.2)
        (p.2.2 + (w : Velocity d)) p.2.2)
  have tested : Measurable (fun p : PhasePoint d × ContactJoint d => Q p.2) :=
    hQ.comp measurable_snd
  have hProfile := SlotZeroOutputProfileMeasurable.measurable_slotZero_output_profile
    epsilon omega0 (fun anchor : PhasePoint d => anchor) measurable_id tested
  change Measurable profile at hProfile
  let H : PhasePoint d × (ℝ × Velocity d) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (‖p.2.2 - p.1.2‖ ^ (-((d : ℝ) - 2))) * profile p
  have hWeight : Measurable (fun p : PhasePoint d × (ℝ × Velocity d) =>
      ENNReal.ofReal (‖p.2.2 - p.1.2‖ ^ (-((d : ℝ) - 2)))) := by
    fun_prop
  have hH : Measurable H := hWeight.mul hProfile
  have regroup : Measurable (fun p : (PhasePoint d × ℝ) × Velocity d =>
      (p.1.1, (p.1.2, p.2))) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have grouped := hH.comp regroup
  have timeProfile := grouped.lintegral_prod_right' (ν := (volume : Measure (Velocity d)))
  have anchorProfile := timeProfile.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have reordered :
      (∫⁻ anchor : PhasePoint d, ∫⁻ time : ℝ, ∫⁻ y : Velocity d,
        H (anchor, (time, y))) =
      ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ shared : PhasePoint d,
        H ((shared.1 + time • (shared.2 - velocity), velocity), (time, shared.2)) := by
    calc
      _ = ∫⁻ velocity : Velocity d, ∫⁻ position : Position d,
          ∫⁻ time : ℝ, ∫⁻ y : Velocity d, H ((position, velocity), (time, y)) :=
        lintegral_prod_symm _ anchorProfile.aemeasurable
      _ = ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ,
          ∫⁻ position : Position d, ∫⁻ y : Velocity d,
            H ((position, velocity), (time, y)) := by
        apply lintegral_congr
        intro velocity
        have sectionCoordinates : Measurable (fun p : Position d × ℝ =>
            ((p.1, velocity), p.2)) :=
          (measurable_fst.prodMk measurable_const).prodMk measurable_snd
        have sectionMeasurable := timeProfile.comp sectionCoordinates
        exact lintegral_lintegral_swap sectionMeasurable.aemeasurable
      _ = ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ,
          ∫⁻ y : Velocity d, ∫⁻ position : Position d,
            H ((position, velocity), (time, y)) := by
        apply lintegral_congr
        intro velocity
        apply lintegral_congr
        intro time
        have sectionCoordinates : Measurable (fun p : Position d × Velocity d =>
            ((p.1, velocity), (time, p.2))) :=
          (measurable_fst.prodMk measurable_const).prodMk
            (measurable_const.prodMk measurable_snd)
        have sectionMeasurable := hH.comp sectionCoordinates
        exact lintegral_lintegral_swap sectionMeasurable.aemeasurable
      _ = ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ,
          ∫⁻ y : Velocity d, ∫⁻ position : Position d,
            H ((position + time • (y - velocity), velocity), (time, y)) := by
        apply lintegral_congr
        intro velocity
        apply lintegral_congr
        intro time
        apply lintegral_congr
        intro y
        have sectionCoordinates : Measurable (fun position : Position d =>
            ((position, velocity), (time, y))) :=
          (measurable_id.prodMk measurable_const).prodMk measurable_const
        have sectionMeasurable := hH.comp sectionCoordinates
        exact ((measurePreserving_add_right (volume : Measure (Position d))
          (time • (y - velocity))).lintegral_comp sectionMeasurable).symm
      _ = _ := by
        apply lintegral_congr
        intro velocity
        apply lintegral_congr
        intro time
        have shearCoordinates : Measurable (fun shared : PhasePoint d =>
            ((shared.1 + time • (shared.2 - velocity), velocity), (time, shared.2))) := by
          fun_prop
        have shearMeasurable := hH.comp shearCoordinates
        exact (lintegral_prod_symm _ shearMeasurable.aemeasurable).symm
  calc
    _ = ∫⁻ anchor : PhasePoint d, ∫⁻ parameters,
        Q (slotSurfaceDecoder epsilon 0 anchor parameters)
          ∂surfaceParameterMeasure epsilon anchor := by
      apply lintegral_congr
      intro anchor
      exact lintegral_reverseContact_atSlot_surface (by omega) he 0 anchor hQ
    _ = ∫⁻ anchor : PhasePoint d, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ y : Velocity d, H (anchor, (time, y)) := by
      apply lintegral_congr
      intro anchor
      exact SlotZeroOutputIntegral.lintegral_slot_zero_surface_eq_output hd he anchor omega0 hQ
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ anchor : PhasePoint d, ∫⁻ time : ℝ, ∫⁻ y : Velocity d,
          H (anchor, (time, y)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (fun value : ℝ≥0∞ =>
      ENNReal.ofReal (epsilon ^ (d - 1)) * value) reordered

end

end Boltzmann.Molecule.FirstOutputSharedPhaseShear
