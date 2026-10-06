module

public import Boltzmann.Molecule.Definition73SerialTwoContactOutput
public import Boltzmann.Molecule.Definition73SerialOutputProfileMeasurable
public import Boltzmann.Molecule.Definition73SerialOutputInnerTonelli

/-!
# Original serial output coordinates with both clocks first



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1, printed pages
79--80, (9.30)--(9.34). The actual two-surface source is rewritten in
the order timeF, timeG, yG, yF, followed by both native perpendicular
integrals. Both complete joints remain in the SAME test, and the second
anchor is exactly the first recovered bottom-first phase.

The two original epsilon^(d-1) factors are retained separately. Only
finite ofReal radius and velocity weights are extracted; the full test
and its profiles may be infinite. All swaps use the proved measurable
native profiles and Tonelli. No profile, source-law, alignment, finite
mass, integrability or prescribed-boundary premise is supplied. Neither
signed clock nor the original time domain is reversed, and no remaining
compact-profile limit is exchanged with these integrals.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SerialOutputClockOrder

open MeasureTheory FixedTopContactSurface FixedTopSlotSurface SlotZeroOutputJoint
open HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- Actual serial source with both unchanged signed clocks and the second
output outside the first output, preserving the literal double native fiber. -/
theorem lintegral_two_surfaces_eq_clock_order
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
      ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d, ∫⁻ yF : Velocity d,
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
  let c : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ (d - 1))
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  let firstWeight : Velocity d → ℝ≥0∞ := fun yF =>
    ENNReal.ofReal (‖yF - anchor.2‖ ^ (-((d : ℝ) - 2)))
  let secondWeight : Velocity d × Velocity d → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (‖p.2 - p.1‖ ^ (-((d : ℝ) - 2)))
  let profile : (ℝ × ℝ) × (Velocity d × Velocity d) → ℝ≥0∞ := fun p =>
    ∫⁻ wF : (Submodule.span ℝ
        {(outputNormal omega0 anchor.2 p.2.1 : Velocity d)})ᗮ,
      let jointF := outputJoint epsilon anchor p.1.1
        (outputNormal omega0 anchor.2 p.2.1) (p.2.1 + (wF : Velocity d)) p.2.1
      ∫⁻ wG : (Submodule.span ℝ
          {(outputNormal omega0 p.2.1 p.2.2 : Velocity d)})ᗮ,
        Q (jointF, outputJoint epsilon
          (anchor.1 - p.1.1 • (p.2.1 - anchor.2), p.2.1) p.1.2
          (outputNormal omega0 p.2.1 p.2.2) (p.2.2 + (wG : Velocity d)) p.2.2)
  have liftedTest : Measurable
      (fun p : Unit × (ContactJoint d × ContactJoint d) => Q p.2) :=
    hQ.comp measurable_snd
  have lifted := SerialOutputProfileMeasurable.measurable_serial_output_profile
    epsilon omega0 (fun _ : Unit => anchor) measurable_const liftedTest
  have sectionMeasurable : Measurable
      (fun p : (ℝ × ℝ) × (Velocity d × Velocity d) => ((), p)) :=
    measurable_const.prodMk measurable_id
  have restricted := lifted.comp sectionMeasurable
  have hp : Measurable profile := restricted
  have hf : Measurable firstWeight := by fun_prop
  have hg : Measurable secondWeight := by fun_prop
  let weighted : (ℝ × ℝ) × (Velocity d × Velocity d) → ℝ≥0∞ := fun p =>
    firstWeight p.2.1 * secondWeight p.2 * profile p
  have hw : Measurable weighted :=
    ((hf.comp measurable_snd.fst).mul (hg.comp measurable_snd)).mul hp
  have moveFirstWeight (timeF : ℝ) (yF : Velocity d) :
      firstWeight yF *
          (c * ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
            secondWeight (yF, yG) * profile ((timeF, timeG), (yF, yG))) =
        c * ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
          weighted ((timeF, timeG), (yF, yG)) := by
    rw [mul_left_comm (firstWeight yF) c]
    congr 1
    rw [← lintegral_const_mul' (firstWeight yF) _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro timeG
    rw [← lintegral_const_mul' (firstWeight yF) _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro yG
    exact (mul_assoc _ _ _).symm
  have swapOutputs (timeF : ℝ) :
      (∫⁻ yF : Velocity d, ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
        weighted ((timeF, timeG), (yF, yG))) =
      ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d, ∫⁻ yF : Velocity d,
        weighted ((timeF, timeG), (yF, yG)) := by
    have input : Measurable
        (fun p : (Velocity d × ℝ) × Velocity d =>
          ((timeF, p.1.2), (p.1.1, p.2))) := by
      fun_prop
    have tested := hw.comp input
    have integrated := tested.lintegral_prod_right' (ν := (volume : Measure (Velocity d)))
    calc
      _ = ∫⁻ timeG : ℝ, ∫⁻ yF : Velocity d, ∫⁻ yG : Velocity d,
          weighted ((timeF, timeG), (yF, yG)) :=
        lintegral_lintegral_swap integrated.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro timeG
        have coordinates : Measurable (fun p : Velocity d × Velocity d =>
            ((timeF, timeG), p)) := measurable_const.prodMk measurable_id
        have testedSection := hw.comp coordinates
        exact lintegral_lintegral_swap testedSection.aemeasurable
  calc
    _ = c * ∫⁻ timeF : ℝ, ∫⁻ yF : Velocity d,
        firstWeight yF *
          (c * ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
            secondWeight (yF, yG) * profile ((timeF, timeG), (yF, yG))) := by
      rw [SerialTwoContactOutput.lintegral_two_surfaces_eq_outputs hd he anchor omega0 hQ]
      congr 1
      apply lintegral_congr
      intro timeF
      apply lintegral_congr
      intro yF
      congr 1
      rw [lintegral_const_mul' c _ hc]
      congr 1
      exact SerialOutputInnerTonelli.lintegral_first_perpendicular_swap_second_parameters
        epsilon anchor omega0 timeF yF hQ
    _ = c * ∫⁻ timeF : ℝ, ∫⁻ yF : Velocity d,
        c * ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
          weighted ((timeF, timeG), (yF, yG)) := by
      congr 1
      apply lintegral_congr
      intro timeF
      apply lintegral_congr
      intro yF
      exact moveFirstWeight timeF yF
    _ = c * (c * ∫⁻ timeF : ℝ, ∫⁻ yF : Velocity d,
        ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
          weighted ((timeF, timeG), (yF, yG))) := by
      congr 1
      calc
        _ = ∫⁻ timeF : ℝ, c * ∫⁻ yF : Velocity d,
            ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
              weighted ((timeF, timeG), (yF, yG)) := by
          apply lintegral_congr
          intro timeF
          exact lintegral_const_mul' c _ hc
        _ = _ := lintegral_const_mul' c _ hc
    _ = (c * c) * ∫⁻ timeF : ℝ, ∫⁻ yF : Velocity d,
        ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
          weighted ((timeF, timeG), (yF, yG)) := (mul_assoc c c _).symm
    _ = (c * c) * ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
        ∫⁻ yG : Velocity d, ∫⁻ yF : Velocity d,
          weighted ((timeF, timeG), (yF, yG)) := by
      congr 1
      apply lintegral_congr
      intro timeF
      exact swapOutputs timeF

end

end Boltzmann.Molecule.SerialOutputClockOrder
