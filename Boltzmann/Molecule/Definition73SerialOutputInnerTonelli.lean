module

public import Boltzmann.Molecule.Definition73SlotZeroOutputProfileMeasurable

/-!
# The actual first perpendicular fiber and second output parameters



Locked arXiv:2408.07818v3, P9.3(2), Case1, printed80, (9.32)--(9.34).
The first recovered bottom phase is independent of its perpendicular
velocity parameter. Consequently the second signed clock and output
velocity can be moved outside the first native perpendicular integral.
Both complete joints, the dependent second anchor and the real inverse
velocity power remain in the SAME test. Joint measurability is derived
from the actual decoded profile; possibly infinite values are allowed.
No every-fixed boundary law or exchange of compact limits is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SerialOutputInnerTonelli

open MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

private theorem measurable_second_output_profile
    {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d)
    (omega0 : HardSphere.CollisionNormal d) (timeF : ℝ) (yF : Velocity d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun p : (Submodule.span ℝ
        {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ × (ℝ × Velocity d) =>
      ∫⁻ wG : (Submodule.span ℝ
          {(outputNormal omega0 yF p.2.2 : Velocity d)})ᗮ,
        Q (outputJoint epsilon anchor timeF (outputNormal omega0 anchor.2 yF)
            (yF + (p.1 : Velocity d)) yF,
          outputJoint epsilon (anchor.1 - timeF • (yF - anchor.2), yF) p.2.1
            (outputNormal omega0 yF p.2.2) (p.2.2 + (wG : Velocity d)) p.2.2)) := by
  let K := (Submodule.span ℝ {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ
  let A : PhasePoint d := (anchor.1 - timeF • (yF - anchor.2), yF)
  let J : K → ContactJoint d := fun w => outputJoint epsilon anchor timeF
    (outputNormal omega0 anchor.2 yF) (yF + (w : Velocity d)) yF
  have coordinates : Measurable (fun w : K =>
      (anchor, timeF, outputNormal omega0 anchor.2 yF, yF + (w : Velocity d), yF)) := by
    fun_prop
  have hJ : Measurable J := (measurable_outputJoint epsilon).comp coordinates
  have tested : Measurable (fun p : K × ContactJoint d => Q (J p.1, p.2)) :=
    hQ.comp ((hJ.comp measurable_fst).prodMk measurable_snd)
  have derived := SlotZeroOutputProfileMeasurable.measurable_slotZero_output_profile
    epsilon omega0 (fun _ : K => A) measurable_const tested
  exact derived

/-- Actual native-fiber Tonelli with the unchanged second signed clock,
second output velocity and complete original pair test. -/
theorem lintegral_first_perpendicular_swap_second_parameters
    {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d)
    (omega0 : HardSphere.CollisionNormal d) (timeF : ℝ) (yF : Velocity d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ wF : (Submodule.span ℝ
        {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ,
      let jointF := outputJoint epsilon anchor timeF
        (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
      ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
        ENNReal.ofReal (‖yG - yF‖ ^ (-((d : ℝ) - 2))) *
          ∫⁻ wG : (Submodule.span ℝ
              {(outputNormal omega0 yF yG : Velocity d)})ᗮ,
            Q (jointF, outputJoint epsilon jointF.2.1.1 timeG
              (outputNormal omega0 yF yG) (yG + (wG : Velocity d)) yG)) =
    ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d,
      ENNReal.ofReal (‖yG - yF‖ ^ (-((d : ℝ) - 2))) *
        ∫⁻ wF : (Submodule.span ℝ
            {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ,
          let jointF := outputJoint epsilon anchor timeF
            (outputNormal omega0 anchor.2 yF) (yF + (wF : Velocity d)) yF
          ∫⁻ wG : (Submodule.span ℝ
              {(outputNormal omega0 yF yG : Velocity d)})ᗮ,
            Q (jointF, outputJoint epsilon jointF.2.1.1 timeG
              (outputNormal omega0 yF yG) (yG + (wG : Velocity d)) yG) := by
  let K := (Submodule.span ℝ {(outputNormal omega0 anchor.2 yF : Velocity d)})ᗮ
  let A : PhasePoint d := (anchor.1 - timeF • (yF - anchor.2), yF)
  let J : K → ContactJoint d := fun w => outputJoint epsilon anchor timeF
    (outputNormal omega0 anchor.2 yF) (yF + (w : Velocity d)) yF
  let profile : K × (ℝ × Velocity d) → ℝ≥0∞ := fun p =>
    ∫⁻ wG : (Submodule.span ℝ
        {(outputNormal omega0 yF p.2.2 : Velocity d)})ᗮ,
      Q (J p.1, outputJoint epsilon A p.2.1
        (outputNormal omega0 yF p.2.2) (p.2.2 + (wG : Velocity d)) p.2.2)
  have hp := measurable_second_output_profile epsilon anchor omega0 timeF yF hQ
  change Measurable profile at hp
  let weight : Velocity d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (‖y - yF‖ ^ (-((d : ℝ) - 2)))
  have hw : Measurable weight := by fun_prop
  have weighted : Measurable (fun p : K × (ℝ × Velocity d) =>
      weight p.2.2 * profile p) :=
    (hw.comp measurable_snd.snd).mul hp
  have reorder : Measurable (fun p : (K × ℝ) × Velocity d =>
      (p.1.1, (p.1.2, p.2))) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have uncurried := weighted.comp reorder
  have integrated := uncurried.lintegral_prod_right' (ν := (volume : Measure (Velocity d)))
  change (∫⁻ w : K, ∫⁻ time : ℝ, ∫⁻ y : Velocity d,
    weight y * profile (w, (time, y))) =
    ∫⁻ time : ℝ, ∫⁻ y : Velocity d, weight y * ∫⁻ w : K, profile (w, (time, y))
  calc
    _ = ∫⁻ time : ℝ, ∫⁻ w : K, ∫⁻ y : Velocity d,
        weight y * profile (w, (time, y)) :=
      lintegral_lintegral_swap integrated.aemeasurable
    _ = ∫⁻ time : ℝ, ∫⁻ y : Velocity d, ∫⁻ w : K,
        weight y * profile (w, (time, y)) := by
      apply lintegral_congr
      intro time
      have sectionCoordinates : Measurable (fun p : K × Velocity d =>
          (p.1, (time, p.2))) :=
        measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
      have sectionMeasurable := weighted.comp sectionCoordinates
      exact lintegral_lintegral_swap sectionMeasurable.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro time
      apply lintegral_congr
      intro y
      exact lintegral_const_mul' (weight y) (fun w : K => profile (w, (time, y)))
        ENNReal.ofReal_ne_top

end

end Boltzmann.Molecule.SerialOutputInnerTonelli
