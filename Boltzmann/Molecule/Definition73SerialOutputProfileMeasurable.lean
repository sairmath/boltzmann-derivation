module

public import Boltzmann.Molecule.Definition73SlotZeroOutputProfileMeasurable

/-!
# Joint measurability of both actual serial output profiles



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1,
printed pages 79--80, (9.31)--(9.33). Both actual output joints remain
in the SAME complete test. The second anchor is the first bottom-first
phase, with its signed-time position shear. Its explicit value depends
on the original anchor, first time and first output, not on the first
perpendicular variable. Both native perpendicular integrals are retained.

Applying the proved one-contact profile theorem twice derives joint
measurability in arbitrary passive parameters, both original signed
times and both output velocities. Only the original anchor and whole
test are assumed measurable. No finite-profile, measurable-family,
contact, source-law, dimension/radius positivity, standard-Borel or
prescribed-output conditional-measure premise is introduced. This does
not itself reorder any clock or output integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SerialOutputProfileMeasurable

open MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open SlotZeroOutputProfileMeasurable HardSphere.ActualOutputNormal
open scoped ENNReal

noncomputable section

/-- The literal double native perpendicular profile is measurable in
`(p, ((timeF, timeG), (yF, yG)))`. Both full original output joints and
the actual dependent second anchor occur in the unchanged test. -/
theorem measurable_serial_output_profile
    {P : Type*} [MeasurableSpace P] {d : ℕ} (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d) (anchor : P → PhasePoint d)
    (measurableAnchor : Measurable anchor)
    {Q : P × (ContactJoint d × ContactJoint d) → ℝ≥0∞}
    (measurableQ : Measurable Q) :
    Measurable (fun p : P × ((ℝ × ℝ) × (Velocity d × Velocity d)) =>
      let firstAnchor := anchor p.1
      let secondAnchor : PhasePoint d :=
        (firstAnchor.1 - p.2.1.1 • (p.2.2.1 - firstAnchor.2), p.2.2.1)
      ∫⁻ wF : (Submodule.span ℝ
          {(outputNormal omega0 firstAnchor.2 p.2.2.1 : Velocity d)})ᗮ,
        let jointF := outputJoint epsilon firstAnchor p.2.1.1
          (outputNormal omega0 firstAnchor.2 p.2.2.1)
          (p.2.2.1 + (wF : Velocity d)) p.2.2.1
        ∫⁻ wG : (Submodule.span ℝ
            {(outputNormal omega0 p.2.2.1 p.2.2.2 : Velocity d)})ᗮ,
          Q (p.1, (jointF, outputJoint epsilon secondAnchor p.2.1.2
            (outputNormal omega0 p.2.2.1 p.2.2.2)
            (p.2.2.2 + (wG : Velocity d)) p.2.2.2))) := by
  let secondAnchor : P × ContactJoint d → PhasePoint d := fun p => p.2.2.1.1
  have measurableSecondAnchor : Measurable secondAnchor := measurable_snd.snd.fst.fst
  let secondTest : (P × ContactJoint d) × ContactJoint d → ℝ≥0∞ :=
    fun p => Q (p.1.1, (p.1.2, p.2))
  have measurableSecondTest : Measurable secondTest :=
    measurableQ.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let inner : (P × ContactJoint d) × (ℝ × Velocity d) → ℝ≥0∞ := fun p =>
    ∫⁻ w : (Submodule.span ℝ
        {(outputNormal omega0 (secondAnchor p.1).2 p.2.2 : Velocity d)})ᗮ,
      secondTest (p.1, outputJoint epsilon (secondAnchor p.1) p.2.1
        (outputNormal omega0 (secondAnchor p.1).2 p.2.2)
        (p.2.2 + (w : Velocity d)) p.2.2)
  have innerMeasurable := measurable_slotZero_output_profile epsilon omega0
    secondAnchor measurableSecondAnchor measurableSecondTest
  have measurableInner : Measurable inner := innerMeasurable
  let outerTest : (P × (ℝ × Velocity d)) × ContactJoint d → ℝ≥0∞ :=
    fun p => inner ((p.1.1, p.2), p.1.2)
  have innerInput : Measurable
      (fun p : (P × (ℝ × Velocity d)) × ContactJoint d =>
        ((p.1.1, p.2), p.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have measurableOuterTest : Measurable outerTest := measurableInner.comp innerInput
  let outerAnchor : P × (ℝ × Velocity d) → PhasePoint d := fun p => anchor p.1
  have measurableOuterAnchor : Measurable outerAnchor := measurableAnchor.comp measurable_fst
  have outerMeasurable := measurable_slotZero_output_profile epsilon omega0
    outerAnchor measurableOuterAnchor measurableOuterTest
  have order : Measurable
      (fun p : P × ((ℝ × ℝ) × (Velocity d × Velocity d)) =>
        ((p.1, (p.2.1.2, p.2.2.2)), (p.2.1.1, p.2.2.1))) := by
    fun_prop
  have composed := outerMeasurable.comp order
  simpa only [outerAnchor, outerTest, inner, secondAnchor, secondTest,
    outputJoint, Function.comp_def] using composed

end

end Boltzmann.Molecule.SerialOutputProfileMeasurable
