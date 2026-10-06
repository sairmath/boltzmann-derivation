module

public import Boltzmann.HardSphere.ParameterizedPerpendicularProfile
public import Boltzmann.HardSphere.JointOutputNormalMeasurable
public import Boltzmann.Molecule.Definition73SlotZeroOutputJoint

/-!
# Joint measurability of the complete slot-zero output profile



Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 1,
printed pages 79--80, (9.31)--(9.33). The actual output joint retains
the original signed time, both ordered phase pairs and both position
shears. Its intrinsic perpendicular integral is jointly measurable in
arbitrary passive parameters, the signed time and the first output
velocity, even while the actual anchor and output normal vary.

The existing parameterized native-profile theorem supplies the genuine
fiber transport. The output normal is composed with its proved joint
measurability, including the equality diagonal. No measurable-family,
finite-profile, contact, source-law, dimension-positivity, radius-sign,
standard-Borel or prescribed-output conditional-law premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SlotZeroOutputProfileMeasurable

open MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open HardSphere.ActualOutputNormal HardSphere.NativePerpendicularProfile
open HardSphere.ParameterizedPerpendicularProfile HardSphere.JointOutputNormalMeasurable
open scoped ENNReal

noncomputable section

/-- The SAME complete joint test has a measurable native perpendicular
profile in its passive parameters, unchanged signed time and output velocity.
Only the actual anchor and whole test are assumed measurable. -/
theorem measurable_slotZero_output_profile
    {P : Type*} [MeasurableSpace P] {d : ℕ} (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d) (anchor : P → PhasePoint d)
    (measurableAnchor : Measurable anchor)
    {Q : P × ContactJoint d → ℝ≥0∞} (measurableQ : Measurable Q) :
    Measurable (fun p : P × (ℝ × Velocity d) =>
      ∫⁻ w : (Submodule.span ℝ
          {(outputNormal omega0 (anchor p.1).2 p.2.2 : Velocity d)})ᗮ,
        Q (p.1, outputJoint epsilon (anchor p.1) p.2.1
          (outputNormal omega0 (anchor p.1).2 p.2.2)
          (p.2.2 + (w : Velocity d)) p.2.2)) := by
  let J : (P × ℝ) ×
      (HardSphere.CollisionNormal d × Velocity d × Velocity d) → ℝ≥0∞ := fun p =>
    Q (p.1.1, outputJoint epsilon (anchor p.1.1) p.1.2 p.2.1 p.2.2.1 p.2.2.2)
  have coordinates : Measurable
      (fun p : (P × ℝ) × (HardSphere.CollisionNormal d × Velocity d × Velocity d) =>
        (anchor p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2)) :=
    (measurableAnchor.comp measurable_fst.fst).prodMk
      (measurable_fst.snd.prodMk
        (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)))
  have decoded := (measurable_outputJoint epsilon).comp coordinates
  have measurableJ : Measurable J :=
    measurableQ.comp (measurable_fst.fst.prodMk decoded)
  have integrated := measurable_parameterized_nativePerpendicularProfile measurableJ
  have velocityInput : Measurable
      (fun p : P × (ℝ × Velocity d) => ((anchor p.1).2, p.2.2)) :=
    (measurableAnchor.snd.comp measurable_fst).prodMk measurable_snd.snd
  have normals := (measurable_outputNormal_joint omega0).comp velocityInput
  have profileInput : Measurable
      (fun p : P × (ℝ × Velocity d) =>
        ((p.1, p.2.1), (outputNormal omega0 (anchor p.1).2 p.2.2, p.2.2))) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk
      (normals.prodMk measurable_snd.snd)
  have composed := integrated.comp profileInput
  simpa only [J, nativePerpendicularProfile, Function.comp_def] using composed

end

end Boltzmann.Molecule.SlotZeroOutputProfileMeasurable
