module

public import Boltzmann.Molecule.NativePositionResidualReadback
public import Boltzmann.HardSphere.NativePerpendicularSphereProfile
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Complete two-partner tests on fixed native reference spheres


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.43)--(9.45). At the two original signed clocks and
relative velocities, both genuine native equators are transported to
fixed intrinsic reference spheres. The test retains both complete
output joints, and the second anchor is the first bottom SECOND phase.
The two radius factors, inverse displacement weights and both scalar
flux weights are unchanged. Direct sphere measurable equivalences avoid
extending a collision-normal test to nonunit ambient vectors.

The literal parameter carrier also gives joint measurability of this
actual paired test and its full weighted integrand, including the zero
displacements and reflection poles. No globally continuous or smooth
frame, finite profile, contact, alignment or source law is assumed.

This is the bounded inner-sphere source substitution prerequisite. The
four disjoint hemisphere partition, the subsequent clock/flux Tonelli
reordering and native velocity shear are not asserted here. In
particular no physical fixed-boundary conditional law is identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeTwoPartnerFixedFrameSource

open MeasureTheory HardSphere MeasurableNormalReflection ActualOutputNormal
open NativePerpendicularSphereProfile NativePositionResidualReadback
open FixedTopContactSurface SlotZeroOutputJoint
open scoped ENNReal

noncomputable section

/-- The literal carrier is anchor, both signed clocks, both relative
velocities, both fixed native sphere vectors, then both scalar fluxes. -/
abbrev FixedFrameParameters {d : ℕ} (refF refG : CollisionNormal d) :=
  PhasePoint d × (ℝ × ℝ) × (Velocity d × Velocity d) ×
    (Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1 ×
      Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1) × (ℝ × ℝ)

/-- Both complete actual output joints in these literal coordinates.
The dependent second contact uses the first bottom-second phase. -/
def fixedFrameJoints {d : ℕ} (epsilon : ℝ) (n0 refF refG : CollisionNormal d)
    (p : FixedFrameParameters refF refG) : ContactJoint d × ContactJoint d :=
  let omegaF := frameNormal n0 refF p.2.2.1.1 p.2.2.2.1.1
  let omegaG := frameNormal n0 refG p.2.2.1.2 p.2.2.2.1.2
  let first := outputJoint epsilon p.1 p.2.1.1 omegaF
    (p.1.2 + p.2.2.2.2.1 • (omegaF : Velocity d) + p.2.2.1.1)
    (p.1.2 + p.2.2.2.2.1 • (omegaF : Velocity d))
  let second := outputJoint epsilon first.2.1.2 p.2.1.2 omegaG
    (first.2.1.2.2 + p.2.2.2.2.2 • (omegaG : Velocity d) + p.2.2.1.2)
    (first.2.1.2.2 + p.2.2.2.2.2 • (omegaG : Velocity d))
  (first, second)

private theorem measurable_frameNormal {d : ℕ} (n0 nref : CollisionNormal d) :
    Measurable (fun p : Velocity d ×
        Metric.sphere (0 : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) 1 =>
      frameNormal n0 nref p.1 p.2) := by
  have normal : Measurable (fun p : Velocity d ×
      Metric.sphere (0 : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) 1 =>
      outputNormal n0 0 p.1) :=
    (measurable_outputNormal n0 (0 : Velocity d)).comp measurable_fst
  have vector : Measurable (fun p : Velocity d ×
      Metric.sphere (0 : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) 1 =>
      ((p.2 : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) : Velocity d)) := by
    fun_prop
  have ambient := (measurable_normalReflection nref).comp (normal.prodMk vector)
  exact ambient.subtype_mk

set_option maxHeartbeats 800000 in
private theorem measurable_fixedFrameJoints {d : ℕ}
    (epsilon : ℝ) (n0 refF refG : CollisionNormal d) :
    Measurable (fixedFrameJoints epsilon n0 refF refG) := by
  let omegaF := fun p : FixedFrameParameters refF refG =>
    frameNormal n0 refF p.2.2.1.1 p.2.2.2.1.1
  let omegaG := fun p : FixedFrameParameters refF refG =>
    frameNormal n0 refG p.2.2.1.2 p.2.2.2.1.2
  have inputF : Measurable (fun p : FixedFrameParameters refF refG =>
      (p.2.2.1.1, p.2.2.2.1.1)) := by fun_prop
  have inputG : Measurable (fun p : FixedFrameParameters refF refG =>
      (p.2.2.1.2, p.2.2.2.1.2)) := by fun_prop
  have normalFComposed := (measurable_frameNormal n0 refF).comp inputF
  have normalGComposed := (measurable_frameNormal n0 refG).comp inputG
  have normalF : Measurable omegaF := normalFComposed
  have normalG : Measurable omegaG := normalGComposed
  have vectorF : Measurable (fun p => (omegaF p : Velocity d)) :=
    measurable_subtype_coe.comp normalF
  have vectorG : Measurable (fun p => (omegaG p : Velocity d)) :=
    measurable_subtype_coe.comp normalG
  have anchorVelocity : Measurable (fun p : FixedFrameParameters refF refG => p.1.2) := by
    fun_prop
  have scalarF : Measurable (fun p : FixedFrameParameters refF refG => p.2.2.2.2.1) := by
    fun_prop
  have scalarG : Measurable (fun p : FixedFrameParameters refF refG => p.2.2.2.2.2) := by
    fun_prop
  have relativeF : Measurable (fun p : FixedFrameParameters refF refG => p.2.2.1.1) := by
    fun_prop
  have relativeG : Measurable (fun p : FixedFrameParameters refF refG => p.2.2.1.2) := by
    fun_prop
  have outputF := anchorVelocity.add (scalarF.smul vectorF)
  have partnerF := outputF.add relativeF
  let first := fun p : FixedFrameParameters refF refG =>
    outputJoint epsilon p.1 p.2.1.1 (omegaF p)
      (p.1.2 + p.2.2.2.2.1 • (omegaF p : Velocity d) + p.2.2.1.1)
      (p.1.2 + p.2.2.2.2.1 • (omegaF p : Velocity d))
  have firstInputMeasurable :=
    measurable_fst.prodMk (measurable_snd.fst.fst.prodMk
      (normalF.prodMk (partnerF.prodMk outputF)))
  have firstComposed := (measurable_outputJoint epsilon).comp firstInputMeasurable
  have firstMeasurable : Measurable first := firstComposed
  have anchorG := firstMeasurable.snd.fst.snd
  have outputG := anchorG.snd.add (scalarG.smul vectorG)
  have partnerG := outputG.add relativeG
  let second := fun p : FixedFrameParameters refF refG =>
    outputJoint epsilon (first p).2.1.2 p.2.1.2 (omegaG p)
      ((first p).2.1.2.2 + p.2.2.2.2.2 • (omegaG p : Velocity d) + p.2.2.1.2)
      ((first p).2.1.2.2 + p.2.2.2.2.2 • (omegaG p : Velocity d))
  have secondInputMeasurable :=
    anchorG.prodMk (measurable_snd.fst.snd.prodMk
      (normalG.prodMk (partnerG.prodMk outputG)))
  have secondComposed := (measurable_outputJoint epsilon).comp secondInputMeasurable
  have secondMeasurable : Measurable second := secondComposed
  exact firstMeasurable.prodMk secondMeasurable

/-- Joint measurability of the SAME complete paired test, and of the
entire integrand with both original radius, inverse-norm and scalar-flux
weights. No measurability or finiteness of an integrated profile is assumed. -/
theorem measurable_fixedFrame_test_and_weighted_test {d : ℕ}
    (epsilon : ℝ) (n0 refF refG : CollisionNormal d)
    {J : ContactJoint d × ContactJoint d → ℝ≥0∞} (hJ : Measurable J) :
    Measurable (fun p : FixedFrameParameters refF refG =>
      J (fixedFrameJoints epsilon n0 refF refG p)) ∧
    Measurable (fun p : FixedFrameParameters refF refG =>
      ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        ENNReal.ofReal (‖p.2.2.1.1‖⁻¹) * ENNReal.ofReal (‖p.2.2.1.2‖⁻¹) *
        ENNReal.ofReal p.2.2.2.2.1 * ENNReal.ofReal p.2.2.2.2.2 *
        J (fixedFrameJoints epsilon n0 refF refG p)) := by
  have tested := hJ.comp (measurable_fixedFrameJoints epsilon n0 refF refG)
  refine ⟨tested, ?_⟩
  have weights : Measurable (fun p : FixedFrameParameters refF refG =>
      ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
        ENNReal.ofReal (‖p.2.2.1.1‖⁻¹) * ENNReal.ofReal (‖p.2.2.1.2‖⁻¹) *
        ENNReal.ofReal p.2.2.2.2.1 * ENNReal.ofReal p.2.2.2.2.2) := by
    fun_prop
  exact weights.mul tested

/-- Exact inner transport of both native equators to fixed reference
spheres, preserving every actual joint coordinate and every displayed
weight. The test may be arbitrary, nonmeasurable or infinite: the two
sphere transports are genuine measurable equivalences. -/
theorem lintegral_two_equators_eq_fixed_frames {d : ℕ}
    (epsilon : ℝ) (n0 refF refG : CollisionNormal d) (anchor : PhasePoint d)
    (timeF timeG : ℝ) (uF uG : Velocity d)
    (J : ContactJoint d × ContactJoint d → ℝ≥0∞) :
    let c := ENNReal.ofReal (epsilon ^ (d - 1))
    let coefficient := c * c * ENNReal.ofReal (‖uF‖⁻¹) * ENNReal.ofReal (‖uG‖⁻¹)
    coefficient *
      (∫⁻ thetaF : Metric.sphere
          (0 : (Submodule.span ℝ {(outputNormal n0 0 uF : Velocity d)})ᗮ) 1,
        let omegaF : CollisionNormal d :=
          ⟨((thetaF : (Submodule.span ℝ
            {(outputNormal n0 0 uF : Velocity d)})ᗮ) : Velocity d), by
            simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
              using thetaF.property⟩
        ∫⁻ a : ℝ, ENNReal.ofReal a *
          (∫⁻ thetaG : Metric.sphere
              (0 : (Submodule.span ℝ {(outputNormal n0 0 uG : Velocity d)})ᗮ) 1,
            let omegaG : CollisionNormal d :=
              ⟨((thetaG : (Submodule.span ℝ
                {(outputNormal n0 0 uG : Velocity d)})ᗮ) : Velocity d), by
                simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
                  using thetaG.property⟩
            ∫⁻ b : ℝ, ENNReal.ofReal b *
              (let first := outputJoint epsilon anchor timeF omegaF
                (anchor.2 + a • (omegaF : Velocity d) + uF)
                (anchor.2 + a • (omegaF : Velocity d))
               J (first, outputJoint epsilon first.2.1.2 timeG omegaG
                 (first.2.1.2.2 + b • (omegaG : Velocity d) + uG)
                 (first.2.1.2.2 + b • (omegaG : Velocity d))))
              ∂(volume : Measure ℝ)
            ∂((volume : Measure
              (Submodule.span ℝ {(outputNormal n0 0 uG : Velocity d)})ᗮ).toSphere))
          ∂(volume : Measure ℝ)
        ∂((volume : Measure
          (Submodule.span ℝ {(outputNormal n0 0 uF : Velocity d)})ᗮ).toSphere)) =
      coefficient *
        (∫⁻ thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1,
          ∫⁻ a : ℝ, ENNReal.ofReal a *
            (∫⁻ thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1,
              ∫⁻ b : ℝ, ENNReal.ofReal b *
                J (fixedFrameJoints epsilon n0 refF refG
                  (anchor, (timeF, timeG), (uF, uG), (thetaF, thetaG), (a, b)))
                ∂(volume : Measure ℝ)
              ∂((volume : Measure (Submodule.span ℝ {(refG : Velocity d)})ᗮ).toSphere))
            ∂(volume : Measure ℝ)
          ∂((volume : Measure (Submodule.span ℝ {(refF : Velocity d)})ᗮ).toSphere)) := by
  let nF := outputNormal n0 0 uF
  let nG := outputNormal n0 0 uG
  let eF := perpendicularSphereReflection refF nF
  let eG := perpendicularSphereReflection refG nG
  let test := fun
      (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(nF : Velocity d)})ᗮ) 1)
      (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(nG : Velocity d)})ᗮ) 1)
      (a b : ℝ) =>
    let omegaF : CollisionNormal d :=
      ⟨((thetaF : (Submodule.span ℝ {(nF : Velocity d)})ᗮ) : Velocity d), by
        simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
          using thetaF.property⟩
    let omegaG : CollisionNormal d :=
      ⟨((thetaG : (Submodule.span ℝ {(nG : Velocity d)})ᗮ) : Velocity d), by
        simpa only [Metric.mem_sphere, dist_zero_right, Submodule.norm_coe]
          using thetaG.property⟩
    let first := outputJoint epsilon anchor timeF omegaF
      (anchor.2 + a • (omegaF : Velocity d) + uF)
      (anchor.2 + a • (omegaF : Velocity d))
    J (first, outputJoint epsilon first.2.1.2 timeG omegaG
      (first.2.1.2.2 + b • (omegaG : Velocity d) + uG)
      (first.2.1.2.2 + b • (omegaG : Velocity d)))
  dsimp only
  apply congrArg (fun value : ℝ≥0∞ =>
    ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
      ENNReal.ofReal (‖uF‖⁻¹) * ENNReal.ofReal (‖uG‖⁻¹) * value)
  change (∫⁻ thetaF, ∫⁻ a : ℝ, ENNReal.ofReal a *
      (∫⁻ thetaG, ∫⁻ b : ℝ, ENNReal.ofReal b * test thetaF thetaG a b
        ∂(volume : Measure ℝ)
        ∂((volume : Measure (Submodule.span ℝ {(nG : Velocity d)})ᗮ).toSphere))
      ∂(volume : Measure ℝ)
      ∂((volume : Measure (Submodule.span ℝ {(nF : Velocity d)})ᗮ).toSphere)) = _
  rw [MeasurePreserving.lintegral_map_equiv
    (fun thetaF => ∫⁻ a : ℝ, ENNReal.ofReal a *
      (∫⁻ thetaG, ∫⁻ b : ℝ, ENNReal.ofReal b * test thetaF thetaG a b
        ∂(volume : Measure ℝ)
        ∂((volume : Measure (Submodule.span ℝ {(nG : Velocity d)})ᗮ).toSphere))
      ∂(volume : Measure ℝ)) eF
    (measurePreserving_perpendicularSphereReflection refF nF)]
  apply lintegral_congr
  intro thetaF
  apply lintegral_congr
  intro a
  apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal a * value)
  exact MeasurePreserving.lintegral_map_equiv
    (fun thetaG => ∫⁻ b : ℝ, ENNReal.ofReal b * test (eF thetaF) thetaG a b
      ∂(volume : Measure ℝ)) eG
    (measurePreserving_perpendicularSphereReflection refG nG)

end

end Boltzmann.Molecule.NativeTwoPartnerFixedFrameSource
