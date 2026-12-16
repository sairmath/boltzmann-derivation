module

public import Boltzmann.Molecule.Definition93OpposedCCCrossBottomResidual
public import Boltzmann.Molecule.Definition73RegularContactPositionSurface
public import Boltzmann.HardSphere.SphereReflection

/-!
# Actual second-bottom anchored forward C source in paper normal coordinates



Locked arXiv:2408.07818v3, P9.3(2) Case 2, printed80--81,
(9.36)--(9.37). The literal second bottom phase z7 is held fixed.
The genuine regular C kernel, integrated over the first bottom position,
is represented using the original signed time and eta. Its actual
contact normal is -eta, so the incoming flux is max((v6-v7).eta,0).
The SAME complete joint test retains both bottom phases, both actual
top phases and the unchanged event time. The intrinsic collision-sphere
measure is not normalized; epsilon^(d-1) occurs exactly once.

No every-mixed-fixed conditional law, source replacement, event hypothesis,
coarea formula, physical indicator or unrestricted Delta is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CrossBottomForwardAngularSource

open MeasureTheory ProbabilityTheory FixedTopContactSurface
open OpposedCCCrossBottomResidual
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Native angular disintegration of the actual forward source at fixed
second bottom and fixed first velocity, with the whole original joint. -/
theorem lintegral_position_forward_eq_angular
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (z7 : PhasePoint d) (v6 : Velocity d)
    {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ x6 : Velocity d, ∫⁻ output,
      Q (output.1, ((((x6, v6), z7)), output.2))
        ∂definition73RegularContactKernel d .C (epsilon, ((x6, v6), z7))) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ timeG : ℝ, ∫⁻ eta : HardSphere.CollisionNormal d,
          ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
            Q (forwardJoint epsilon z7 timeG eta v6)
          ∂HardSphere.collisionSphereMeasure d := by
  let J := fun (timeG : ℝ) (radius : Velocity d) =>
    let z6 : PhasePoint d :=
      (radius - timeG • (v6 - z7.2) + z7.1, v6)
    (timeG, ((z6, z7), definition73SerialOutput .C epsilon (timeG, (z6, z7))))
  have hJ (timeG : ℝ) : Measurable (J timeG) := by
    have bottomMeasurable : Measurable (fun radius : Velocity d =>
        ((radius - timeG • (v6 - z7.2) + z7.1, v6), z7)) := by fun_prop
    exact measurable_const.prodMk (bottomMeasurable.prodMk
      ((continuous_definition73SerialOutput .C epsilon).measurable.comp
        (measurable_const.prodMk bottomMeasurable)))
  let H := fun (timeG : ℝ) (radius : Velocity d) =>
    ENNReal.ofReal (-min (inner ℝ (v6 - z7.2) radius / epsilon) 0) *
      Q (J timeG radius)
  have hH (timeG : ℝ) : Measurable (H timeG) := by
    apply Measurable.mul ?_ (hQ.comp (hJ timeG))
    fun_prop
  have surface := lintegral_definition73RegularContactKernel_position_surface
    hd he .C z7.1 v6 z7.2
    (hQ.comp (show Measurable
      (fun p : Velocity d × (ℝ × (PhasePoint d × PhasePoint d)) =>
        (p.2.1, (((p.1, v6), z7), p.2.2))) by fun_prop))
  change _ = ∫⁻ timeG : ℝ, ∫⁻ radius, H timeG radius
    ∂definition73RadialContactMeasure d epsilon at surface
  refine surface.trans ?_
  calc
    _ = ∫⁻ timeG : ℝ, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ eta : HardSphere.CollisionNormal d,
          ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
            Q (forwardJoint epsilon z7 timeG eta v6)
          ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro timeG
      rw [lintegral_definition73RadialContactMeasure epsilon (hH timeG)]
      apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      have angularMeasurable : Measurable
          (fun eta : HardSphere.CollisionNormal d =>
            H timeG (epsilon • (eta : Velocity d))) := (hH timeG).comp (by fun_prop)
      calc
        _ = ∫⁻ eta : HardSphere.CollisionNormal d,
            H timeG (epsilon • (HardSphere.collisionNormalNeg eta : Velocity d))
            ∂HardSphere.collisionSphereMeasure d :=
          (HardSphere.measurePreserving_collisionNormalNeg.lintegral_comp
            angularMeasurable).symm
        _ = _ := by
          apply lintegral_congr
          intro eta
          have joint : J timeG (epsilon • (HardSphere.collisionNormalNeg eta : Velocity d)) =
              forwardJoint epsilon z7 timeG eta v6 := by
            have position : epsilon • (HardSphere.collisionNormalNeg eta : Velocity d) -
                timeG • (v6 - z7.2) + z7.1 =
                z7.1 - timeG • (v6 - z7.2) - epsilon • (eta : Velocity d) := by
              change epsilon • (-(eta : Velocity d)) - _ + _ = _
              module
            simp only [J, forwardJoint, position]
          dsimp only [H]
          rw [joint]
          have quotient : inner ℝ (v6 - z7.2)
              (epsilon • (HardSphere.collisionNormalNeg eta : Velocity d)) / epsilon =
              -inner ℝ (v6 - z7.2) (eta : Velocity d) := by
            change inner ℝ (v6 - z7.2) (epsilon • (-(eta : Velocity d))) / epsilon = _
            rw [real_inner_smul_right, inner_neg_right]
            field_simp [he.ne']
          rw [quotient]
          have flux (a : ℝ) : -min (-a) 0 = max a 0 := by
            simpa only [neg_zero, neg_neg] using
              congrArg (fun x : ℝ => -x) (min_neg_neg a 0)
          rw [flux]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Integrating the first bottom with its native phase volume yields the
same complete angular joint law at every supplied second bottom phase. -/
theorem lintegral_phase_forward_eq_angular
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (z7 : PhasePoint d) {Q : ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ z6 : PhasePoint d, ∫⁻ output, Q (output.1, ((z6, z7), output.2))
      ∂definition73RegularContactKernel d .C (epsilon, (z6, z7))) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ v6 : Velocity d, ∫⁻ timeG : ℝ, ∫⁻ eta : HardSphere.CollisionNormal d,
          ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
            Q (forwardJoint epsilon z7 timeG eta v6)
          ∂HardSphere.collisionSphereMeasure d := by
  letI : IsSFiniteKernel (definition73RegularContactKernel d .C) :=
    isSFiniteKernel_definition73RegularContactKernel d .C
  let kernel := (definition73RegularContactKernel d .C).comap
    (fun z6 : PhasePoint d => (epsilon, (z6, z7))) (by fun_prop)
  have testMeasurable : Measurable
      (fun p : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
        Q (p.2.1, ((p.1, z7), p.2.2))) := hQ.comp (by fun_prop)
  have profileMeasurable : Measurable
      (fun z6 : PhasePoint d => ∫⁻ output, Q (output.1, ((z6, z7), output.2))
        ∂definition73RegularContactKernel d .C (epsilon, (z6, z7))) := by
    simpa only [kernel, Kernel.comap_apply] using
      testMeasurable.lintegral_kernel_prod_right' (κ := kernel)
  calc
    _ = ∫⁻ v6 : Velocity d, ∫⁻ x6 : Velocity d, ∫⁻ output,
        Q (output.1, (((x6, v6), z7), output.2))
          ∂definition73RegularContactKernel d .C (epsilon, ((x6, v6), z7)) :=
      lintegral_prod_symm _ profileMeasurable.aemeasurable
    _ = _ := by
      simp_rw [lintegral_position_forward_eq_angular hd he z7 _ hQ]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end

end Boltzmann.Molecule.CrossBottomForwardAngularSource
