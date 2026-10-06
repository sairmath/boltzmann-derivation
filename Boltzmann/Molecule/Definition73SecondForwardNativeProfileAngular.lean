module

public import Boltzmann.Molecule.Definition73CrossBottomForwardAngularSource
public import Boltzmann.Molecule.Definition73SlotZeroOutputProfileMeasurable

/-!
# The actual second C source with the complete first-output profile



Locked arXiv:2408.07818v3, P9.3(2) Case2, printed80--81, (9.36)--(9.37).
The entire two-joint test is kept. The first output contact is reconstructed
from the second actual top-first shared phase, the original first velocity
and signed time. Its intrinsic perpendicular profile and velocity weight
are jointly measurable by the existing actual-output profile theorem.
Only then is the genuine second forward C source changed to its original
second-bottom phase, first-bottom velocity, signed time and paper eta.
The positive flux and unnormalized epsilon^(d-1) sphere factor are retained.

This does not assume a profile measurability or source identity, condition
an ambient AE law on a singular slice, or establish a physical Delta limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SecondForwardNativeProfileAngular

open MeasureTheory ProbabilityTheory FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCCrossBottomResidual HardSphere.ActualOutputNormal
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The second actual forward source is angularized only after forming
the complete first-contact profile; its measurability is derived. -/
theorem lintegral_forward_profile_eq_angular
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (velocity : Velocity d) (timeF : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    let P : ContactJoint d → ℝ≥0∞ := fun jointG =>
      let shared := jointG.2.2.1
      let anchor : PhasePoint d :=
        (shared.1 + timeF • (shared.2 - velocity), velocity)
      ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
        ∫⁻ w : (Submodule.span ℝ
            {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
          Q (outputJoint epsilon anchor timeF
            (outputNormal omega0 velocity shared.2)
            (shared.2 + (w : Velocity d)) shared.2, jointG)
    (∫⁻ pair : PhasePoint d × PhasePoint d, ∫⁻ output,
      P (output.1, (pair, output.2))
        ∂definition73RegularContactKernel d .C (epsilon, pair)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ z7 : PhasePoint d, ∫⁻ v6 : Velocity d, ∫⁻ timeG : ℝ,
          ∫⁻ eta : HardSphere.CollisionNormal d,
            ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
              P (forwardJoint epsilon z7 timeG eta v6)
            ∂HardSphere.collisionSphereMeasure d := by
  let anchor : ContactJoint d → PhasePoint d := fun jointG =>
    (jointG.2.2.1.1 + timeF • (jointG.2.2.1.2 - velocity), velocity)
  let P : ContactJoint d → ℝ≥0∞ := fun jointG =>
    ENNReal.ofReal (‖jointG.2.2.1.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
      ∫⁻ w : (Submodule.span ℝ
          {(outputNormal omega0 velocity jointG.2.2.1.2 : Velocity d)})ᗮ,
        Q (outputJoint epsilon (anchor jointG) timeF
          (outputNormal omega0 velocity jointG.2.2.1.2)
          (jointG.2.2.1.2 + (w : Velocity d)) jointG.2.2.1.2, jointG)
  have anchorMeasurable : Measurable anchor := by dsimp only [anchor]; fun_prop
  have swappedTest : Measurable (fun p : ContactJoint d × ContactJoint d =>
      Q (p.2, p.1)) := hQ.comp measurable_swap
  have profileMeasurable :=
    SlotZeroOutputProfileMeasurable.measurable_slotZero_output_profile
      epsilon omega0 anchor anchorMeasurable swappedTest
  have coordinatesMeasurable : Measurable (fun jointG : ContactJoint d =>
      (jointG, (timeF, jointG.2.2.1.2))) := by fun_prop
  have nativeMeasurable := profileMeasurable.comp coordinatesMeasurable
  have weightMeasurable : Measurable (fun jointG : ContactJoint d =>
      ENNReal.ofReal (‖jointG.2.2.1.2 - velocity‖ ^ (-((d : ℝ) - 2)))) := by
    fun_prop
  have hP : Measurable P := weightMeasurable.mul nativeMeasurable
  letI : IsSFiniteKernel (definition73RegularContactKernel d .C) :=
    isSFiniteKernel_definition73RegularContactKernel d .C
  let kernel := (definition73RegularContactKernel d .C).comap
    (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
    (measurable_const.prodMk measurable_id)
  have testMeasurable : Measurable
      (fun p : (PhasePoint d × PhasePoint d) ×
          (ℝ × (PhasePoint d × PhasePoint d)) =>
        P (p.2.1, (p.1, p.2.2))) := hP.comp (by fun_prop)
  have sourceMeasurable : Measurable (fun pair : PhasePoint d × PhasePoint d =>
      ∫⁻ output, P (output.1, (pair, output.2))
        ∂definition73RegularContactKernel d .C (epsilon, pair)) := by
    simpa only [kernel, Kernel.comap_apply] using
      testMeasurable.lintegral_kernel_prod_right' (κ := kernel)
  change (∫⁻ pair : PhasePoint d × PhasePoint d, ∫⁻ output,
    P (output.1, (pair, output.2))
      ∂definition73RegularContactKernel d .C (epsilon, pair)) = _
  calc
    _ = ∫⁻ z7 : PhasePoint d, ∫⁻ z6 : PhasePoint d, ∫⁻ output,
        P (output.1, ((z6, z7), output.2))
          ∂definition73RegularContactKernel d .C (epsilon, (z6, z7)) :=
      lintegral_prod_symm _ sourceMeasurable.aemeasurable
    _ = ∫⁻ z7 : PhasePoint d, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ v6 : Velocity d, ∫⁻ timeG : ℝ, ∫⁻ eta : HardSphere.CollisionNormal d,
          ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
            P (forwardJoint epsilon z7 timeG eta v6)
          ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro z7
      exact CrossBottomForwardAngularSource.lintegral_phase_forward_eq_angular hd he z7 hP
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end

end Boltzmann.Molecule.SecondForwardNativeProfileAngular
