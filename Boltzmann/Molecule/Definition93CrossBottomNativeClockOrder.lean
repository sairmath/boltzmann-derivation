module

public import Boltzmann.Molecule.Definition93OpposedCCCrossBottomResidual
public import Boltzmann.Molecule.Definition73SlotZeroOutputProfileMeasurable
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Clock order in the complete original cross-bottom native profile


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed pages 80--81,
(9.36)--(9.40). This is the inner velocity/second-clock block of the
existing normalized whole-source formula. Only those two ordinary native
integrations are exchanged. The actual second forward C joint, its shared
phase, the recovered first anchor, both signed clocks, positive flux,
first-velocity weight and complete two-joint test are unchanged.

Joint measurability follows from the actual first-output native profile
and the continuous original serial-output map. No profile measurability,
finite integral, different-clock, contact, source or ambient-AE premise is
supplied. The native perpendicular volume and collision-sphere measure
remain their original measures. This pure Tonelli identity is valid at
every fixed real radius, including the totalized nonpositive cases; it
does not assert a physical interpretation for those radii.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CrossBottomNativeClockOrder

open MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCCrossBottomResidual HardSphere.ActualOutputNormal
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem measurable_first_profile {d : ℕ} (epsilon : ℝ)
    (velocity : Velocity d) (timeF : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun jointG : ContactJoint d =>
      let shared := jointG.2.2.1
      let anchor : PhasePoint d :=
        (shared.1 + timeF • (shared.2 - velocity), velocity)
      ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
        ∫⁻ w : (Submodule.span ℝ
            {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
          Q (outputJoint epsilon anchor timeF
            (outputNormal omega0 velocity shared.2)
            (shared.2 + (w : Velocity d)) shared.2, jointG)) := by
  let anchor : ContactJoint d → PhasePoint d := fun jointG =>
    (jointG.2.2.1.1 + timeF • (jointG.2.2.1.2 - velocity), velocity)
  have anchorMeasurable : Measurable anchor := by
    dsimp only [anchor]
    fun_prop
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
  exact weightMeasurable.mul nativeMeasurable

private theorem measurable_forward_joint {d : ℕ} (epsilon : ℝ)
    (z7 : PhasePoint d) :
    Measurable (fun p : (Velocity d × ℝ) × HardSphere.CollisionNormal d =>
      forwardJoint epsilon z7 p.1.2 p.2 p.1.1) := by
  let bottom : (Velocity d × ℝ) × HardSphere.CollisionNormal d →
      PhasePoint d × PhasePoint d := fun p =>
    ((z7.1 - p.1.2 • (p.1.1 - z7.2) - epsilon • (p.2 : Velocity d), p.1.1), z7)
  have bottomMeasurable : Measurable bottom := by
    dsimp only [bottom]
    fun_prop
  have inputMeasurable : Measurable
      (fun p : (Velocity d × ℝ) × HardSphere.CollisionNormal d =>
        (p.1.2, bottom p)) := measurable_fst.snd.prodMk bottomMeasurable
  have outputMeasurable :=
    (continuous_definition73SerialOutput .C epsilon).measurable.comp inputMeasurable
  exact measurable_fst.snd.prodMk (bottomMeasurable.prodMk outputMeasurable)

/-- Exchange the original first-bottom velocity and second signed clock
in the complete native cross-bottom profile, using only measurable Q. -/
theorem lintegral_velocity_clock_eq_clock_velocity
    {d : ℕ} (epsilon : ℝ) (velocity : Velocity d) (timeF : ℝ)
    (z7 : PhasePoint d) (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ v6 : Velocity d, ∫⁻ timeG : ℝ, ∫⁻ eta : HardSphere.CollisionNormal d,
      let jointG := forwardJoint epsilon z7 timeG eta v6
      let shared := jointG.2.2.1
      let anchor : PhasePoint d :=
        (shared.1 + timeF • (shared.2 - velocity), velocity)
      ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
        (ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
          ∫⁻ w : (Submodule.span ℝ
              {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
            Q (outputJoint epsilon anchor timeF
              (outputNormal omega0 velocity shared.2)
              (shared.2 + (w : Velocity d)) shared.2, jointG))
      ∂HardSphere.collisionSphereMeasure d) =
      ∫⁻ timeG : ℝ, ∫⁻ v6 : Velocity d, ∫⁻ eta : HardSphere.CollisionNormal d,
        let jointG := forwardJoint epsilon z7 timeG eta v6
        let shared := jointG.2.2.1
        let anchor : PhasePoint d :=
          (shared.1 + timeF • (shared.2 - velocity), velocity)
        ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
          (ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
            ∫⁻ w : (Submodule.span ℝ
                {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
              Q (outputJoint epsilon anchor timeF
                (outputNormal omega0 velocity shared.2)
                (shared.2 + (w : Velocity d)) shared.2, jointG))
        ∂HardSphere.collisionSphereMeasure d := by
  let profile : ContactJoint d → ℝ≥0∞ := fun jointG =>
    let shared := jointG.2.2.1
    let anchor : PhasePoint d :=
      (shared.1 + timeF • (shared.2 - velocity), velocity)
    ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
      ∫⁻ w : (Submodule.span ℝ
          {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
        Q (outputJoint epsilon anchor timeF
          (outputNormal omega0 velocity shared.2)
          (shared.2 + (w : Velocity d)) shared.2, jointG)
  have profileMeasurable : Measurable profile :=
    measurable_first_profile epsilon velocity timeF omega0 hQ
  have composed := profileMeasurable.comp (measurable_forward_joint epsilon z7)
  have fluxMeasurable : Measurable
      (fun p : (Velocity d × ℝ) × HardSphere.CollisionNormal d =>
        ENNReal.ofReal (max (inner ℝ (p.1.1 - z7.2) (p.2 : Velocity d)) 0)) := by
    fun_prop
  have sphereProfile := (fluxMeasurable.mul composed).lintegral_prod_right'
    (ν := HardSphere.collisionSphereMeasure d)
  exact lintegral_lintegral_swap sphereProfile.aemeasurable

end

end Boltzmann.Molecule.CrossBottomNativeClockOrder
