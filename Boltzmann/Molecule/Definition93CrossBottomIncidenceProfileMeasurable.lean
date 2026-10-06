module

public import Boltzmann.Molecule.Definition93OpposedCCCrossBottomResidual
public import Boltzmann.Molecule.Definition73SlotZeroOutputProfileMeasurable
public import Boltzmann.HardSphere.NativePerpendicularSphereProfile

/-!
# Joint measurability of the actual cross-bottom incidence profile


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.39)--(9.40). Both original boundary phases, both signed clocks and
the remaining normal velocity coordinate vary jointly. The complete
first-output and second-forward joints remain inside the SAME test.
The first intrinsic perpendicular volume and the varying native height
sphere are transported by their already proved measurable profiles.

The strict radial cutoff is a measurable indicator. The exact native
height factor, inverse clock-gap power, positive normal flux and first
velocity power are retained. All coordinates are total, including the
clock diagonal; no nonzero-clock, radius-sign, dimension, finite-profile,
Jacobian, source, alignment or prescribed-boundary premise is required.
This proves measurability only, not a source or marginal identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CrossBottomIncidenceProfileMeasurable

open MeasureTheory FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCCrossBottomResidual HardSphere.ActualOutputNormal
open HardSphere.JointOutputNormalMeasurable HardSphere.NativeSphereExactHeightLaw
open HardSphere.NativePerpendicularSphereProfile
open scoped ENNReal

noncomputable section

private theorem measurable_first_profile {d : ℕ} (epsilon : ℝ)
    (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun p : (PhasePoint d × ℝ) × ContactJoint d =>
      let shared := p.2.2.2.1
      ENNReal.ofReal (‖shared.2 - p.1.1.2‖ ^ (-((d : ℝ) - 2))) *
        ∫⁻ w : (Submodule.span ℝ
            {(outputNormal omega0 p.1.1.2 shared.2 : Velocity d)})ᗮ,
          Q (outputJoint epsilon p.1.1 p.1.2
            (outputNormal omega0 p.1.1.2 shared.2)
            (shared.2 + (w : Velocity d)) shared.2, p.2)) := by
  let anchor : (PhasePoint d × ℝ) × ContactJoint d → PhasePoint d := fun p => p.1.1
  have hAnchor : Measurable anchor := measurable_fst.fst
  have hTest : Measurable (fun p : ((PhasePoint d × ℝ) × ContactJoint d) ×
      ContactJoint d => Q (p.2, p.1.2)) :=
    hQ.comp (measurable_snd.prodMk measurable_fst.snd)
  have native := SlotZeroOutputProfileMeasurable.measurable_slotZero_output_profile
    epsilon omega0 anchor hAnchor hTest
  have hInput : Measurable (fun p : (PhasePoint d × ℝ) × ContactJoint d =>
      (p, (p.1.2, p.2.2.2.1.2))) := by fun_prop
  have composed := native.comp hInput
  have hWeight : Measurable (fun p : (PhasePoint d × ℝ) × ContactJoint d =>
      ENNReal.ofReal (‖p.2.2.2.1.2 - p.1.1.2‖ ^ (-((d : ℝ) - 2)))) := by
    fun_prop
  exact hWeight.mul composed

private theorem measurable_forward_joint {d : ℕ} (epsilon : ℝ) :
    Measurable (fun p : (PhasePoint d × ℝ) ×
        (HardSphere.CollisionNormal d × Velocity d) =>
      forwardJoint epsilon p.1.1 p.1.2 p.2.1 p.2.2) := by
  let bottom : (PhasePoint d × ℝ) × (HardSphere.CollisionNormal d × Velocity d) →
      PhasePoint d × PhasePoint d := fun p =>
    ((p.1.1.1 - p.1.2 • (p.2.2 - p.1.1.2) - epsilon • (p.2.1 : Velocity d),
      p.2.2), p.1.1)
  have hBottom : Measurable bottom := by dsimp only [bottom]; fun_prop
  have hInput : Measurable (fun p : (PhasePoint d × ℝ) ×
      (HardSphere.CollisionNormal d × Velocity d) => (p.1.2, bottom p)) :=
    measurable_fst.snd.prodMk hBottom
  have hOutput := (continuous_definition73SerialOutput .C epsilon).measurable.comp hInput
  exact measurable_fst.snd.prodMk (hBottom.prodMk hOutput)

/-- The literal native incidence profile is jointly measurable in
`(((z1,z7),(timeF,timeG)),alpha)`, retaining the full two-joint test. -/
theorem measurable_boundary_incidence_profile
    {d : ℕ} (epsilon : ℝ) (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun p : ((PhasePoint d × PhasePoint d) × (ℝ × ℝ)) × ℝ =>
      let z1 := p.1.1.1
      let z7 := p.1.1.2
      let timeF := p.1.2.1
      let timeG := p.1.2.2
      let alpha := p.2
      let zeta := z7.1 - z1.1 + timeF • (z7.2 - z1.2)
      if epsilon < ‖zeta‖ then
        (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
          (ENNReal.ofReal (max alpha 0) *
            (ENNReal.ofReal (‖zeta‖⁻¹) *
              ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
                ∫⁻ theta : Metric.sphere
                    (0 : (Submodule.span ℝ
                      {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
                  let eta := heightChart (outputNormal omega0 0 zeta)
                    (epsilon / ‖zeta‖) theta
                  let sigma := (timeF - timeG)⁻¹ •
                    (epsilon • (eta : Velocity d) - zeta)
                  let jointG := forwardJoint epsilon z7 timeG eta
                    (z7.2 + alpha • (eta : Velocity d) + sigma)
                  let shared := jointG.2.2.1
                  (ENNReal.ofReal (‖shared.2 - z1.2‖ ^ (-((d : ℝ) - 2))) *
                    ∫⁻ w : (Submodule.span ℝ
                        {(outputNormal omega0 z1.2 shared.2 : Velocity d)})ᗮ,
                      Q (outputJoint epsilon z1 timeF
                        (outputNormal omega0 z1.2 shared.2)
                        (shared.2 + (w : Velocity d)) shared.2, jointG))
                  ∂((volume : Measure (Submodule.span ℝ
                    {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)))
      else 0) := by
  let P := ((PhasePoint d × PhasePoint d) × (ℝ × ℝ)) × ℝ
  let zeta : P → Velocity d := fun p =>
    p.1.1.2.1 - p.1.1.1.1 + p.1.2.1 • (p.1.1.2.2 - p.1.1.1.2)
  have hZeta : Measurable zeta := by dsimp only [zeta, P]; fun_prop
  let sigma : P × (HardSphere.CollisionNormal d × ℝ × HardSphere.CollisionNormal d) →
      Velocity d := fun p =>
    (p.1.1.2.1 - p.1.1.2.2)⁻¹ • (epsilon • (p.2.2.2 : Velocity d) - zeta p.1)
  have hSigma : Measurable sigma := by dsimp only [sigma, P]; fun_prop
  let forward : P × (HardSphere.CollisionNormal d × ℝ × HardSphere.CollisionNormal d) →
      ContactJoint d := fun p =>
    forwardJoint epsilon p.1.1.1.2 p.1.1.2.2 p.2.2.2
      (p.1.1.1.2.2 + p.1.2 • (p.2.2.2 : Velocity d) + sigma p)
  have hForwardInput : Measurable
      (fun p : P × (HardSphere.CollisionNormal d × ℝ × HardSphere.CollisionNormal d) =>
        ((p.1.1.1.2, p.1.1.2.2),
          (p.2.2.2, p.1.1.1.2.2 + p.1.2 • (p.2.2.2 : Velocity d) + sigma p))) := by
    dsimp only [P]
    fun_prop
  have forwardComposed := (measurable_forward_joint epsilon).comp hForwardInput
  have hForward : Measurable forward := forwardComposed
  have hFirstInput : Measurable
      (fun p : P × (HardSphere.CollisionNormal d × ℝ × HardSphere.CollisionNormal d) =>
        ((p.1.1.1.1, p.1.1.2.1), forward p)) :=
    (measurable_fst.fst.fst.fst.prodMk measurable_fst.fst.snd.fst).prodMk hForward
  let J : P × (HardSphere.CollisionNormal d × ℝ × HardSphere.CollisionNormal d) →
      ℝ≥0∞ := fun p =>
    let jointG := forward p
    let shared := jointG.2.2.1
    ENNReal.ofReal (‖shared.2 - p.1.1.1.1.2‖ ^ (-((d : ℝ) - 2))) *
      ∫⁻ w : (Submodule.span ℝ
          {(outputNormal omega0 p.1.1.1.1.2 shared.2 : Velocity d)})ᗮ,
        Q (outputJoint epsilon p.1.1.1.1 p.1.1.2.1
          (outputNormal omega0 p.1.1.1.1.2 shared.2)
          (shared.2 + (w : Velocity d)) shared.2, jointG)
  have firstComposed := (measurable_first_profile epsilon omega0 hQ).comp hFirstInput
  have hJ : Measurable J := firstComposed
  have heightProfile := measurable_parameterized_heightProfile hJ
  have hNormalInput : Measurable (fun p : P => ((0 : Velocity d), zeta p)) :=
    measurable_const.prodMk hZeta
  have hNormal := (measurable_outputNormal_joint omega0).comp hNormalInput
  have hHeight : Measurable (fun p : P => epsilon / ‖zeta p‖) := by fun_prop
  have hHeightInput : Measurable (fun p : P =>
      (p, (outputNormal omega0 0 (zeta p), epsilon / ‖zeta p‖))) :=
    measurable_id.prodMk (hNormal.prodMk hHeight)
  have sphereComposed := heightProfile.comp hHeightInput
  have hGap : Measurable (fun p : P =>
      (ENNReal.ofReal (|p.1.2.1 - p.1.2.2| ^ (d - 1)))⁻¹) := by
    dsimp only [P]
    fun_prop
  have hFlux : Measurable (fun p : P => ENNReal.ofReal (max p.2 0)) := by
    dsimp only [P]
    fun_prop
  have hRadial : Measurable (fun p : P =>
      ENNReal.ofReal (‖zeta p‖⁻¹) *
        ENNReal.ofReal ((1 - (epsilon / ‖zeta p‖) ^ 2) ^ (((d : ℝ) - 3) / 2))) := by
    fun_prop
  have weighted := hGap.mul (hFlux.mul (hRadial.mul sphereComposed))
  have hCutoff : MeasurableSet {p : P | epsilon < ‖zeta p‖} :=
    measurableSet_lt measurable_const hZeta.norm
  exact Measurable.ite hCutoff weighted measurable_const

end

end Boltzmann.Molecule.CrossBottomIncidenceProfileMeasurable
