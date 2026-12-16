module

public import Boltzmann.Molecule.Definition73SecondForwardNativeProfileAngular
public import Boltzmann.HardSphere.NativeNormalPerpendicularCoordinates
public import Boltzmann.HardSphere.NativeClockGapIncidence

/-!
# The complete second-forward profile in native incidence coordinates


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.37)--(9.40). The actual second C joint and complete first-output joint
remain inside the SAME test. Native normal/perpendicular coordinates
expose alpha and sigma; the proved clock-gap incidence law then changes
only (eta,sigma) to the ambient residual and its native height sphere.
The inverse clock-gap power occurs exactly once.

Both signed clocks, the original second bottom phase, and the recovered
first anchor are retained. All profile measurability is derived from the
complete measurable test using actual native perpendicular transport.
Infinite lower integrals are allowed. No source, residual-zero, coarea,
finite-profile, or prescribed-boundary conditional premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SecondForwardNativeProfileIncidence

open MeasureTheory Set FixedTopContactSurface SlotZeroOutputJoint
open OpposedCCCrossBottomResidual HardSphere.ActualOutputNormal
open HardSphere.NativeNormalPerpendicularCoordinates
open HardSphere.NativeSphereExactHeightLaw HardSphere.NativePerpendicularProfile
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem normal_shared_anchor_readback {d : ℕ} {epsilon : ℝ}
    (he : 0 < epsilon) (velocity : Velocity d) (timeF timeG : ℝ)
    (z7 : PhasePoint d) (eta : HardSphere.CollisionNormal d) (alpha : ℝ)
    (sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ) :
    let v6 := z7.2 + alpha • (eta : Velocity d) + (sigma : Velocity d)
    let shared := (forwardJoint epsilon z7 timeG eta v6).2.2.1
    inner ℝ (v6 - z7.2) (eta : Velocity d) = alpha ∧
      shared.1 + timeF • (shared.2 - velocity) =
        z7.1 + timeF • (z7.2 - velocity) -
          (epsilon • (eta : Velocity d) - (timeF - timeG) • (sigma : Velocity d)) := by
  let v6 := z7.2 + alpha • (eta : Velocity d) + (sigma : Velocity d)
  have scalar : inner ℝ (v6 - z7.2) (eta : Velocity d) = alpha := by
    have read := normalPerpendicularChart_symm_fst z7.2 eta
      (normalPerpendicularChart z7.2 eta (alpha, sigma))
    rw [MeasurableEquiv.symm_apply_apply, normalPerpendicularChart_apply] at read
    exact read.symm
  have shared : (forwardJoint epsilon z7 timeG eta v6).2.2.1 =
      (z7.1 - timeG •
        (v6 - inner ℝ (v6 - z7.2) (eta : Velocity d) • (eta : Velocity d) - z7.2) -
          epsilon • (eta : Velocity d),
        v6 - inner ℝ (v6 - z7.2) (eta : Velocity d) • (eta : Velocity d)) :=
    congrArg (fun joint : ContactJoint d => joint.2.2.1)
      (forwardJoint_readback he z7 timeG eta v6).2
  have velocityRead : v6 - alpha • (eta : Velocity d) = z7.2 + (sigma : Velocity d) := by
    dsimp only [v6]
    module
  rw [scalar, velocityRead] at shared
  refine ⟨scalar, ?_⟩
  rw [shared]
  dsimp only
  module

private theorem measurable_incidence_test {d : ℕ} (epsilon : ℝ)
    (velocity : Velocity d) (timeF timeG : ℝ) (z7 : PhasePoint d)
    (profile : Position d → ContactJoint d → ℝ≥0∞)
    (hProfile : Measurable (fun p : Position d × ContactJoint d => profile p.1 p.2))
    (hG : Measurable (fun p : HardSphere.CollisionNormal d × Velocity d =>
      forwardJoint epsilon z7 timeG p.1 p.2)) :
    Measurable (fun p : ℝ ×
      (HardSphere.CollisionNormal d × (Velocity d × Velocity d)) =>
        profile (z7.1 + timeF • (z7.2 - velocity) - p.2.2.2)
          (forwardJoint epsilon z7 timeG p.2.1
            (z7.2 + p.1 • (p.2.1 : Velocity d) + p.2.2.1))) := by
  have input : Measurable (fun p : ℝ ×
      (HardSphere.CollisionNormal d × (Velocity d × Velocity d)) =>
      (p.2.1, z7.2 + p.1 • (p.2.1 : Velocity d) + p.2.2.1)) := by fun_prop
  have joints := hG.comp input
  have positions : Measurable (fun p : ℝ ×
      (HardSphere.CollisionNormal d × (Velocity d × Velocity d)) =>
      z7.1 + timeF • (z7.2 - velocity) - p.2.2.2) := by fun_prop
  exact hProfile.comp (positions.prodMk joints)

set_option maxHeartbeats 800000 in
private theorem lintegral_measurable_profile_eq_incidence
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (velocity : Velocity d) (timeF timeG : ℝ) (different : timeF ≠ timeG)
    (z7 : PhasePoint d) (omega0 : HardSphere.CollisionNormal d)
    (profile : Position d → ContactJoint d → ℝ≥0∞)
    (hProfile : Measurable (fun p : Position d × ContactJoint d => profile p.1 p.2))
    (hG : Measurable (fun p : HardSphere.CollisionNormal d × Velocity d =>
      forwardJoint epsilon z7 timeG p.1 p.2)) :
    (∫⁻ v6 : Velocity d, ∫⁻ eta : HardSphere.CollisionNormal d,
      let jointG := forwardJoint epsilon z7 timeG eta v6
      let shared := jointG.2.2.1
      ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
        profile (shared.1 + timeF • (shared.2 - velocity)) jointG
      ∂HardSphere.collisionSphereMeasure d) =
      (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
        ∫⁻ alpha : ℝ, ENNReal.ofReal (max alpha 0) *
          ∫⁻ zeta : Velocity d in {zeta | epsilon < ‖zeta‖},
            ENNReal.ofReal (‖zeta‖⁻¹) *
              ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
                ∫⁻ theta : Metric.sphere
                    (0 : (Submodule.span ℝ
                      {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
                  let eta := heightChart (outputNormal omega0 0 zeta)
                    (epsilon / ‖zeta‖) theta
                  let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
                  profile (z7.1 + timeF • (z7.2 - velocity) - zeta)
                    (forwardJoint epsilon z7 timeG eta
                      (z7.2 + alpha • (eta : Velocity d) + sigma))
                  ∂((volume : Measure (Submodule.span ℝ
                    {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere) := by
  let source : Velocity d × HardSphere.CollisionNormal d → ℝ≥0∞ := fun p =>
    let jointG := forwardJoint epsilon z7 timeG p.2 p.1
    let shared := jointG.2.2.1
    ENNReal.ofReal (max (inner ℝ (p.1 - z7.2) (p.2 : Velocity d)) 0) *
      profile (shared.1 + timeF • (shared.2 - velocity)) jointG
  have hSource : Measurable source := by
    have joints := hG.comp measurable_swap
    have positions := joints.snd.snd.fst.fst.add
      ((measurable_const_smul timeF).comp (joints.snd.snd.fst.snd.sub_const velocity))
    have tested := hProfile.comp (positions.prodMk joints)
    have flux : Measurable (fun p : Velocity d × HardSphere.CollisionNormal d =>
        ENNReal.ofReal (max (inner ℝ (p.1 - z7.2) (p.2 : Velocity d)) 0)) := by fun_prop
    exact flux.mul tested
  let J : ℝ → HardSphere.CollisionNormal d × (Velocity d × Velocity d) → ℝ≥0∞ :=
    fun alpha p => profile (z7.1 + timeF • (z7.2 - velocity) - p.2.2)
      (forwardJoint epsilon z7 timeG p.1
        (z7.2 + alpha • (p.1 : Velocity d) + p.2.1))
  have hJ : Measurable (fun p : ℝ ×
      (HardSphere.CollisionNormal d × (Velocity d × Velocity d)) => J p.1 p.2) :=
    measurable_incidence_test epsilon velocity timeF timeG z7 profile hProfile hG
  let L : HardSphere.CollisionNormal d → ℝ → ℝ≥0∞ := fun eta alpha =>
    ∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
      J alpha (eta, ((sigma : Velocity d),
        epsilon • (eta : Velocity d) - (timeF - timeG) • (sigma : Velocity d)))
  have hL : Measurable (fun p : HardSphere.CollisionNormal d × ℝ => L p.1 p.2) := by
    let V : ℝ × (HardSphere.CollisionNormal d × Velocity d × Velocity d) → ℝ≥0∞ :=
      fun p => J p.1 (p.2.1, (p.2.2.1,
        epsilon • (p.2.1 : Velocity d) - (timeF - timeG) • p.2.2.1))
    have coordinates : Measurable (fun p : ℝ ×
        (HardSphere.CollisionNormal d × Velocity d × Velocity d) =>
        (p.1, (p.2.1, (p.2.2.1,
          epsilon • (p.2.1 : Velocity d) - (timeF - timeG) • p.2.2.1)))) := by fun_prop
    have hV : Measurable V := hJ.comp coordinates
    have integrated :=
      HardSphere.ParameterizedPerpendicularProfile.measurable_parameterized_nativePerpendicularProfile hV
    have input : Measurable (fun p : HardSphere.CollisionNormal d × ℝ =>
        (p.2, (p.1, (0 : Velocity d)))) := by fun_prop
    have native := integrated.comp input
    simpa only [L, V, nativePerpendicularProfile, Function.comp_def, zero_add] using native
  have hWeighted : Measurable (fun p : HardSphere.CollisionNormal d × ℝ =>
      ENNReal.ofReal (max p.2 0) * L p.1 p.2) :=
    (by fun_prop : Measurable (fun p : HardSphere.CollisionNormal d × ℝ =>
      ENNReal.ofReal (max p.2 0))).mul hL
  let c : ℝ≥0∞ := (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹
  have cFinite : c ≠ ∞ := ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr (pow_pos (abs_pos.mpr (sub_ne_zero.mpr different)) _)).ne'
  let A : ℝ → ℝ≥0∞ := fun alpha =>
    ∫⁻ zeta : Velocity d in {zeta | epsilon < ‖zeta‖},
      ENNReal.ofReal (‖zeta‖⁻¹) *
        ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
          ∫⁻ theta : Metric.sphere
              (0 : (Submodule.span ℝ {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
            let eta := heightChart (outputNormal omega0 0 zeta) (epsilon / ‖zeta‖) theta
            J alpha (eta, ((timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta), zeta))
            ∂((volume : Measure
              (Submodule.span ℝ {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere)
  have incidence (alpha : ℝ) :
      (∫⁻ eta : HardSphere.CollisionNormal d, L eta alpha
        ∂HardSphere.collisionSphereMeasure d) = c * A alpha := by
    have sectionMeasurable : Measurable (J alpha) :=
      hJ.comp (measurable_const.prodMk measurable_id)
    have law := HardSphere.NativeClockGapIncidence.lintegral_clock_gap_same_joint_test
      hd omega0 epsilon timeF timeG he different (J := J alpha) sectionMeasurable
    simpa only [L, A, c] using law
  calc
    _ = ∫⁻ eta : HardSphere.CollisionNormal d,
        (∫⁻ v6 : Velocity d, source (v6, eta)) ∂HardSphere.collisionSphereMeasure d :=
      lintegral_lintegral_swap hSource.aemeasurable
    _ = ∫⁻ eta : HardSphere.CollisionNormal d,
        (∫⁻ alpha : ℝ, ENNReal.ofReal (max alpha 0) * L eta alpha)
        ∂HardSphere.collisionSphereMeasure d := by
      apply lintegral_congr
      intro eta
      have tested : Measurable (fun p : Velocity d ×
          (ℝ × (Submodule.span ℝ {(eta : Velocity d)})ᗮ) => source (p.1, eta)) :=
        hSource.comp (measurable_fst.prodMk measurable_const)
      calc
        _ = ∫⁻ alpha : ℝ, ∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
            source (z7.2 + alpha • (eta : Velocity d) + (sigma : Velocity d), eta) :=
          lintegral_same_joint_test z7.2 eta tested
        _ = _ := by
          apply lintegral_congr
          intro alpha
          calc
            _ = ∫⁻ sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ,
                ENNReal.ofReal (max alpha 0) * J alpha (eta, ((sigma : Velocity d),
                  epsilon • (eta : Velocity d) - (timeF - timeG) • (sigma : Velocity d))) := by
              apply lintegral_congr
              intro sigma
              have read := normal_shared_anchor_readback he velocity timeF timeG z7 eta alpha sigma
              dsimp only [source, J]
              rw [read.1, read.2]
            _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ alpha : ℝ, ∫⁻ eta : HardSphere.CollisionNormal d,
        ENNReal.ofReal (max alpha 0) * L eta alpha
        ∂HardSphere.collisionSphereMeasure d := lintegral_lintegral_swap hWeighted.aemeasurable
    _ = ∫⁻ alpha : ℝ, c * (ENNReal.ofReal (max alpha 0) * A alpha) := by
      apply lintegral_congr
      intro alpha
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, incidence]
      ac_rfl
    _ = c * ∫⁻ alpha : ℝ, ENNReal.ofReal (max alpha 0) * A alpha :=
      lintegral_const_mul' _ _ cFinite
    _ = _ := rfl

set_option maxHeartbeats 800000 in
/-- The actual fixed-clock angular profile becomes the exact native
ambient incidence integral, preserving BOTH complete contact joints. -/
theorem lintegral_angular_profile_eq_incidence
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (velocity : Velocity d) (timeF timeG : ℝ) (different : timeF ≠ timeG)
    (z7 : PhasePoint d) (omega0 : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × ContactJoint d → ℝ≥0∞} (hQ : Measurable Q) :
    let profile : Position d → ContactJoint d → ℝ≥0∞ := fun position jointG =>
      let shared := jointG.2.2.1
      ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
        ∫⁻ w : (Submodule.span ℝ
            {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
          Q (outputJoint epsilon (position, velocity) timeF
            (outputNormal omega0 velocity shared.2)
            (shared.2 + (w : Velocity d)) shared.2, jointG)
    (∫⁻ v6 : Velocity d, ∫⁻ eta : HardSphere.CollisionNormal d,
      let jointG := forwardJoint epsilon z7 timeG eta v6
      let shared := jointG.2.2.1
      ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
        profile (shared.1 + timeF • (shared.2 - velocity)) jointG
      ∂HardSphere.collisionSphereMeasure d) =
      (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
        ∫⁻ alpha : ℝ, ENNReal.ofReal (max alpha 0) *
          ∫⁻ zeta : Velocity d in {zeta | epsilon < ‖zeta‖},
            ENNReal.ofReal (‖zeta‖⁻¹) *
              ENNReal.ofReal ((1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)) *
                ∫⁻ theta : Metric.sphere
                    (0 : (Submodule.span ℝ
                      {(outputNormal omega0 0 zeta : Velocity d)})ᗮ) 1,
                  let eta := heightChart (outputNormal omega0 0 zeta)
                    (epsilon / ‖zeta‖) theta
                  let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - zeta)
                  profile (z7.1 + timeF • (z7.2 - velocity) - zeta)
                    (forwardJoint epsilon z7 timeG eta
                      (z7.2 + alpha • (eta : Velocity d) + sigma))
                  ∂((volume : Measure (Submodule.span ℝ
                    {(outputNormal omega0 0 zeta : Velocity d)})ᗮ).toSphere) := by
  let profile : Position d → ContactJoint d → ℝ≥0∞ := fun position jointG =>
    let shared := jointG.2.2.1
    ENNReal.ofReal (‖shared.2 - velocity‖ ^ (-((d : ℝ) - 2))) *
      ∫⁻ w : (Submodule.span ℝ
          {(outputNormal omega0 velocity shared.2 : Velocity d)})ᗮ,
        Q (outputJoint epsilon (position, velocity) timeF
          (outputNormal omega0 velocity shared.2)
          (shared.2 + (w : Velocity d)) shared.2, jointG)
  have hProfile : Measurable (fun p : Position d × ContactJoint d => profile p.1 p.2) := by
    let anchor : Position d × ContactJoint d → PhasePoint d := fun p => (p.1, velocity)
    have hAnchor : Measurable anchor := by dsimp only [anchor]; fun_prop
    have test : Measurable (fun p : (Position d × ContactJoint d) × ContactJoint d =>
        Q (p.2, p.1.2)) := hQ.comp (measurable_snd.prodMk measurable_fst.snd)
    have integrated := SlotZeroOutputProfileMeasurable.measurable_slotZero_output_profile
      epsilon omega0 anchor hAnchor test
    have input : Measurable (fun p : Position d × ContactJoint d =>
        (p, (timeF, p.2.2.2.1.2))) := by fun_prop
    have native := integrated.comp input
    have weight : Measurable (fun p : Position d × ContactJoint d =>
        ENNReal.ofReal (‖p.2.2.2.1.2 - velocity‖ ^ (-((d : ℝ) - 2)))) := by fun_prop
    exact weight.mul native
  have hG : Measurable (fun p : HardSphere.CollisionNormal d × Velocity d =>
      forwardJoint epsilon z7 timeG p.1 p.2) := by
    let bottom : HardSphere.CollisionNormal d × Velocity d → PhasePoint d × PhasePoint d :=
      fun p => ((z7.1 - timeG • (p.2 - z7.2) - epsilon • (p.1 : Velocity d), p.2), z7)
    have hBottom : Measurable bottom := by dsimp only [bottom]; fun_prop
    have output : Measurable (fun p : HardSphere.CollisionNormal d × Velocity d =>
        definition73SerialOutput .C epsilon (timeG, bottom p)) :=
      (continuous_definition73SerialOutput .C epsilon).measurable.comp
        (measurable_const.prodMk hBottom)
    exact measurable_const.prodMk (hBottom.prodMk output)
  exact lintegral_measurable_profile_eq_incidence hd he velocity timeF timeG different
    z7 omega0 profile hProfile hG

end

end Boltzmann.Molecule.SecondForwardNativeProfileIncidence
