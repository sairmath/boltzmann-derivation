module

public import Boltzmann.Molecule.Definition93OpposedCCCrossBottomResidual
public import Boltzmann.HardSphere.NativePerpendicularAffineJacobian

/-!
# Actual cross-bottom source in normal and perpendicular residual coordinates



Locked arXiv:2408.07818v3, P9.3(2), Case 2, printed page 81,
(9.37)--(9.39). The original first bottom velocity of the second actual
C joint is decomposed into alpha times its unit normal and an intrinsic
perpendicular vector. The incoming positive flux is exactly max(alpha,0).
The test retains the COMPLETE actual joint and the actual first-contact
residual projected into that same native perpendicular space.

The second identity changes the perpendicular variable to that residual,
with the exact inverse absolute clock-gap power d-1. The velocity is
reconstructed inside the same joint, and both signed clocks are unchanged.
All lower integrals may be infinite. No residual-zero condition, assumed
readback, measure law, profile finiteness, Dirac conditioning, or
every-prescribed-boundary interpretation is supplied or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCrossBottomPerpendicularSource

open MeasureTheory FixedTopContactSurface OpposedCCCrossBottomResidual
open HardSphere.NativeNormalPerpendicularCoordinates
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem measurable_forward_joint {d : ℕ} (epsilon : ℝ)
    (z7 : PhasePoint d) (timeG : ℝ) (eta : HardSphere.CollisionNormal d) :
    Measurable (forwardJoint epsilon z7 timeG eta) := by
  let bottom : Velocity d → PhasePoint d × PhasePoint d := fun v6 =>
    ((z7.1 - timeG • (v6 - z7.2) - epsilon • (eta : Velocity d), v6), z7)
  have hb : Measurable bottom := by dsimp only [bottom]; fun_prop
  exact measurable_const.prodMk (hb.prodMk
    ((continuous_definition73SerialOutput .C epsilon).measurable.comp
      (measurable_const.prodMk hb)))

private theorem actual_coordinate_readback {d : ℕ} {epsilon : ℝ}
    (he : 0 < epsilon) (z1 z7 : PhasePoint d) (timeF timeG : ℝ)
    (eta : HardSphere.CollisionNormal d) (alpha : ℝ)
    (sigma : (Submodule.span ℝ {(eta : Velocity d)})ᗮ) :
    let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
    let v6 := z7.2 + alpha • (eta : Velocity d) + (sigma : Velocity d)
    let shared := (forwardJoint epsilon z7 timeG eta v6).2.2.1
    inner ℝ (v6 - z7.2) (eta : Velocity d) = alpha ∧
      K.orthogonalProjectionOnto (shared.1 - z1.1 + timeF • (shared.2 - z1.2)) =
        K.orthogonalProjectionOnto (z7.1 - z1.1 + timeF • (z7.2 - z1.2)) +
          (timeF - timeG) • sigma := by
  let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
  let v6 := z7.2 + alpha • (eta : Velocity d) + (sigma : Velocity d)
  have alphaRead : inner ℝ (v6 - z7.2) (eta : Velocity d) = alpha := by
    have read := normalPerpendicularChart_symm_fst z7.2 eta
      (normalPerpendicularChart z7.2 eta (alpha, sigma))
    rw [MeasurableEquiv.symm_apply_apply, normalPerpendicularChart_apply] at read
    exact read.symm
  have sigmaRead : v6 - z7.2 -
      inner ℝ (v6 - z7.2) (eta : Velocity d) • (eta : Velocity d) =
        (sigma : Velocity d) := by
    rw [alphaRead]
    dsimp only [v6]
    module
  have readers := actual_first_residual_coordinates he z1 z7 timeF timeG eta v6
  have projected := readers.2.2.2.2.2.1
  refine ⟨alphaRead, ?_⟩
  apply Subtype.ext
  change K.starProjection
      ((forwardJoint epsilon z7 timeG eta v6).2.2.1.1 - z1.1 +
        timeF • ((forwardJoint epsilon z7 timeG eta v6).2.2.1.2 - z1.2)) =
    K.starProjection (z7.1 - z1.1 + timeF • (z7.2 - z1.2)) +
      (timeF - timeG) • (sigma : Velocity d)
  rw [projected, sigmaRead]

/-- Native normal/perpendicular disintegration retains the whole actual
joint and its actual first-contact perpendicular residual in the same test. -/
theorem lintegral_velocity_eq_normal_perpendicular
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (z1 z7 : PhasePoint d)
    (timeF timeG : ℝ) (eta : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × (Submodule.span ℝ {(eta : Velocity d)})ᗮ → ℝ≥0∞}
    (hQ : Measurable Q) :
    let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
    let joint := forwardJoint epsilon z7 timeG eta
    let residual := fun v6 : Velocity d => K.orthogonalProjectionOnto
      ((joint v6).2.2.1.1 - z1.1 + timeF • ((joint v6).2.2.1.2 - z1.2))
    let b := K.orthogonalProjectionOnto (z7.1 - z1.1 + timeF • (z7.2 - z1.2))
    (∫⁻ v6 : Velocity d,
      ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
        Q (joint v6, residual v6)) =
      ∫⁻ alpha : ℝ, ENNReal.ofReal (max alpha 0) *
        ∫⁻ sigma : K,
          Q (joint (z7.2 + alpha • (eta : Velocity d) + (sigma : Velocity d)),
            b + (timeF - timeG) • sigma) := by
  let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
  let joint := forwardJoint epsilon z7 timeG eta
  let residual := fun v6 : Velocity d => K.orthogonalProjectionOnto
    ((joint v6).2.2.1.1 - z1.1 + timeF • ((joint v6).2.2.1.2 - z1.2))
  let b := K.orthogonalProjectionOnto (z7.1 - z1.1 + timeF • (z7.2 - z1.2))
  let test : Velocity d → ℝ≥0∞ := fun v6 =>
    ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
      Q (joint v6, residual v6)
  have hJoint : Measurable joint := measurable_forward_joint epsilon z7 timeG eta
  have hResidual : Measurable residual :=
    K.orthogonalProjectionOnto.continuous.measurable.comp
      ((hJoint.snd.snd.fst.fst.sub_const z1.1).add
        ((measurable_const_smul timeF).comp (hJoint.snd.snd.fst.snd.sub_const z1.2)))
  have hFlux : Measurable (fun v6 : Velocity d =>
      ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0)) := by fun_prop
  have hTest : Measurable test := hFlux.mul (hQ.comp (hJoint.prodMk hResidual))
  let chart := normalPerpendicularChart z7.2 eta
  have hCoordinates := hTest.comp chart.measurable
  calc
    _ = ∫⁻ p : ℝ × K, test (chart p)
        ∂((volume : Measure ℝ).prod (volume : Measure K)) :=
      ((measurePreserving_normalPerpendicularChart z7.2 eta).lintegral_comp hTest).symm
    _ = ∫⁻ alpha : ℝ, ∫⁻ sigma : K, test (chart (alpha, sigma)) :=
      lintegral_prod _ hCoordinates.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro alpha
      calc
        _ = ∫⁻ sigma : K, ENNReal.ofReal (max alpha 0) *
            Q (joint (z7.2 + alpha • (eta : Velocity d) + (sigma : Velocity d)),
              b + (timeF - timeG) • sigma) := by
          apply lintegral_congr
          intro sigma
          have read := actual_coordinate_readback he z1 z7 timeF timeG eta alpha sigma
          have residualRead : residual (z7.2 + alpha • (eta : Velocity d) +
              (sigma : Velocity d)) = b + (timeF - timeG) • sigma := read.2
          change test (normalPerpendicularChart z7.2 eta (alpha, sigma)) = _
          rw [normalPerpendicularChart_apply]
          dsimp only [test]
          rw [read.1, residualRead]
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The actual perpendicular residual itself becomes the native variable.
The exact inverse absolute original clock-gap power is the only Jacobian;
the reconstructed velocity remains inside the same complete contact joint. -/
theorem lintegral_velocity_eq_affine_residual
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (z1 z7 : PhasePoint d)
    (timeF timeG : ℝ) (different : timeF ≠ timeG)
    (eta : HardSphere.CollisionNormal d)
    {Q : ContactJoint d × (Submodule.span ℝ {(eta : Velocity d)})ᗮ → ℝ≥0∞}
    (hQ : Measurable Q) :
    let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
    let joint := forwardJoint epsilon z7 timeG eta
    let residual := fun v6 : Velocity d => K.orthogonalProjectionOnto
      ((joint v6).2.2.1.1 - z1.1 + timeF • ((joint v6).2.2.1.2 - z1.2))
    let b := K.orthogonalProjectionOnto (z7.1 - z1.1 + timeF • (z7.2 - z1.2))
    (∫⁻ v6 : Velocity d,
      ENNReal.ofReal (max (inner ℝ (v6 - z7.2) (eta : Velocity d)) 0) *
        Q (joint v6, residual v6)) =
      (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹ *
        ∫⁻ alpha : ℝ, ENNReal.ofReal (max alpha 0) *
          ∫⁻ r : K,
            Q (joint (z7.2 + alpha • (eta : Velocity d) +
              (((timeF - timeG)⁻¹ • (r - b) : K) : Velocity d)), r) := by
  let K := (Submodule.span ℝ {(eta : Velocity d)})ᗮ
  let joint := forwardJoint epsilon z7 timeG eta
  let b := K.orthogonalProjectionOnto (z7.1 - z1.1 + timeF • (z7.2 - z1.2))
  let c : ℝ≥0∞ := (ENNReal.ofReal (|timeF - timeG| ^ (d - 1)))⁻¹
  have cFinite : c ≠ ∞ := ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.mpr
      (pow_pos (abs_pos.mpr (sub_ne_zero.mpr different)) (d - 1))).ne'
  have hJoint : Measurable joint := measurable_forward_joint epsilon z7 timeG eta
  refine (lintegral_velocity_eq_normal_perpendicular he z1 z7 timeF timeG eta hQ).trans ?_
  calc
    _ = ∫⁻ alpha : ℝ, c * (ENNReal.ofReal (max alpha 0) *
        ∫⁻ r : K, Q (joint (z7.2 + alpha • (eta : Velocity d) +
          (((timeF - timeG)⁻¹ • (r - b) : K) : Velocity d)), r)) := by
      apply lintegral_congr
      intro alpha
      have velocityMeasurable : Measurable (fun p : K × K =>
          z7.2 + alpha • (eta : Velocity d) + (p.1 : Velocity d)) := by fun_prop
      have tested : Measurable (fun p : K × K =>
          Q (joint (z7.2 + alpha • (eta : Velocity d) + (p.1 : Velocity d)), p.2)) :=
        hQ.comp ((hJoint.comp velocityMeasurable).prodMk measurable_snd)
      have affine := HardSphere.NativePerpendicularAffineJacobian.lintegral_same_joint_test
        eta timeF timeG different b tested
      calc
        _ = ENNReal.ofReal (max alpha 0) * (c *
            ∫⁻ r : K, Q (joint (z7.2 + alpha • (eta : Velocity d) +
              (((timeF - timeG)⁻¹ • (r - b) : K) : Velocity d)), r)) :=
          congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (max alpha 0) * value) affine
        _ = _ := by ac_rfl
    _ = _ := lintegral_const_mul' _ _ cFinite

end

end Boltzmann.Molecule.ActualCrossBottomPerpendicularSource
