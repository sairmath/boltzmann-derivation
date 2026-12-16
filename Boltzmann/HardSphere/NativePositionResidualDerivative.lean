module

public import Boltzmann.HardSphere.NativeHemisphereFrameDerivative

/-!
# Derivative control for the actual signed two-contact position residual


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed82,
(9.42)--(9.45). The position map uses the original initial and terminal
phases and both signed clocks. The two literal relative velocities are
v-v1 and v7-v, and native separation normals have the opposite signs to
the paper normals. The same canonical total output normal is retained
while each fixed hemisphere branch may choose its own reference sphere.

Away from zero displacement the two normal totalizations agree locally;
this is proved before transferring smoothness or derivative bounds.
The resulting actual derivative perturbation is bounded explicitly by
the two reciprocal relative speeds and the actual signed clock quotient.
No smoothness, derivative, Jacobian, source or fixed-boundary-law premise
is supplied. Injectivity and the physical boundary measure still remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePositionResidualDerivative

open Filter MeasurableNormalReflection ActualOutputNormal
open NativeHemisphereFrameSmooth NativeHemisphereFrameDerivative
open scoped Topology

noncomputable section

private theorem frame_eventuallyEq
    {d : ℕ} (n0 nref : CollisionNormal d) (u : Velocity d)
    {X : Velocity d} (hX : X ≠ 0) :
    (fun Y : Velocity d => normalReflection nref (outputNormal n0 0 Y) u) =ᶠ[𝓝 X]
      (fun Y : Velocity d => normalReflection nref (outputNormal nref 0 Y) u) := by
  filter_upwards [eventually_ne_nhds hX] with Y hY
  have same : outputNormal n0 0 Y = outputNormal nref 0 Y := by
    apply Subtype.ext
    rw [outputNormal_coe_of_ne n0 0 Y hY, outputNormal_coe_of_ne nref 0 Y hY]
  rw [same]

private theorem smooth_frame
    {d : ℕ} (n0 nref : CollisionNormal d) (u : Velocity d)
    {X : Velocity d} (hX : X ≠ 0) (hhem : inner ℝ (nref : Velocity d) X ≤ 0) :
    ContDiffAt ℝ ⊤
      (fun Y : Velocity d => normalReflection nref (outputNormal n0 0 Y) u) X :=
  (contDiffAt_normalReflection_outputNormal nref u hX hhem).congr_of_eventuallyEq
    (frame_eventuallyEq n0 nref u hX)

private theorem derivative_frame_le
    {d : ℕ} (n0 nref : CollisionNormal d) (u : Velocity d)
    {X : Velocity d} (hX : X ≠ 0) (hhem : inner ℝ (nref : Velocity d) X ≤ 0) :
    ‖fderiv ℝ (fun Y : Velocity d =>
      normalReflection nref (outputNormal n0 0 Y) u) X‖ ≤ 16 * ‖u‖ / ‖X‖ := by
  rw [(frame_eventuallyEq n0 nref u hX).fderiv_eq]
  exact norm_fderiv_normalReflection_outputNormal_le nref u hX hhem

/-- The literal signed position residual divided by the original clock
difference, with the canonical target normal and two fixed reference
frames. Unit reference vectors are supplied by native spheres downstream. -/
def nativeResidualMap
    {d : ℕ} (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (initial terminal : PhasePoint d) (thetaF thetaG : Velocity d) :
    Velocity d → Velocity d := fun v =>
  v - (timeG - timeF)⁻¹ •
      ((terminal.1 + timeG • terminal.2) - (initial.1 + timeF • initial.2)) +
    (epsilon / (timeG - timeF)) •
      (normalReflection refF (outputNormal n0 0 (v - initial.2)) thetaF +
        normalReflection refG (outputNormal n0 0 (terminal.2 - v)) thetaG)

/-- Genuine local smoothness of the actual position map on each pair
of opposite-hemisphere branches, retaining both original endpoints. -/
theorem contDiffAt_nativeResidualMap
    {d : ℕ} (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (initial terminal : PhasePoint d) (thetaF thetaG : Velocity d) (v : Velocity d)
    (hF : v - initial.2 ≠ 0) (hG : terminal.2 - v ≠ 0)
    (hemF : inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0)
    (hemG : inner ℝ (refG : Velocity d) (terminal.2 - v) ≤ 0) :
    ContDiffAt ℝ ⊤
      (nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal thetaF thetaG) v := by
  have first := (smooth_frame n0 refF thetaF hF hemF).comp v
    (contDiffAt_id.sub contDiffAt_const)
  have second := (smooth_frame n0 refG thetaG hG hemG).comp v
    (contDiffAt_const.sub contDiffAt_id)
  exact (contDiffAt_id.sub contDiffAt_const).add
    ((first.add second).const_smul (epsilon / (timeG - timeF)))

/-- Explicit perturbation of the identity derivative. For native unit
reference vectors this is sixteen times the signed clock quotient
times the sum of the two inverse relative speeds. -/
theorem norm_fderiv_nativeResidualMap_sub_id_le
    {d : ℕ} (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (initial terminal : PhasePoint d) (thetaF thetaG : Velocity d) (v : Velocity d)
    (hF : v - initial.2 ≠ 0) (hG : terminal.2 - v ≠ 0)
    (hemF : inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0)
    (hemG : inner ℝ (refG : Velocity d) (terminal.2 - v) ≤ 0) :
    ‖fderiv ℝ (nativeResidualMap n0 refF refG epsilon timeF timeG
        initial terminal thetaF thetaG) v - ContinuousLinearMap.id ℝ (Velocity d)‖ ≤
      |epsilon / (timeG - timeF)| *
        (16 * ‖thetaF‖ / ‖v - initial.2‖ + 16 * ‖thetaG‖ / ‖terminal.2 - v‖) := by
  let frameF : Velocity d → Velocity d :=
    fun X => normalReflection refF (outputNormal n0 0 X) thetaF
  let frameG : Velocity d → Velocity d :=
    fun X => normalReflection refG (outputNormal n0 0 X) thetaG
  let first : Velocity d → Velocity d := fun w => frameF (w - initial.2)
  let second : Velocity d → Velocity d := fun w => frameG (terminal.2 - w)
  have diffF : DifferentiableAt ℝ frameF (v - initial.2) :=
    (smooth_frame n0 refF thetaF hF hemF).differentiableAt (by simp)
  have diffG : DifferentiableAt ℝ frameG (terminal.2 - v) :=
    (smooth_frame n0 refG thetaG hG hemG).differentiableAt (by simp)
  have diffFirst : DifferentiableAt ℝ first v :=
    DifferentiableAt.comp (f := fun w : Velocity d => w - initial.2) (g := frameF)
      v diffF (differentiableAt_id.sub_const initial.2)
  have diffSecond : DifferentiableAt ℝ second v :=
    DifferentiableAt.comp (f := fun w : Velocity d => terminal.2 - w) (g := frameG)
      v diffG (differentiableAt_id.const_sub terminal.2)
  have boundFirst : ‖fderiv ℝ first v‖ ≤ 16 * ‖thetaF‖ / ‖v - initial.2‖ := by
    dsimp only [first]
    rw [fderiv_comp_sub]
    exact derivative_frame_le n0 refF thetaF hF hemF
  have boundSecond : ‖fderiv ℝ second v‖ ≤ 16 * ‖thetaG‖ / ‖terminal.2 - v‖ := by
    have derivative : fderiv ℝ second v =
        (fderiv ℝ frameG (terminal.2 - v)).comp
          (-ContinuousLinearMap.id ℝ (Velocity d)) := by
      dsimp only [second]
      change fderiv ℝ (frameG ∘ (fun w : Velocity d => terminal.2 - w)) v = _
      rw [fderiv_comp v diffG (differentiableAt_id.const_sub terminal.2),
        fderiv_const_sub, fderiv_fun_id]
    rw [derivative]
    calc
      _ ≤ ‖fderiv ℝ frameG (terminal.2 - v)‖ *
          ‖-ContinuousLinearMap.id ℝ (Velocity d)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ frameG (terminal.2 - v)‖ * 1 :=
        mul_le_mul_of_nonneg_left (by simpa only [norm_neg] using
          (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Velocity d))) (norm_nonneg _)
      _ ≤ 16 * ‖thetaG‖ / ‖terminal.2 - v‖ := by
        simpa only [mul_one] using derivative_frame_le n0 refG thetaG hG hemG
  let center : Velocity d := (timeG - timeF)⁻¹ •
    ((terminal.1 + timeG • terminal.2) - (initial.1 + timeF • initial.2))
  let k : ℝ := epsilon / (timeG - timeF)
  change ‖fderiv ℝ (fun w => w - center + k • (first w + second w)) v -
    ContinuousLinearMap.id ℝ (Velocity d)‖ ≤ _
  have baseDerivative : HasFDerivAt (fun w : Velocity d => w - center)
      (ContinuousLinearMap.id ℝ (Velocity d)) v :=
    (hasFDerivAt_id v).sub_const center
  have perturbationDerivative : HasFDerivAt (fun w => k • (first w + second w))
      (k • (fderiv ℝ first v + fderiv ℝ second v)) v :=
    (diffFirst.hasFDerivAt.add diffSecond.hasFDerivAt).const_smul k
  have derivative : fderiv ℝ (fun w => w - center + k • (first w + second w)) v =
      ContinuousLinearMap.id ℝ (Velocity d) +
        k • (fderiv ℝ first v + fderiv ℝ second v) :=
    (baseDerivative.add perturbationDerivative).fderiv
  rw [derivative, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg k)
  exact (norm_add_le _ _).trans (add_le_add boundFirst boundSecond)

end

end Boltzmann.HardSphere.NativePositionResidualDerivative
