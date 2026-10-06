module

public import Boltzmann.HardSphere.NativeHemisphereFrameLipschitz
public import Boltzmann.HardSphere.NativePositionResidualDerivative

/-!
# Actual injectivity of the signed residual on a separated frame branch


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed82,
the substitution following (9.45). The quantitative two-point estimate
of the actual fixed-reference frames proves that the literal residual
map is a strict perturbation of the identity on each separated branch.
The original endpoints, signed clocks and total output normal remain.

The argument compares two actual points directly. It does not infer
global injectivity from a nonsingular derivative or assume that a line
segment avoids the excluded velocity balls. The branch is precisely
the two lower speed bounds and the two original hemisphere conditions.
No source law, boundary density or change of variables is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePositionResidualInjectivity

open MeasurableNormalReflection ActualOutputNormal
open NativeHemisphereFrameLipschitz NativePositionResidualDerivative

noncomputable section

/-- The actual residual difference is a controlled perturbation of the
identity difference. Only the base point requires hemisphere membership. -/
theorem norm_nativeResidualMap_sub_sub_le
    {d : ℕ} (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (initial terminal : PhasePoint d) (thetaF thetaG x y : Velocity d)
    (hFx : x - initial.2 ≠ 0) (hGx : terminal.2 - x ≠ 0)
    (hFy : y - initial.2 ≠ 0) (hGy : terminal.2 - y ≠ 0)
    (hemF : inner ℝ (refF : Velocity d) (x - initial.2) ≤ 0)
    (hemG : inner ℝ (refG : Velocity d) (terminal.2 - x) ≤ 0) :
    ‖nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal thetaF thetaG y -
        nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal thetaF thetaG x -
          (y - x)‖ ≤
      (|epsilon / (timeG - timeF)| *
        (16 * ‖thetaF‖ / ‖x - initial.2‖ + 16 * ‖thetaG‖ / ‖terminal.2 - x‖)) *
          ‖y - x‖ := by
  let F : Velocity d → Velocity d := fun v =>
    normalReflection refF (outputNormal n0 0 (v - initial.2)) thetaF
  let G : Velocity d → Velocity d := fun v =>
    normalReflection refG (outputNormal n0 0 (terminal.2 - v)) thetaG
  have shiftedF : (y - initial.2) - (x - initial.2) = y - x := by abel
  have shiftedG : (terminal.2 - y) - (terminal.2 - x) = -(y - x) := by abel
  have first : ‖F y - F x‖ ≤ (16 * ‖thetaF‖ / ‖x - initial.2‖) * ‖y - x‖ := by
    simpa only [F, shiftedF] using
      norm_normalReflection_outputNormal_sub_le n0 refF thetaF hFx hFy hemF
  have second : ‖G y - G x‖ ≤ (16 * ‖thetaG‖ / ‖terminal.2 - x‖) * ‖y - x‖ := by
    simpa only [G, shiftedG, norm_neg] using
      norm_normalReflection_outputNormal_sub_le n0 refG thetaG hGx hGy hemG
  have difference :
      nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal thetaF thetaG y -
        nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal thetaF thetaG x -
          (y - x) =
      (epsilon / (timeG - timeF)) • ((F y - F x) + (G y - G x)) := by
    dsimp only [nativeResidualMap, F, G]
    module
  rw [difference, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |epsilon / (timeG - timeF)| * (‖F y - F x‖ + ‖G y - G x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
    _ ≤ |epsilon / (timeG - timeF)| *
        ((16 * ‖thetaF‖ / ‖x - initial.2‖) * ‖y - x‖ +
          (16 * ‖thetaG‖ / ‖terminal.2 - x‖) * ‖y - x‖) :=
      mul_le_mul_of_nonneg_left (add_le_add first second) (abs_nonneg _)
    _ = _ := by ring

/-- The literal signed residual is one-to-one on the actual separated
hemisphere branch when its derived scalar perturbation is less than one.
No convexity of the punctured domain or derivative injectivity is used. -/
theorem injOn_nativeResidualMap_separated_branch
    {d : ℕ} (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (initial terminal : PhasePoint d) (thetaF thetaG : Velocity d)
    {gamma : ℝ} (positive : 0 < gamma)
    (small : |epsilon / (timeG - timeF)| *
      (16 * ‖thetaF‖ / gamma + 16 * ‖thetaG‖ / gamma) < 1) :
    Set.InjOn (nativeResidualMap n0 refF refG epsilon timeF timeG
      initial terminal thetaF thetaG)
      {v : Velocity d | gamma ≤ ‖v - initial.2‖ ∧ gamma ≤ ‖terminal.2 - v‖ ∧
        inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 ∧
        inner ℝ (refG : Velocity d) (terminal.2 - v) ≤ 0} := by
  intro x hx y hy equal
  have hFx : x - initial.2 ≠ 0 := norm_pos_iff.mp (positive.trans_le hx.1)
  have hGx : terminal.2 - x ≠ 0 := norm_pos_iff.mp (positive.trans_le hx.2.1)
  have hFy : y - initial.2 ≠ 0 := norm_pos_iff.mp (positive.trans_le hy.1)
  have hGy : terminal.2 - y ≠ 0 := norm_pos_iff.mp (positive.trans_le hy.2.1)
  have first : 16 * ‖thetaF‖ / ‖x - initial.2‖ ≤ 16 * ‖thetaF‖ / gamma :=
    div_le_div_of_nonneg_left (by positivity) positive hx.1
  have second : 16 * ‖thetaG‖ / ‖terminal.2 - x‖ ≤ 16 * ‖thetaG‖ / gamma :=
    div_le_div_of_nonneg_left (by positivity) positive hx.2.1
  have smallAt : |epsilon / (timeG - timeF)| *
      (16 * ‖thetaF‖ / ‖x - initial.2‖ + 16 * ‖thetaG‖ / ‖terminal.2 - x‖) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (add_le_add first second) (abs_nonneg _)) small
  have bound := norm_nativeResidualMap_sub_sub_le n0 refF refG epsilon timeF timeG
    initial terminal thetaF thetaG x y hFx hGx hFy hGy hx.2.2.1 hx.2.2.2
  rw [equal, sub_self, zero_sub, norm_neg] at bound
  by_contra distinct
  have distancePositive : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm distinct))
  nlinarith

end

end Boltzmann.HardSphere.NativePositionResidualInjectivity
