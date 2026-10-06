module

public import Boltzmann.HardSphere.NativePositionResidualDerivative
public import Boltzmann.HardSphere.NativeJacobianNearIdentity

/-!
# A determinant bound for the actual native position residual


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3,
printed page 82, the Jacobian step following (9.45). The reference
vectors belong to the actual native perpendicular unit spheres, so
their ambient norms are one. The derivative estimate for the genuine
signed position residual therefore has exactly the two reciprocal
relative-speed factors below.

A threshold depending only on dimension is chosen before the clocks,
endpoints, frames and sphere vectors. The determinant conclusion is
obtained from the actual derivative estimate, not from a supplied
derivative-bound hypothesis. The original hemisphere and nonzero
relative-velocity conditions are retained. Real division keeps its
existing totalization; no physical coincident-clock law, nonlinear
injectivity, source identity or change-of-variables theorem is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativePositionResidualJacobian

open NativePositionResidualDerivative NativeJacobianNearIdentity

noncomputable section

/-- The actual native reference-sphere specialization of the signed
position derivative estimate, with no norm bound supplied separately. -/
theorem norm_fderiv_nativeResidualMap_unit_sub_id_le
    {d : ℕ} (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (initial terminal : PhasePoint d)
    (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
    (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1)
    (v : Velocity d)
    (hF : v - initial.2 ≠ 0) (hG : terminal.2 - v ≠ 0)
    (hemF : inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0)
    (hemG : inner ℝ (refG : Velocity d) (terminal.2 - v) ≤ 0) :
    ‖fderiv ℝ (nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal
        ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
        ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)) v -
      ContinuousLinearMap.id ℝ (Velocity d)‖ ≤
      |epsilon / (timeG - timeF)| *
        (16 / ‖v - initial.2‖ + 16 / ‖terminal.2 - v‖) := by
  have unitF :
      ‖((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)‖ = 1 := by
    change ‖(thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ)‖ = 1
    exact norm_eq_of_mem_sphere thetaF
  have unitG :
      ‖((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)‖ = 1 := by
    change ‖(thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ)‖ = 1
    exact norm_eq_of_mem_sphere thetaG
  simpa only [unitF, unitG, mul_one] using
    norm_fderiv_nativeResidualMap_sub_id_le n0 refF refG epsilon timeF timeG
      initial terminal
      ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
      ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
      v hF hG hemF hemG

/-- A dimension-only positive threshold for the literal clock-and-speed
coefficient gives absolute Jacobian at least one half on each genuine
hemisphere branch of the actual native position residual. -/
theorem exists_positive_threshold_abs_det_nativeResidualMap_ge_half (d : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
      ∀ (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
        (initial terminal : PhasePoint d)
        (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
        (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1)
        (v : Velocity d),
        v - initial.2 ≠ 0 → terminal.2 - v ≠ 0 →
        inner ℝ (refF : Velocity d) (v - initial.2) ≤ 0 →
        inner ℝ (refG : Velocity d) (terminal.2 - v) ≤ 0 →
        |epsilon / (timeG - timeF)| *
          (16 / ‖v - initial.2‖ + 16 / ‖terminal.2 - v‖) ≤ delta →
        (1 / 2 : ℝ) ≤
          |(fderiv ℝ (nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal
            ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
            ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)) v).det| := by
  obtain ⟨delta, positive, small, controls⟩ :=
    exists_positive_threshold_abs_det_ge_half d
  refine ⟨delta, positive, small, ?_⟩
  intro n0 refF refG epsilon timeF timeG initial terminal thetaF thetaG v
    hF hG hemF hemG coefficientSmall
  apply controls
  exact (norm_fderiv_nativeResidualMap_unit_sub_id_le n0 refF refG epsilon timeF timeG
    initial terminal thetaF thetaG v hF hG hemF hemG).trans coefficientSmall

end

end Boltzmann.HardSphere.NativePositionResidualJacobian
