module

public import Boltzmann.Molecule.NativeTwoPartnerBoundaryReadback

/-!
# Localization from the actual two-partner signed boundary residual


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3,
printed pages 81--82, (9.42)--(9.45). The literal shared velocity of
two successive complete output joints is within 2*|epsilon|/|timeG-timeF|
of the boundary center determined by their actual initial and terminal
phases and unchanged signed clocks.

The exact original residual is supplied internally by the proved
outputJoint readback. The only public restriction is a nonzero clock
difference; no support, contact, equator alignment, positive radius or
dimension lower bound is needed for this polynomial consequence.
The scalar flux parameters are retained in both complete joints, even
though they cancel from the shared and terminal bottom-second phases.

This is a pointwise localization, not injectivity, a Jacobian bound,
an equality of conditional measures, or unrestricted physical Delta.
In particular, closeness to the boundary center alone does not prove
the later nonlinear substitution is one-to-one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeTwoPartnerResidualLocalization

open FixedTopContactSurface SlotZeroOutputJoint NativeTwoPartnerBoundaryReadback

noncomputable section

private theorem norm_sub_boundaryCenter_le
    {d : ℕ} (delta epsilon : ℝ) (shared initial terminal : Velocity d)
    (omega eta : HardSphere.CollisionNormal d) (gap : delta ≠ 0)
    (residual : delta • shared + initial - terminal +
      epsilon • ((omega : Velocity d) + (eta : Velocity d)) = 0) :
    ‖shared - delta⁻¹ • (terminal - initial)‖ ≤ 2 * |epsilon| / |delta| := by
  have difference : delta • (shared - delta⁻¹ • (terminal - initial)) =
      delta • shared + initial - terminal := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ gap, one_smul]
    module
  have error : delta • (shared - delta⁻¹ • (terminal - initial)) =
      -(epsilon • ((omega : Velocity d) + (eta : Velocity d))) := by
    rw [difference]
    exact eq_neg_of_add_eq_zero_left residual
  have normals : ‖(omega : Velocity d) + (eta : Velocity d)‖ ≤ 2 := by
    calc
      _ ≤ ‖(omega : Velocity d)‖ + ‖(eta : Velocity d)‖ := norm_add_le _ _
      _ = 2 := by norm_num only [HardSphere.CollisionNormal.norm_coe]
  have multiplied :
      |delta| * ‖shared - delta⁻¹ • (terminal - initial)‖ ≤ 2 * |epsilon| := by
    calc
      _ = ‖delta • (shared - delta⁻¹ • (terminal - initial))‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ = ‖-(epsilon • ((omega : Velocity d) + (eta : Velocity d)))‖ :=
        congrArg norm error
      _ = |epsilon| * ‖(omega : Velocity d) + (eta : Velocity d)‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ |epsilon| * 2 := mul_le_mul_of_nonneg_left normals (abs_nonneg epsilon)
      _ = 2 * |epsilon| := mul_comm _ _
  apply (le_div_iff₀ (abs_pos.mpr gap)).mpr
  calc
    _ = |delta| * ‖shared - delta⁻¹ • (terminal - initial)‖ := mul_comm _ _
    _ ≤ 2 * |epsilon| := multiplied

/-- The actual shared bottom-second velocity is localized around the
center determined by the same original endpoints and signed clocks. -/
theorem norm_sharedVelocity_sub_boundaryCenter_le
    {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d) (timeF timeG : ℝ)
    (gap : timeG - timeF ≠ 0) (omega eta : HardSphere.CollisionNormal d)
    (a b : ℝ) (u v : Velocity d) :
    let first := outputJoint epsilon anchor timeF omega
      (anchor.2 + a • (omega : Velocity d) + u)
      (anchor.2 + a • (omega : Velocity d))
    let second := outputJoint epsilon first.2.1.2 timeG eta
      (first.2.1.2.2 + b • (eta : Velocity d) + v)
      (first.2.1.2.2 + b • (eta : Velocity d))
    let center := (timeG - timeF)⁻¹ •
      ((second.2.1.2.1 + timeG • second.2.1.2.2) -
        (anchor.1 + timeF • anchor.2))
    ‖first.2.1.2.2 - center‖ ≤ 2 * |epsilon| / |timeG - timeF| := by
  dsimp only
  exact norm_sub_boundaryCenter_le (timeG - timeF) epsilon _ _ _ omega eta gap
    (shared_position_residual_two_outputJoint_partner
      epsilon anchor timeF timeG omega eta a b u v)

end

end Boltzmann.Molecule.NativeTwoPartnerResidualLocalization
