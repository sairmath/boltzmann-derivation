module

public import Boltzmann.HardSphere.NativePositionResidualDerivative
public import Boltzmann.Molecule.NativeTwoPartnerBoundaryReadback

/-!
# The actual two-partner joint realizes the signed position residual


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, (9.42)--(9.45). Multiplication by the nonzero original
clock difference recovers the complete signed position residual from
the actual nativeResidualMap. The normal shifts have their native signs,
opposite to the paper separation normals.

Fixed native reference-sphere vectors produce actual unit normals by
the existing norm-preserving reflection. In the two dependent complete
output joints, both relative velocities are then recovered internally
from the original bottom-second phases. Their literal residual vanishes
by the existing polynomial readback, with both scalar flux parameters
and both signed clocks retained in the full joints.

No normal-alignment, contact, support or residual equation is assumed.
These are pointwise identities, not injectivity, a source transformation,
a fixed-boundary conditional law or a physical Delta statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativePositionResidualReadback

open HardSphere MeasurableNormalReflection ActualOutputNormal
open NativePositionResidualDerivative FixedTopContactSurface SlotZeroOutputJoint
open NativeTwoPartnerBoundaryReadback

noncomputable section

/-- The actual position map multiplied by the nonzero signed clock gap
is the literal native residual, with both frame images unchanged. -/
theorem clock_smul_nativeResidualMap_eq
    {d : ℕ} (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (gap : timeG - timeF ≠ 0) (initial terminal : PhasePoint d)
    (thetaF thetaG v : Velocity d) :
    (timeG - timeF) •
        nativeResidualMap n0 refF refG epsilon timeF timeG initial terminal thetaF thetaG v =
      (timeG - timeF) • v + (initial.1 + timeF • initial.2) -
        (terminal.1 + timeG • terminal.2) + epsilon •
          (normalReflection refF (outputNormal n0 0 (v - initial.2)) thetaF +
            normalReflection refG (outputNormal n0 0 (terminal.2 - v)) thetaG) := by
  have scalar : (timeG - timeF) * (epsilon / (timeG - timeF)) = epsilon := by
    rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ gap, mul_one]
  dsimp only [nativeResidualMap]
  rw [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ gap, one_smul,
    smul_smul, scalar]
  abel

/-- The existing ambient reflection turns a fixed native reference-sphere
vector into an actual collision normal. Only its proved isometry law is
used; no unit-length or normal-alignment premise is added. -/
def frameNormal {d : ℕ} (n0 nref : CollisionNormal d) (displacement : Velocity d)
    (theta : Metric.sphere (0 : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) 1) :
    CollisionNormal d :=
  ⟨normalReflection nref (outputNormal n0 0 displacement)
      ((theta : (Submodule.span ℝ {(nref : Velocity d)})ᗮ) : Velocity d), by
    rw [Metric.mem_sphere, dist_zero_right,
      (normalReflection nref (outputNormal n0 0 displacement)).norm_map]
    change ‖(theta : (Submodule.span ℝ {(nref : Velocity d)})ᗮ)‖ = 1
    exact norm_eq_of_mem_sphere theta⟩

/-- The actual shared velocity and terminal bottom-second phase of two
dependent complete output joints make the SAME native position map zero.
Both relative-velocity readbacks are derived, not supplied as alignments. -/
theorem nativeResidualMap_two_outputJoint_partner_eq_zero
    {d : ℕ} (n0 refF refG : CollisionNormal d) (epsilon timeF timeG : ℝ)
    (gap : timeG - timeF ≠ 0) (initial : PhasePoint d)
    (thetaF : Metric.sphere (0 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) 1)
    (thetaG : Metric.sphere (0 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) 1)
    (a b : ℝ) (uF uG : Velocity d) :
    let omegaF := frameNormal n0 refF uF thetaF
    let omegaG := frameNormal n0 refG uG thetaG
    let first := outputJoint epsilon initial timeF omegaF
      (initial.2 + a • (omegaF : Velocity d) + uF)
      (initial.2 + a • (omegaF : Velocity d))
    let second := outputJoint epsilon first.2.1.2 timeG omegaG
      (first.2.1.2.2 + b • (omegaG : Velocity d) + uG)
      (first.2.1.2.2 + b • (omegaG : Velocity d))
    nativeResidualMap n0 refF refG epsilon timeF timeG initial second.2.1.2
      ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
      ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
      first.2.1.2.2 = 0 := by
  let omegaF := frameNormal n0 refF uF thetaF
  let omegaG := frameNormal n0 refG uG thetaG
  let first := outputJoint epsilon initial timeF omegaF
    (initial.2 + a • (omegaF : Velocity d) + uF)
    (initial.2 + a • (omegaF : Velocity d))
  let second := outputJoint epsilon first.2.1.2 timeG omegaG
    (first.2.1.2.2 + b • (omegaG : Velocity d) + uG)
    (first.2.1.2.2 + b • (omegaG : Velocity d))
  change nativeResidualMap n0 refF refG epsilon timeF timeG initial second.2.1.2
    ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
    ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
    first.2.1.2.2 = 0
  have firstRead : first.2.1.2 =
      (initial.1 + epsilon • (omegaF : Velocity d) - timeF • uF, initial.2 + uF) :=
    bottomSecond_outputJoint_partner epsilon initial timeF omegaF a uF
  have secondRead : second.2.1.2 =
      (first.2.1.2.1 + epsilon • (omegaG : Velocity d) - timeG • uG,
        first.2.1.2.2 + uG) :=
    bottomSecond_outputJoint_partner epsilon first.2.1.2 timeG omegaG b uG
  have relativeF : first.2.1.2.2 - initial.2 = uF := by
    rw [firstRead]
    simp only [add_sub_cancel_left]
  have relativeG : second.2.1.2.2 - first.2.1.2.2 = uG := by
    rw [secondRead]
    simp only [add_sub_cancel_left]
  have algebra := clock_smul_nativeResidualMap_eq n0 refF refG epsilon timeF timeG
    gap initial second.2.1.2
    ((thetaF : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
    ((thetaG : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
    first.2.1.2.2
  rw [relativeF, relativeG] at algebra
  have actual : (timeG - timeF) • first.2.1.2.2 +
      (initial.1 + timeF • initial.2) -
      (second.2.1.2.1 + timeG • second.2.1.2.2) +
      epsilon • ((omegaF : Velocity d) + (omegaG : Velocity d)) = 0 :=
    shared_position_residual_two_outputJoint_partner
      epsilon initial timeF timeG omegaF omegaG a b uF uG
  exact (smul_eq_zero.mp (algebra.trans actual)).resolve_left gap

end

end Boltzmann.Molecule.NativePositionResidualReadback
