module

public import Boltzmann.HardSphere.ActualOutputNormal
public import Boltzmann.HardSphere.Collision
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# Exact collision outputs in native perpendicular coordinates



Locked arXiv:2408.07818v3, Proposition 9.3(2), printed page 80,
(9.31)--(9.33). The actual output normal and a vector in its intrinsic
perpendicular subspace reconstruct both original collision velocities.
The first output is the supplied y and the partner output is v + w.

All identities are pointwise, including y = v: the explicitly totalized
normal is still a unit vector, and orthogonality makes the coefficient
zero. No positive-flux, nonzero-displacement, ambient-AE, contact-support,
source-law or output-alignment premise is assumed. No measure or clock
is transformed by this purely algebraic readback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.PerpendicularOutputReadback

open ActualOutputNormal
open scoped InnerProductSpace

noncomputable section

/-- The total output normal recovers the exact displacement, including
zero displacement without a positive-radius or exceptional-set premise. -/
theorem norm_sub_smul_outputNormal {d : ℕ} (omega0 : CollisionNormal d)
    (v y : Velocity d) :
    ‖y - v‖ • (outputNormal omega0 v y : Velocity d) = y - v := by
  by_cases equal : y = v
  · subst y
    simp only [sub_self, norm_zero, zero_smul]
  · rw [outputNormal_coe_of_ne omega0 v y equal]
    exact NormedSpace.norm_smul_normalize (y - v)

/-- The literal actual first collision output is y throughout the native
perpendicular fiber, also at the totalized output direction y = v. -/
theorem postVelocity_perpendicular_output {d : ℕ} (omega0 : CollisionNormal d)
    (v y : Velocity d)
    (w : (Submodule.span ℝ {(outputNormal omega0 v y : Velocity d)})ᗮ) :
    postVelocity v (y + (w : Velocity d)) (outputNormal omega0 v y : Velocity d) = y := by
  let omega := outputNormal omega0 v y
  have orthogonal : inner ℝ (w : Velocity d) (omega : Velocity d) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
  have unit : inner ℝ (omega : Velocity d) (omega : Velocity d) = 1 := by
    rw [real_inner_self_eq_norm_sq, CollisionNormal.norm_coe]
    norm_num
  have displacementInner : inner ℝ (y - v) (omega : Velocity d) = ‖y - v‖ := by
    calc
      _ = inner ℝ (‖y - v‖ • (omega : Velocity d)) (omega : Velocity d) :=
        congrArg (fun displacement : Velocity d => inner ℝ displacement (omega : Velocity d))
          (norm_sub_smul_outputNormal omega0 v y).symm
      _ = _ := by rw [real_inner_smul_left, unit, mul_one]
  have relative : v - (y + (w : Velocity d)) = -(y - v) - (w : Velocity d) := by
    abel
  have coefficient : collisionCoefficient v (y + (w : Velocity d))
      (omega : Velocity d) = -‖y - v‖ := by
    rw [collisionCoefficient, relative, inner_sub_left, inner_neg_left,
      displacementInner, orthogonal, sub_zero]
  change v - collisionCoefficient v (y + (w : Velocity d))
      (omega : Velocity d) • (omega : Velocity d) = y
  rw [coefficient, neg_smul, sub_neg_eq_add, norm_sub_smul_outputNormal omega0 v y]
  abel

/-- Actual momentum conservation gives the literal partner output v + w
from the same pointwise first-output identity, without a flux premise. -/
theorem postPartnerVelocity_perpendicular_output {d : ℕ} (omega0 : CollisionNormal d)
    (v y : Velocity d)
    (w : (Submodule.span ℝ {(outputNormal omega0 v y : Velocity d)})ᗮ) :
    postPartnerVelocity v (y + (w : Velocity d)) (outputNormal omega0 v y : Velocity d) =
      v + (w : Velocity d) := by
  have momentum := postCollision_momentum v (y + (w : Velocity d))
    (outputNormal omega0 v y : Velocity d)
  rw [postVelocity_perpendicular_output omega0 v y w] at momentum
  apply add_left_cancel (a := y)
  exact momentum.trans (by abel)

end

end Boltzmann.HardSphere.PerpendicularOutputReadback
