module

public import Boltzmann.Molecule.Definition73SlotZeroAngularReadback
public import Boltzmann.HardSphere.NativeNormalPerpendicularCoordinates

/-!
# The complete native partner-output contact joint


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed81--82,
(9.41)--(9.42). The native unit normal is omega; the paper's first
normal is MINUS this native normal. No normal, velocity or clock is
reversed in the identity below.

For the literal complementary top velocity v + a * omega + w, with w
in the intrinsic omega-perpendicular space, the actual collision gives
bottom velocities v + a * omega and v + w. All four zero-time positions
are retained, including both original signed-time shears. In particular,
the first contact's bottom SECOND phase is the actual next anchor.

This is a pointwise complete-joint readback, not a source, measure,
conditional-fiber or fixed-end law. No contact or alignment premise is
added. The supplied unit normal suffices in every dimension where it
exists; the only radius condition is epsilon > 0 for the existing decoder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativePartnerOutputJoint

open FixedTopContactSurface FixedTopSlotSurface
open scoped InnerProductSpace

noncomputable section

/-- The literal native partner-output coordinates, retaining both full
ordered phase pairs and the original signed clock. -/
def partnerOutputJoint {d : ℕ} (epsilon : ℝ) (anchor : PhasePoint d)
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (a : ℝ)
    (w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ)) : ContactJoint d :=
  (time,
    (((anchor.1 - time • (a • (omega : Velocity d)),
        anchor.2 + a • (omega : Velocity d)),
      (anchor.1 + epsilon • (omega : Velocity d) - time • (w : Velocity d),
        anchor.2 + (w : Velocity d))),
     (anchor,
      (anchor.1 + epsilon • (omega : Velocity d) -
          time • (a • (omega : Velocity d) + (w : Velocity d)),
        anchor.2 + a • (omega : Velocity d) + (w : Velocity d)))))

/-- The actual first-top-slot surface decoder is exactly the complete
partner-output joint, without replacing any phase by a chosen marginal. -/
theorem slotSurfaceDecoder_zero_eq_partnerOutputJoint
    {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) (anchor : PhasePoint d)
    (time : ℝ) (omega : HardSphere.CollisionNormal d) (a : ℝ)
    (w : ↥((Submodule.span ℝ {(omega : Velocity d)})ᗮ)) :
    slotSurfaceDecoder epsilon 0 anchor
      (anchor.2 + a • (omega : Velocity d) + (w : Velocity d),
        (time, epsilon • (omega : Velocity d))) =
      partnerOutputJoint epsilon anchor time omega a w := by
  have orthogonal : inner ℝ (w : Velocity d) (omega : Velocity d) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
  have difference :
      anchor.2 - (anchor.2 + a • (omega : Velocity d) + (w : Velocity d)) =
        -(a • (omega : Velocity d) + (w : Velocity d)) := by
    module
  have coefficient : HardSphere.collisionCoefficient anchor.2
      (anchor.2 + a • (omega : Velocity d) + (w : Velocity d)) omega = -a := by
    rw [HardSphere.collisionCoefficient, difference, inner_neg_left,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      HardSphere.CollisionNormal.norm_coe, one_pow, mul_one, orthogonal, add_zero]
  have firstVelocity : HardSphere.postVelocity anchor.2
      (anchor.2 + a • (omega : Velocity d) + (w : Velocity d)) omega =
        anchor.2 + a • (omega : Velocity d) := by
    rw [HardSphere.postVelocity, coefficient, neg_smul, sub_neg_eq_add]
  have secondVelocity : HardSphere.postPartnerVelocity anchor.2
      (anchor.2 + a • (omega : Velocity d) + (w : Velocity d)) omega =
        anchor.2 + (w : Velocity d) := by
    rw [HardSphere.postPartnerVelocity, coefficient]
    module
  have decoded := SlotZeroAngularReadback.slotSurfaceDecoder_zero_angular he anchor
    (anchor.2 + a • (omega : Velocity d) + (w : Velocity d)) time omega
  dsimp only at decoded
  rw [firstVelocity, secondVelocity] at decoded
  refine decoded.trans ?_
  unfold partnerOutputJoint
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext
        · module
        · rfl
      · apply Prod.ext
        · module
        · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · module
        · rfl

end

end Boltzmann.Molecule.NativePartnerOutputJoint
