module

public import Boltzmann.HardSphere.SphereReflection
public import Boltzmann.HardSphere.Collision

/-!
# Reversing the normal alone, and what it does to a collision

The gain/loss exchange needs a substitution that turns the kernel into its
negative part while leaving the outgoing velocities alone.  Reversing the normal
by itself does exactly that, and this file proves it.

The earlier lemmas in the development are about *swapping the two velocities and
reversing the normal together*, which leaves the kernel invariant.  That is a
different substitution and it does not help here: it fixes both the gain and the
loss integrand, so it cannot exchange them.

Reversing the normal alone behaves differently.  The collision coefficient is an
inner product against the normal, so it changes sign, and the outgoing
velocities are unchanged because they subtract the coefficient times the normal
and both factors flip.  So the outgoing pair is invariant while the kernel
becomes the negative part of the same coefficient.

That is the missing half of the exchange argument, whose shape is now:
reversing the normal turns the gain integrand into the negative-part kernel
against the same outgoing product, and the collision map then turns that into
the loss integrand.  The integral assembly is not done here; these are the
pointwise facts it will use.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- Reversing the normal flips the sign of the collision coefficient. -/
theorem collisionCoefficient_neg (v v₁ ω : Boltzmann.Velocity d) :
    collisionCoefficient v v₁ (-ω) = -collisionCoefficient v v₁ ω := by
  simp [collisionCoefficient, inner_neg_right]

/-- Reversing the normal leaves the first outgoing velocity unchanged: the
coefficient and the normal both flip sign. -/
theorem postVelocity_neg (v v₁ ω : Boltzmann.Velocity d) :
    postVelocity v v₁ (-ω) = postVelocity v v₁ ω := by
  rw [postVelocity, postVelocity, collisionCoefficient_neg, neg_smul, smul_neg,
    neg_neg]

/-- Reversing the normal leaves the second outgoing velocity unchanged. -/
theorem postPartnerVelocity_neg (v v₁ ω : Boltzmann.Velocity d) :
    postPartnerVelocity v v₁ (-ω) = postPartnerVelocity v v₁ ω := by
  rw [postPartnerVelocity, postPartnerVelocity, collisionCoefficient_neg,
    neg_smul, smul_neg, neg_neg]

/-- The whole outgoing pair is invariant under reversing the normal. -/
theorem collisionMap_neg (v v₁ ω : Boltzmann.Velocity d) :
    collisionMap v v₁ (-ω) = collisionMap v v₁ ω := by
  rw [collisionMap, collisionMap, postVelocity_neg, postPartnerVelocity_neg]

end

end Boltzmann.HardSphere
