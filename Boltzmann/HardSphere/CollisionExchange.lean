import Boltzmann.Kinetic.CollisionOperator
import Boltzmann.HardSphere.CollisionMeasure

/-!
# The collision-map change of variables on the velocity pair

The second of the two changes of variables in the gain/loss exchange.  The
first, reversing the normal, turned the gain integrand into the same outgoing
product against the negative part of the coefficient.  This one turns that into
the loss integrand.

At a fixed unit normal the collision map is a measurable equivalence of the
velocity pair preserving the product measure, so the change of variables needs
no measurability hypothesis on the integrand at all.  What it needs is the
pointwise identity: the loss integrand read at the outgoing pair equals the
negative-part gain integrand read at the incoming pair, which is exactly the
statement that the collision map sends the kernel to the negative part while
carrying the incoming product to the outgoing one.

The file sits under the hard-sphere directory rather than beside the collision
operator because the import DAG places the collision measure above the kinetic
layer, and this result needs both.  Its declarations are about the collision
change of variables, which is the hard-sphere topic, so the namespace follows
the file.

This is one fixed normal.  Combining the two changes of variables and
integrating over the normal is still to come, and no gain/loss equality is
stated here.
-/

namespace Boltzmann.HardSphere

open MeasureTheory Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

variable {d : ℕ}

set_option maxHeartbeats 800000 in
/-- The loss integrand at the outgoing pair is the negative-part gain integrand
at the incoming pair. -/
theorem collisionLossIntegrand_post {f : NonnegativePhaseDensity d}
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : CollisionNormal d) :
    collisionLossIntegrand f x (postVelocity v v₁ (ω : Boltzmann.Velocity d))
        (postPartnerVelocity v v₁ (ω : Boltzmann.Velocity d)) ω =
      collisionNegativeGainIntegrand f x v v₁ ω := by
  unfold collisionLossIntegrand collisionNegativeGainIntegrand
    collisionKernelENNReal
  rw [collisionKernel_post]

set_option maxHeartbeats 800000 in
/-- At a fixed normal, the negative-part gain integrand and the loss integrand
have the same integral over the velocity pair.

No measurability hypothesis is needed: the collision map is a measurable
equivalence at a fixed unit normal, so its change of variables applies to every
nonnegative integrand. -/
theorem lintegral_collisionNegativeGain_eq_loss
    {f : NonnegativePhaseDensity d} (x : Boltzmann.Position d)
    (ω : CollisionNormal d) :
    (∫⁻ p : Boltzmann.Velocity d × Boltzmann.Velocity d,
        collisionNegativeGainIntegrand f x p.1 p.2 ω ∂volume) =
      ∫⁻ p : Boltzmann.Velocity d × Boltzmann.Velocity d,
        collisionLossIntegrand f x p.1 p.2 ω ∂volume := by
  have key := lintegral_collisionMap (ω : Boltzmann.Velocity d)
    (CollisionNormal.norm_coe ω)
    (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d ↦
      collisionLossIntegrand f x p.1 p.2 ω)
  refine Eq.trans ?_ key
  exact lintegral_congr fun p ↦ (collisionLossIntegrand_post x p.1 p.2 ω).symm

end

end Boltzmann.HardSphere
