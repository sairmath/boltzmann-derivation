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


set_option maxHeartbeats 1000000 in
/-- Joint measurability of the negative-part gain integrand in the velocity
pair and the normal together.

Proved directly rather than by composing lower-arity versions, following the
same shape as the two-variable measurability of the gain integrand. -/
theorem measurable_collisionNegativeGainIntegrand_prod
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d) :
    Measurable (fun p : (Boltzmann.Velocity d × Boltzmann.Velocity d) ×
        CollisionNormal d ↦
      collisionNegativeGainIntegrand f x p.1.1 p.1.2 p.2) := by
  have hk : Measurable (fun p : (Boltzmann.Velocity d × Boltzmann.Velocity d) ×
      CollisionNormal d ↦
      ENNReal.ofReal (max (-collisionCoefficient p.1.1 p.1.2
        (p.2 : Boltzmann.Velocity d)) 0)) := by
    unfold collisionCoefficient
    fun_prop
  have hfirst : Measurable (fun p :
      (Boltzmann.Velocity d × Boltzmann.Velocity d) × CollisionNormal d ↦
      (x, postVelocity p.1.1 p.1.2 (p.2 : Boltzmann.Velocity d))) := by
    unfold postVelocity collisionCoefficient
    fun_prop
  have hsecond : Measurable (fun p :
      (Boltzmann.Velocity d × Boltzmann.Velocity d) × CollisionNormal d ↦
      (x, postPartnerVelocity p.1.1 p.1.2 (p.2 : Boltzmann.Velocity d))) := by
    unfold postPartnerVelocity collisionCoefficient
    fun_prop
  exact (hk.mul (hf.comp hfirst)).mul (hf.comp hsecond)

set_option maxHeartbeats 1000000 in
/-- Reversing the normal, applied inside the two velocity integrals: the total
gain integral is the total integral of the negative-part form. -/
theorem lintegral_collisionGain_eq_negGain {f : NonnegativePhaseDensity d}
    (hf : Measurable f) (x : Boltzmann.Position d) :
    (∫⁻ v : Boltzmann.Velocity d, collisionGain f x v ∂volume) =
      ∫⁻ v : Boltzmann.Velocity d, ∫⁻ v₁ : Boltzmann.Velocity d,
        ∫⁻ ω : CollisionNormal d,
          collisionNegativeGainIntegrand f x v v₁ ω
          ∂collisionSphereMeasure d ∂volume ∂volume := by
  refine lintegral_congr fun v ↦ ?_
  refine lintegral_congr fun v₁ ↦ ?_
  exact (lintegral_collisionNegativeGainIntegrand hf x v v₁).symm

set_option maxHeartbeats 1000000 in
/-- Tonelli: the two velocity integrals combine into one over the pair, and the
normal integral moves outside.

Finiteness of the collision sphere measure is what makes the interchange
available; joint measurability is the explicit hypothesis. -/
theorem lintegral_negGain_swap {f : NonnegativePhaseDensity d}
    (hf : Measurable f) (x : Boltzmann.Position d) :
    (∫⁻ v : Boltzmann.Velocity d, ∫⁻ v₁ : Boltzmann.Velocity d,
        ∫⁻ ω : CollisionNormal d,
          collisionNegativeGainIntegrand f x v v₁ ω
          ∂collisionSphereMeasure d ∂volume ∂volume) =
      ∫⁻ ω : CollisionNormal d,
        ∫⁻ p : Boltzmann.Velocity d × Boltzmann.Velocity d,
          collisionNegativeGainIntegrand f x p.1 p.2 ω
          ∂(volume.prod volume) ∂collisionSphereMeasure d := by
  have hinner : AEMeasurable
      (Function.uncurry fun v v₁ ↦ ∫⁻ ω : CollisionNormal d,
        collisionNegativeGainIntegrand f x v v₁ ω
        ∂collisionSphereMeasure d)
      ((volume : Measure (Boltzmann.Velocity d)).prod volume) :=
    (Measurable.lintegral_prod_right'
      (measurable_collisionNegativeGainIntegrand_prod hf x)).aemeasurable
  rw [lintegral_lintegral hinner]
  exact lintegral_lintegral_swap
    (measurable_collisionNegativeGainIntegrand_prod hf x).aemeasurable

set_option maxHeartbeats 1000000 in
/-- Joint measurability of the loss integrand in the velocity pair and the
normal together, proved directly for the same reason as its gain counterpart. -/
theorem measurable_collisionLossIntegrand_prod {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d) :
    Measurable (fun p : (Boltzmann.Velocity d × Boltzmann.Velocity d) ×
        CollisionNormal d ↦
      collisionLossIntegrand f x p.1.1 p.1.2 p.2) := by
  have hk : Measurable (fun p : (Boltzmann.Velocity d × Boltzmann.Velocity d) ×
      CollisionNormal d ↦ collisionKernelENNReal p.1.1 p.1.2 p.2) := by
    unfold collisionKernelENNReal collisionKernel collisionCoefficient
    fun_prop
  have hfirst : Measurable (fun p :
      (Boltzmann.Velocity d × Boltzmann.Velocity d) × CollisionNormal d ↦
      (x, p.1.1)) := by fun_prop
  have hsecond : Measurable (fun p :
      (Boltzmann.Velocity d × Boltzmann.Velocity d) × CollisionNormal d ↦
      (x, p.1.2)) := by fun_prop
  exact (hk.mul (hf.comp hfirst)).mul (hf.comp hsecond)

set_option maxHeartbeats 1000000 in
/-- The fixed-normal change of variables, applied under the outer normal
integral.  The product measure on the velocity pair is bridged to the ambient
volume first. -/
theorem lintegral_negGain_eq_loss_swapped {f : NonnegativePhaseDensity d} (x : Boltzmann.Position d) :
    (∫⁻ ω : CollisionNormal d,
        ∫⁻ p : Boltzmann.Velocity d × Boltzmann.Velocity d,
          collisionNegativeGainIntegrand f x p.1 p.2 ω
          ∂(volume.prod volume) ∂collisionSphereMeasure d) =
      ∫⁻ ω : CollisionNormal d,
        ∫⁻ p : Boltzmann.Velocity d × Boltzmann.Velocity d,
          collisionLossIntegrand f x p.1 p.2 ω
          ∂(volume.prod volume) ∂collisionSphereMeasure d := by
  rw [← Measure.volume_eq_prod]
  exact lintegral_congr fun ω ↦
    lintegral_collisionNegativeGain_eq_loss x ω

set_option maxHeartbeats 1000000 in
/-- The same Tonelli interchange as for the gain side, on the loss side. -/
theorem lintegral_collisionLoss_swap {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d) :
    (∫⁻ v : Boltzmann.Velocity d, collisionLoss f x v ∂volume) =
      ∫⁻ ω : CollisionNormal d,
        ∫⁻ p : Boltzmann.Velocity d × Boltzmann.Velocity d,
          collisionLossIntegrand f x p.1 p.2 ω
          ∂(volume.prod volume) ∂collisionSphereMeasure d := by
  have hinner : AEMeasurable
      (Function.uncurry fun v v₁ ↦ ∫⁻ ω : CollisionNormal d,
        collisionLossIntegrand f x v v₁ ω ∂collisionSphereMeasure d)
      ((volume : Measure (Boltzmann.Velocity d)).prod volume) :=
    (Measurable.lintegral_prod_right' (measurable_collisionLossIntegrand_prod hf x)).aemeasurable
  simp only [collisionLoss]
  rw [lintegral_lintegral hinner]
  exact lintegral_lintegral_swap (measurable_collisionLossIntegrand_prod hf x).aemeasurable

set_option maxHeartbeats 1000000 in
/-- **The gain/loss exchange.**  Integrated over the velocity, the gain and
loss terms of the collision operator have the same total.

The chain is: reverse the normal inside the velocity integrals, combine those
into one over the pair and move the normal integral outside, apply the collision
map at each fixed normal, and undo the interchange on the loss side.
Measurability of the density is the only hypothesis. -/
theorem lintegral_collisionGain_eq_collisionLoss {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d) :
    (∫⁻ v : Boltzmann.Velocity d, collisionGain f x v ∂volume) =
      ∫⁻ v : Boltzmann.Velocity d, collisionLoss f x v ∂volume :=
  ((lintegral_collisionGain_eq_negGain hf x).trans
      ((lintegral_negGain_swap hf x).trans (lintegral_negGain_eq_loss_swapped x))).trans
    (lintegral_collisionLoss_swap hf x).symm

end

end Boltzmann.HardSphere
