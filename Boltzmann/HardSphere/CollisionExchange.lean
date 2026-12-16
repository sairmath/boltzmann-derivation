module

public import Boltzmann.Kinetic.CollisionOperator
public import Boltzmann.HardSphere.CollisionMeasure
public import Boltzmann.Kinetic.Mass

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

@[expose] public section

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

set_option maxHeartbeats 1000000 in
/-- Joint measurability of the gain integrand in the velocity pair and the
normal together. -/
theorem measurable_collisionGainIntegrand_prod {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d) :
    Measurable (fun p : (Boltzmann.Velocity d × Boltzmann.Velocity d) ×
        CollisionNormal d ↦
      collisionGainIntegrand f x p.1.1 p.1.2 p.2) := by
  have hk : Measurable (fun p : (Boltzmann.Velocity d × Boltzmann.Velocity d) ×
      CollisionNormal d ↦ collisionKernelENNReal p.1.1 p.1.2 p.2) := by
    unfold collisionKernelENNReal collisionKernel collisionCoefficient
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
/-- The gain term is measurable in the velocity, by integrating the joint
measurability over the partner velocity and the normal. -/
theorem measurable_collisionGain_marginal {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d) :
    Measurable (fun v : Boltzmann.Velocity d ↦ collisionGain f x v) := by
  simp only [collisionGain]
  exact Measurable.lintegral_prod_right'
    (Measurable.lintegral_prod_right' (measurable_collisionGainIntegrand_prod hf x))

set_option maxHeartbeats 1000000 in
/-- The loss term is measurable in the velocity, for the same reason. -/
theorem measurable_collisionLoss_marginal {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d) :
    Measurable (fun v : Boltzmann.Velocity d ↦ collisionLoss f x v) := by
  simp only [collisionLoss]
  exact Measurable.lintegral_prod_right'
    (Measurable.lintegral_prod_right' (measurable_collisionLossIntegrand_prod hf x))

set_option maxHeartbeats 1000000 in
/-- **The collision operator integrates to zero in the velocity.**

This is the collision half of mass conservation.  It follows from the gain/loss
exchange once the real-valued difference can be split, which is what the two
integrability hypotheses provide.

Every analytic obligation is visible.  The finiteness certificates are a
hypothesis because the operator cannot be formed without them, and because
without finiteness the passage to real values would turn an infinite total into
zero and make the conclusion vacuous rather than true.  The two integrability
hypotheses are what let the integral of a difference be the difference of
integrals.  Measurability of the two terms is *not* a hypothesis: it is derived
from measurability of the density. -/
theorem integral_collisionOperator_eq_zero {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d)
    (hfin : ∀ v : Boltzmann.Velocity d, CollisionIntegralsFinite f x v)
    (hgainInt : Integrable (fun v : Boltzmann.Velocity d ↦
      (collisionGain f x v).toReal) volume)
    (hlossInt : Integrable (fun v : Boltzmann.Velocity d ↦
      (collisionLoss f x v).toReal) volume) :
    (∫ v : Boltzmann.Velocity d, collisionOperator f x v (hfin v) ∂volume)
      = 0 := by
  have hGlt : ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      collisionGain f x v < ⊤ :=
    Filter.Eventually.of_forall fun v ↦ lt_top_iff_ne_top.2 (hfin v).gain_ne_top
  have hLlt : ∀ᵐ v : Boltzmann.Velocity d ∂volume,
      collisionLoss f x v < ⊤ :=
    Filter.Eventually.of_forall fun v ↦ lt_top_iff_ne_top.2 (hfin v).loss_ne_top
  have expand : (fun v : Boltzmann.Velocity d ↦
      collisionOperator f x v (hfin v)) =
      fun v : Boltzmann.Velocity d ↦
        (collisionGain f x v).toReal - (collisionLoss f x v).toReal := rfl
  rw [expand, integral_sub hgainInt hlossInt, integral_toReal (measurable_collisionGain_marginal hf x).aemeasurable hGlt,
    integral_toReal (measurable_collisionLoss_marginal hf x).aemeasurable hLlt, lintegral_collisionGain_eq_collisionLoss hf x,
    sub_self]

set_option maxHeartbeats 1000000 in
/-- The collision operator integrates to zero over the whole phase point, not
just over the velocity.

This is the velocity statement integrated over positions.  The product
integrability is a hypothesis because Fubini needs it and nothing here supplies
it; the per-position integrability hypotheses are the ones the velocity
statement already required. -/
theorem integral_collisionOperator_phase_eq_zero {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (hfin : ∀ (x : Boltzmann.Position d) (v : Boltzmann.Velocity d),
      CollisionIntegralsFinite f x v)
    (hgainInt : ∀ x : Boltzmann.Position d,
      Integrable (fun v : Boltzmann.Velocity d ↦
        (collisionGain f x v).toReal) volume)
    (hlossInt : ∀ x : Boltzmann.Position d,
      Integrable (fun v : Boltzmann.Velocity d ↦
        (collisionLoss f x v).toReal) volume)
    (hprod : Integrable (fun z : Boltzmann.PhasePoint d ↦
      collisionOperator f z.1 z.2 (hfin z.1 z.2))
      (volume.prod volume)) :
    (∫ z : Boltzmann.PhasePoint d,
        collisionOperator f z.1 z.2 (hfin z.1 z.2) ∂volume) = 0 := by
  rw [Measure.volume_eq_prod, integral_prod _ hprod]
  have inner : ∀ x : Boltzmann.Position d,
      (∫ v : Boltzmann.Velocity d,
        collisionOperator f x v (hfin x v) ∂volume) = 0 :=
    fun x ↦ integral_collisionOperator_eq_zero hf x (hfin x)
      (hgainInt x) (hlossInt x)
  simp [inner]

set_option maxHeartbeats 1000000 in
/-- The collision operator read at a transported point integrates to the same
value as read at the point itself.

Free transport preserves phase-space measure, so this is its change of
variables.  The finiteness certificates are taken in universally quantified
form so that both sides mention the same certificate at the same point;
supplying them pointwise would leave the two sides with certificates the
rewrite cannot match. -/
theorem integral_collisionOperator_backTransport {g : NonnegativePhaseDensity d}
    (hfin : ∀ (x : Boltzmann.Position d) (v : Boltzmann.Velocity d),
      CollisionIntegralsFinite g x v)
    (r : ℝ) :
    (∫ z : Boltzmann.PhasePoint d,
        collisionOperator g (freeTransport r z).1 (freeTransport r z).2
          (hfin (freeTransport r z).1 (freeTransport r z).2) ∂volume) =
      ∫ z : Boltzmann.PhasePoint d,
        collisionOperator g z.1 z.2 (hfin z.1 z.2) ∂volume :=
  MeasurePreserving.integral_comp (measurePreserving_freeTransport r)
    (freeTransportMeasurableEquiv r).measurableEmbedding
    (fun z ↦ collisionOperator g z.1 z.2 (hfin z.1 z.2))

set_option maxHeartbeats 1000000 in
/-- The collision operator, read at a transported point, still integrates to
zero over phase space.

This is the form the Duhamel term needs: its integrand reads the collision
operator at the back-transported point rather than at the point of
integration. -/
theorem integral_collisionOperator_backTransport_eq_zero {g : NonnegativePhaseDensity d} (hg : Measurable g)
    (hfin : ∀ (x : Boltzmann.Position d) (v : Boltzmann.Velocity d),
      CollisionIntegralsFinite g x v)
    (hgainInt : ∀ x : Boltzmann.Position d,
      Integrable (fun v : Boltzmann.Velocity d ↦
        (collisionGain g x v).toReal) volume)
    (hlossInt : ∀ x : Boltzmann.Position d,
      Integrable (fun v : Boltzmann.Velocity d ↦
        (collisionLoss g x v).toReal) volume)
    (hprod : Integrable (fun z : Boltzmann.PhasePoint d ↦
      collisionOperator g z.1 z.2 (hfin z.1 z.2)) (volume.prod volume))
    (r : ℝ) :
    (∫ z : Boltzmann.PhasePoint d,
        collisionOperator g (freeTransport r z).1 (freeTransport r z).2
          (hfin (freeTransport r z).1 (freeTransport r z).2) ∂volume) = 0 :=
  (integral_collisionOperator_backTransport hfin r).trans
    (integral_collisionOperator_phase_eq_zero hg hfin hgainInt hlossInt hprod)

end

end Boltzmann.HardSphere
