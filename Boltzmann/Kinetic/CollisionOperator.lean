module

public import Boltzmann.HardSphere.Collision
public import Boltzmann.HardSphere.SphereMeasure
public import Boltzmann.HardSphere.CollisionNormalReversal

/-!
# Hard-sphere Boltzmann collision operator

This file encodes the collision term in equations (1.13)-(1.14).  The gain
and loss terms are first defined as nonnegative extended integrals.  A
real-valued gain-minus-loss operator can only be formed from an explicit
finiteness certificate, so nonintegrable expressions are not silently mapped
to zero.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The positive-part hard-sphere collision kernel
`((v-v₁) · ω)₊` from equation (1.13). -/
def collisionKernel {d : ℕ} (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ :=
  max (Boltzmann.HardSphere.collisionCoefficient v v₁ (ω : Boltzmann.Velocity d)) 0

/-- The collision kernel as an extended nonnegative number for use in
`lintegral`. -/
def collisionKernelENNReal {d : ℕ} (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ≥0∞ :=
  ENNReal.ofReal (collisionKernel v v₁ ω)

theorem collisionKernel_nonneg {d : ℕ} (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    0 ≤ collisionKernel v v₁ ω :=
  le_max_right _ _

/-- The real positive-part kernel is jointly continuous in all integration
variables. -/
theorem continuous_collisionKernel {d : ℕ} :
    Continuous (fun p :
      (Boltzmann.Velocity d × Boltzmann.Velocity d) ×
        Boltzmann.HardSphere.CollisionNormal d =>
      collisionKernel p.1.1 p.1.2 p.2) := by
  unfold collisionKernel Boltzmann.HardSphere.collisionCoefficient
  fun_prop

/-- The extended nonnegative collision kernel is jointly measurable. -/
theorem measurable_collisionKernelENNReal {d : ℕ} :
    Measurable (fun p :
      (Boltzmann.Velocity d × Boltzmann.Velocity d) ×
        Boltzmann.HardSphere.CollisionNormal d =>
      collisionKernelENNReal p.1.1 p.1.2 p.2) := by
  exact ENNReal.measurable_ofReal.comp continuous_collisionKernel.measurable

/-- A nonnegative one-particle phase density used by the gain and loss
integrals. -/
abbrev NonnegativePhaseDensity (d : ℕ) := Boltzmann.PhasePoint d → ℝ≥0∞

/-- Under the collision map at a fixed unit normal the kernel becomes the
negative part of the same coefficient, not the positive part.

This is the reason the gain and loss integrals are not exchanged by the
collision map alone: the change of variables is measure preserving, but the
kernel is not invariant under it. -/
theorem collisionKernel_post {d : ℕ} (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionKernel (Boltzmann.HardSphere.postVelocity v v₁ ω)
        (Boltzmann.HardSphere.postPartnerVelocity v v₁ ω) ω =
      max (-Boltzmann.HardSphere.collisionCoefficient v v₁ (ω : Boltzmann.Velocity d)) 0 := by
  rw [collisionKernel,
    Boltzmann.HardSphere.collisionCoefficient_post v v₁ (ω : Boltzmann.Velocity d)
      (Boltzmann.HardSphere.CollisionNormal.norm_coe ω)]

/-- Swapping the two velocities and reversing the normal leaves the kernel
unchanged.

This is the symmetry the gain/loss exchange actually uses; what it still needs,
and what the library does not have, is invariance of the collision sphere
measure under reversing the normal. -/
theorem collisionKernel_swap_neg {d : ℕ} (v v₁ ω : Boltzmann.Velocity d) :
    max (Boltzmann.HardSphere.collisionCoefficient v₁ v (-ω)) 0 =
      max (Boltzmann.HardSphere.collisionCoefficient v v₁ ω) 0 := by
  rw [Boltzmann.HardSphere.collisionCoefficient_swap_neg]

/-- The pointwise gain integrand before integration in `v₁` and `ω`. -/
def collisionGainIntegrand {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ≥0∞ :=
  collisionKernelENNReal v v₁ ω *
    f (x, Boltzmann.HardSphere.postVelocity v v₁ (ω : Boltzmann.Velocity d)) *
    f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁ (ω : Boltzmann.Velocity d))

/-- The pointwise loss integrand before integration in `v₁` and `ω`. -/
def collisionLossIntegrand {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ≥0∞ :=
  collisionKernelENNReal v v₁ ω * f (x, v) * f (x, v₁)

/-- Reversing the normal turns the kernel into the negative part of the same
coefficient, while leaving the outgoing velocities alone.

Together with `collisionMap_neg` this is the substitution that starts the
gain/loss exchange: the outgoing product is untouched and only the kernel
changes. -/
theorem collisionKernel_normalNeg {d : ℕ} (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionKernel v v₁ (Boltzmann.HardSphere.collisionNormalNeg ω) =
      max (-Boltzmann.HardSphere.collisionCoefficient v v₁
        (ω : Boltzmann.Velocity d)) 0 := by
  show max (Boltzmann.HardSphere.collisionCoefficient v v₁
      (-(ω : Boltzmann.Velocity d))) 0 = _
  rw [Boltzmann.HardSphere.collisionCoefficient_neg]

/-- The gain integrand is unchanged by reversing the normal except in its
kernel factor. -/
theorem collisionGainIntegrand_normalNeg {d : ℕ}
    (f : NonnegativePhaseDensity d) (x : Boltzmann.Position d)
    (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionGainIntegrand f x v v₁
        (Boltzmann.HardSphere.collisionNormalNeg ω) =
      collisionKernelENNReal v v₁
          (Boltzmann.HardSphere.collisionNormalNeg ω) *
        f (x, Boltzmann.HardSphere.postVelocity v v₁
          (ω : Boltzmann.Velocity d)) *
        f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁
          (ω : Boltzmann.Velocity d)) := by
  show collisionKernelENNReal v v₁ _ *
      f (x, Boltzmann.HardSphere.postVelocity v v₁
        (-(ω : Boltzmann.Velocity d))) *
      f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁
        (-(ω : Boltzmann.Velocity d))) = _
  rw [Boltzmann.HardSphere.postVelocity_neg,
    Boltzmann.HardSphere.postPartnerVelocity_neg]

/-- Joint measurability of the gain integrand for a measurable density. -/
theorem measurable_collisionGainIntegrand {d : ℕ}
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    Measurable (fun p :
      Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
      collisionGainIntegrand f x v p.1 p.2) := by
  have hk : Measurable (fun p :
      Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
      collisionKernelENNReal v p.1 p.2) := by
    unfold collisionKernelENNReal collisionKernel
      Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hfirst : Measurable (fun p :
      Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
      (x, Boltzmann.HardSphere.postVelocity v p.1
        (p.2 : Boltzmann.Velocity d))) := by
    unfold Boltzmann.HardSphere.postVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hsecond : Measurable (fun p :
      Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
      (x, Boltzmann.HardSphere.postPartnerVelocity v p.1
        (p.2 : Boltzmann.Velocity d))) := by
    unfold Boltzmann.HardSphere.postPartnerVelocity
      Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  exact (hk.mul (hf.comp hfirst)).mul (hf.comp hsecond)

/-- Joint measurability of the loss integrand for a measurable density. -/
theorem measurable_collisionLossIntegrand {d : ℕ}
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    Measurable (fun p :
      Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
      collisionLossIntegrand f x v p.1 p.2) := by
  have hk : Measurable (fun p :
      Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
      collisionKernelENNReal v p.1 p.2) := by
    unfold collisionKernelENNReal collisionKernel
      Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hv₁ : Measurable (fun p :
      Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d =>
      (x, p.1)) := by
    fun_prop
  exact (hk.mul measurable_const).mul (hf.comp hv₁)

/-- The gain integrand with the kernel replaced by the negative part of the
same coefficient, the outgoing product left alone.

This is what reversing the normal turns the gain integrand into. -/
def collisionNegativeGainIntegrand {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ≥0∞ :=
  ENNReal.ofReal
      (max (-Boltzmann.HardSphere.collisionCoefficient v v₁
        (ω : Boltzmann.Velocity d)) 0) *
    f (x, Boltzmann.HardSphere.postVelocity v v₁ (ω : Boltzmann.Velocity d)) *
    f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁
      (ω : Boltzmann.Velocity d))

set_option maxHeartbeats 1000000 in
/-- Pointwise: reversing the normal turns the gain integrand into its
negative-part form. -/
theorem collisionGainIntegrand_normalNeg_eq {d : ℕ}
    (f : NonnegativePhaseDensity d) (x : Boltzmann.Position d)
    (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionGainIntegrand f x v v₁
        (Boltzmann.HardSphere.collisionNormalNeg ω) =
      collisionNegativeGainIntegrand f x v v₁ ω := by
  rw [collisionGainIntegrand_normalNeg]
  unfold collisionNegativeGainIntegrand collisionKernelENNReal
  rw [collisionKernel_normalNeg]

set_option maxHeartbeats 800000 in
/-- Measurability of the gain integrand in the normal alone.

Proved directly rather than by composing the two-variable version with a
constant-pair map: that composition is what made the change of variables below
time out, and the direct proof mirrors the two-variable one. -/
theorem measurable_collisionGainIntegrand_normal {d : ℕ}
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d) :
    Measurable (fun ω : Boltzmann.HardSphere.CollisionNormal d ↦
      collisionGainIntegrand f x v v₁ ω) := by
  have hk : Measurable (fun ω : Boltzmann.HardSphere.CollisionNormal d ↦
      collisionKernelENNReal v v₁ ω) := by
    unfold collisionKernelENNReal collisionKernel
      Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hfirst : Measurable (fun ω : Boltzmann.HardSphere.CollisionNormal d ↦
      (x, Boltzmann.HardSphere.postVelocity v v₁
        (ω : Boltzmann.Velocity d))) := by
    unfold Boltzmann.HardSphere.postVelocity
      Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hsecond : Measurable (fun ω : Boltzmann.HardSphere.CollisionNormal d ↦
      (x, Boltzmann.HardSphere.postPartnerVelocity v v₁
        (ω : Boltzmann.Velocity d))) := by
    unfold Boltzmann.HardSphere.postPartnerVelocity
      Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  exact (hk.mul (hf.comp hfirst)).mul (hf.comp hsecond)

set_option maxHeartbeats 800000 in
/-- Reversing the normal is a change of variables under the sphere integral of
the gain integrand.

This is reflection invariance of the collision sphere measure, applied. -/
theorem lintegral_collisionGainIntegrand_normalNeg {d : ℕ}
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d) :
    (∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        collisionGainIntegrand f x v v₁
          (Boltzmann.HardSphere.collisionNormalNeg ω)
        ∂Boltzmann.HardSphere.collisionSphereMeasure d) =
      ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        collisionGainIntegrand f x v v₁ ω
        ∂Boltzmann.HardSphere.collisionSphereMeasure d :=
  (Boltzmann.HardSphere.measurePreserving_collisionNormalNeg
    (d := d)).lintegral_comp (measurable_collisionGainIntegrand_normal hf x v v₁)

set_option maxHeartbeats 800000 in
/-- The negative-part form integrates to the same value as the gain integrand
over the normals.

This is the first of the two changes of variables in the gain/loss exchange:
the outgoing product is untouched and only the kernel moves, from the positive
part to the negative part and back. -/
theorem lintegral_collisionNegativeGainIntegrand {d : ℕ}
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d) :
    (∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        collisionNegativeGainIntegrand f x v v₁ ω
        ∂Boltzmann.HardSphere.collisionSphereMeasure d) =
      ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        collisionGainIntegrand f x v v₁ ω
        ∂Boltzmann.HardSphere.collisionSphereMeasure d := by
  refine Eq.trans ?_ (lintegral_collisionGainIntegrand_normalNeg hf x v v₁)
  exact lintegral_congr fun ω ↦
    (collisionGainIntegrand_normalNeg_eq f x v v₁ ω).symm

/-- The nonnegative gain integral in equation (1.13), with outer `v₁`
integration and inner integration over the full unit sphere. -/
def collisionGain {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) : ℝ≥0∞ :=
  ∫⁻ v₁ : Boltzmann.Velocity d,
    ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
      collisionGainIntegrand f x v v₁ ω
      ∂Boltzmann.HardSphere.collisionSphereMeasure d
    ∂volume

/-- The nonnegative loss integral in equation (1.13), with exactly the same
kernel and measures as the gain integral. -/
def collisionLoss {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) : ℝ≥0∞ :=
  ∫⁻ v₁ : Boltzmann.Velocity d,
    ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
      collisionLossIntegrand f x v v₁ ω
      ∂Boltzmann.HardSphere.collisionSphereMeasure d
    ∂volume

/-- Finiteness evidence needed to form the real gain-minus-loss expression. -/
structure CollisionIntegralsFinite {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) : Prop where
  gain_ne_top : collisionGain f x v ≠ ⊤
  loss_ne_top : collisionLoss f x v ≠ ⊤

/-- The real-valued hard-sphere collision operator from equation (1.13).
There is no factor `1/2` and no factor involving `ε`. -/
def collisionOperator {d : ℕ} (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v : Boltzmann.Velocity d)
    (_h : CollisionIntegralsFinite f x v) : ℝ :=
  (collisionGain f x v).toReal - (collisionLoss f x v).toReal

theorem collisionOperator_eq_gain_sub_loss {d : ℕ}
    (f : NonnegativePhaseDensity d) (x : Boltzmann.Position d)
    (v : Boltzmann.Velocity d) (h : CollisionIntegralsFinite f x v) :
    collisionOperator f x v h =
      (collisionGain f x v).toReal - (collisionLoss f x v).toReal :=
  rfl

end

end Boltzmann.Kinetic
