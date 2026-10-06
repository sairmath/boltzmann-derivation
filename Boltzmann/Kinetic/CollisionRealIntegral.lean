module

public import Boltzmann.Kinetic.CollisionOperator
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact signed-real collision integral

Source: locked paper 2408.07818v3, Definition 1.4 and Theorem 1 on pages
5--7, and the complete Proposition A.1 proof on pages 188--189. This file
identifies the existing finite gain-minus-loss operator with the signed real
iterated integral in equations (1.13) and (A.6).

The only premises are measurability of the actual density and the existing
finiteness of the full gain and loss integrals. Tonelli first identifies
their joint nonnegative integrals. Finiteness then justifies real-valued
integrability and Bochner Fubini. Inner finiteness and integrability are
derived almost everywhere in the partner velocity, never required at every
partner velocity. No totalized nonintegrable integral certifies an identity.

The positive-part kernel, outgoing velocities, outer velocity measure and
inner ordinary unnormalized full-sphere surface measure are unchanged.
There is no factor of one half, no diameter factor, and no dimension
restriction beyond the dimensions supported by the existing definitions.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ}

/-- The real gain integrand with the paper's actual positive-part kernel and
post-collisional velocity factors. -/
def collisionGainRealIntegrand (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ :=
  collisionKernel v v₁ ω *
    (f (x, Boltzmann.HardSphere.postVelocity v v₁ (ω : Boltzmann.Velocity d))).toReal *
    (f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁
      (ω : Boltzmann.Velocity d))).toReal

/-- The real loss integrand with the unchanged pre-collisional factors. -/
def collisionLossRealIntegrand (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ :=
  collisionKernel v v₁ ω * (f (x, v)).toReal * (f (x, v₁)).toReal

/-- The literal signed integrand in equations (1.13) and (A.6). -/
def collisionRealIntegrand (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) : ℝ :=
  collisionKernel v v₁ ω *
    ((f (x, Boltzmann.HardSphere.postVelocity v v₁
      (ω : Boltzmann.Velocity d))).toReal *
      (f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁
        (ω : Boltzmann.Velocity d))).toReal -
      (f (x, v)).toReal * (f (x, v₁)).toReal)

/-- Exact pointwise real representation of the extended gain integrand.
Integral use below first establishes full-integral finiteness. -/
theorem collisionGainIntegrand_toReal (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    (collisionGainIntegrand f x v v₁ ω).toReal =
      collisionGainRealIntegrand f x v v₁ ω := by
  simp only [collisionGainIntegrand, collisionKernelENNReal, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (collisionKernel_nonneg v v₁ ω), collisionGainRealIntegrand]

/-- Exact pointwise real representation of the extended loss integrand. -/
theorem collisionLossIntegrand_toReal (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    (collisionLossIntegrand f x v v₁ ω).toReal =
      collisionLossRealIntegrand f x v v₁ ω := by
  simp only [collisionLossIntegrand, collisionKernelENNReal, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (collisionKernel_nonneg v v₁ ω), collisionLossRealIntegrand]

/-- The signed real integrand is exactly real gain minus real loss. -/
theorem collisionRealIntegrand_eq_gain_sub_loss (f : NonnegativePhaseDensity d)
    (x : Boltzmann.Position d) (v v₁ : Boltzmann.Velocity d)
    (ω : Boltzmann.HardSphere.CollisionNormal d) :
    collisionRealIntegrand f x v v₁ ω =
      collisionGainRealIntegrand f x v v₁ ω - collisionLossRealIntegrand f x v v₁ ω := by
  unfold collisionRealIntegrand collisionGainRealIntegrand collisionLossRealIntegrand
  ring

/-- Tonelli identifies the existing iterated gain integral with its joint
integral over the exact velocity-times-sphere measure. -/
theorem collisionGain_eq_lintegral_prod {f : NonnegativePhaseDensity d}
    (hf : Measurable f) (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    collisionGain f x v =
      ∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
        collisionGainIntegrand f x v p.1 p.2
          ∂((volume : Measure (Boltzmann.Velocity d)).prod
            (Boltzmann.HardSphere.collisionSphereMeasure d)) :=
  (lintegral_prod _ (measurable_collisionGainIntegrand hf x v).aemeasurable).symm

/-- Tonelli for the existing loss integral, without changing integration order. -/
theorem collisionLoss_eq_lintegral_prod {f : NonnegativePhaseDensity d}
    (hf : Measurable f) (x : Boltzmann.Position d) (v : Boltzmann.Velocity d) :
    collisionLoss f x v =
      ∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
        collisionLossIntegrand f x v p.1 p.2
          ∂((volume : Measure (Boltzmann.Velocity d)).prod
            (Boltzmann.HardSphere.collisionSphereMeasure d)) :=
  (lintegral_prod _ (measurable_collisionLossIntegrand hf x v).aemeasurable).symm

/-- Total gain and loss finiteness supplies inner finiteness for almost every
partner velocity. No pointwise-in-velocity strengthening is asserted. -/
theorem CollisionIntegralsFinite.ae_innerIntegrals_ne_top
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    {x : Boltzmann.Position d} {v : Boltzmann.Velocity d}
    (finite : CollisionIntegralsFinite f x v) :
    ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      (∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        collisionGainIntegrand f x v v₁ ω
          ∂Boltzmann.HardSphere.collisionSphereMeasure d) ≠ ⊤ ∧
      (∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        collisionLossIntegrand f x v v₁ ω
          ∂Boltzmann.HardSphere.collisionSphereMeasure d) ≠ ⊤ := by
  have hgain := ae_lt_top (measurable_collisionGainIntegrand hf x v).lintegral_prod_right'
    finite.gain_ne_top
  have hloss := ae_lt_top (measurable_collisionLossIntegrand hf x v).lintegral_prod_right'
    finite.loss_ne_top
  filter_upwards [hgain, hloss] with v₁ hgain hloss
  exact ⟨hgain.ne, hloss.ne⟩

/-- Genuine joint real gain integrability follows from the finite extended
gain integral, before any Bochner Fubini identity is used. -/
theorem integrable_collisionGainRealIntegrand {f : NonnegativePhaseDensity d}
    (hf : Measurable f) {x : Boltzmann.Position d} {v : Boltzmann.Velocity d}
    (finite : CollisionIntegralsFinite f x v) :
    Integrable (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
      collisionGainRealIntegrand f x v p.1 p.2)
        ((volume : Measure (Boltzmann.Velocity d)).prod
          (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
  have hfinite : (∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
      collisionGainIntegrand f x v p.1 p.2
        ∂((volume : Measure (Boltzmann.Velocity d)).prod
          (Boltzmann.HardSphere.collisionSphereMeasure d))) ≠ ⊤ := by
    rw [← collisionGain_eq_lintegral_prod hf x v]
    exact finite.gain_ne_top
  simpa only [collisionGainIntegrand_toReal] using
    integrable_toReal_of_lintegral_ne_top
      (measurable_collisionGainIntegrand hf x v).aemeasurable hfinite

/-- Genuine joint real loss integrability, with the same measure convention. -/
theorem integrable_collisionLossRealIntegrand {f : NonnegativePhaseDensity d}
    (hf : Measurable f) {x : Boltzmann.Position d} {v : Boltzmann.Velocity d}
    (finite : CollisionIntegralsFinite f x v) :
    Integrable (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
      collisionLossRealIntegrand f x v p.1 p.2)
        ((volume : Measure (Boltzmann.Velocity d)).prod
          (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
  have hfinite : (∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
      collisionLossIntegrand f x v p.1 p.2
        ∂((volume : Measure (Boltzmann.Velocity d)).prod
          (Boltzmann.HardSphere.collisionSphereMeasure d))) ≠ ⊤ := by
    rw [← collisionLoss_eq_lintegral_prod hf x v]
    exact finite.loss_ne_top
  simpa only [collisionLossIntegrand_toReal] using
    integrable_toReal_of_lintegral_ne_top
      (measurable_collisionLossIntegrand hf x v).aemeasurable hfinite

/-- The full signed real collision integrand is jointly integrable. -/
theorem integrable_collisionRealIntegrand {f : NonnegativePhaseDensity d}
    (hf : Measurable f) {x : Boltzmann.Position d} {v : Boltzmann.Velocity d}
    (finite : CollisionIntegralsFinite f x v) :
    Integrable (fun p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d ↦
      collisionRealIntegrand f x v p.1 p.2)
        ((volume : Measure (Boltzmann.Velocity d)).prod
          (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
  apply ((integrable_collisionGainRealIntegrand hf finite).sub
    (integrable_collisionLossRealIntegrand hf finite)).congr
  filter_upwards [] with p
  exact (collisionRealIntegrand_eq_gain_sub_loss f x v p.1 p.2).symm

/-- Bochner Fubini supplies genuine sphere integrability for almost every
partner velocity, directly from the joint signed-integrand proof. -/
theorem ae_integrable_collisionRealIntegrand {f : NonnegativePhaseDensity d}
    (hf : Measurable f) {x : Boltzmann.Position d} {v : Boltzmann.Velocity d}
    (finite : CollisionIntegralsFinite f x v) :
    ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      Integrable (collisionRealIntegrand f x v v₁)
        (Boltzmann.HardSphere.collisionSphereMeasure d) :=
  (integrable_collisionRealIntegrand hf finite).prod_right_ae

/-- The extended gain's finite real value is exactly the iterated real gain
integral, in the source's velocity-then-sphere order. -/
theorem collisionGain_toReal_eq_iteratedIntegral {f : NonnegativePhaseDensity d}
    (hf : Measurable f) {x : Boltzmann.Position d} {v : Boltzmann.Velocity d}
    (finite : CollisionIntegralsFinite f x v) :
    (collisionGain f x v).toReal =
      ∫ v₁ : Boltzmann.Velocity d,
        ∫ ω : Boltzmann.HardSphere.CollisionNormal d,
          collisionGainRealIntegrand f x v v₁ ω
            ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
  have hmeas := measurable_collisionGainIntegrand hf x v
  have hfinite : (∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
      collisionGainIntegrand f x v p.1 p.2
        ∂((volume : Measure (Boltzmann.Velocity d)).prod
          (Boltzmann.HardSphere.collisionSphereMeasure d))) ≠ ⊤ := by
    rw [← collisionGain_eq_lintegral_prod hf x v]
    exact finite.gain_ne_top
  rw [collisionGain_eq_lintegral_prod hf x v,
    ← integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfinite)]
  simp only [collisionGainIntegrand_toReal]
  exact integral_prod _ (integrable_collisionGainRealIntegrand hf finite)

/-- The analogous exact real-integral bridge for the loss term. -/
theorem collisionLoss_toReal_eq_iteratedIntegral {f : NonnegativePhaseDensity d}
    (hf : Measurable f) {x : Boltzmann.Position d} {v : Boltzmann.Velocity d}
    (finite : CollisionIntegralsFinite f x v) :
    (collisionLoss f x v).toReal =
      ∫ v₁ : Boltzmann.Velocity d,
        ∫ ω : Boltzmann.HardSphere.CollisionNormal d,
          collisionLossRealIntegrand f x v v₁ ω
            ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
  have hmeas := measurable_collisionLossIntegrand hf x v
  have hfinite : (∫⁻ p : Boltzmann.Velocity d × Boltzmann.HardSphere.CollisionNormal d,
      collisionLossIntegrand f x v p.1 p.2
        ∂((volume : Measure (Boltzmann.Velocity d)).prod
          (Boltzmann.HardSphere.collisionSphereMeasure d))) ≠ ⊤ := by
    rw [← collisionLoss_eq_lintegral_prod hf x v]
    exact finite.loss_ne_top
  rw [collisionLoss_eq_lintegral_prod hf x v,
    ← integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfinite)]
  simp only [collisionLossIntegrand_toReal]
  exact integral_prod _ (integrable_collisionLossRealIntegrand hf finite)

/-- The exact signed real formula of equation (1.13), with every density
factor and collision variable explicit. Fubini and subtraction are used only
after joint integrability is proved; inner exceptional velocities stay null. -/
theorem collisionOperator_eq_iteratedIntegral {f : NonnegativePhaseDensity d}
    (hf : Measurable f) {x : Boltzmann.Position d} {v : Boltzmann.Velocity d}
    (finite : CollisionIntegralsFinite f x v) :
    collisionOperator f x v finite =
      ∫ v₁ : Boltzmann.Velocity d,
        ∫ ω : Boltzmann.HardSphere.CollisionNormal d,
          collisionKernel v v₁ ω *
            ((f (x, Boltzmann.HardSphere.postVelocity v v₁
              (ω : Boltzmann.Velocity d))).toReal *
              (f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁
                (ω : Boltzmann.Velocity d))).toReal -
              (f (x, v)).toReal * (f (x, v₁)).toReal)
            ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
  change collisionOperator f x v finite =
    ∫ v₁, ∫ ω, collisionRealIntegrand f x v v₁ ω
      ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume
  simp_rw [collisionRealIntegrand_eq_gain_sub_loss]
  rw [integral_integral_sub (integrable_collisionGainRealIntegrand hf finite)
      (integrable_collisionLossRealIntegrand hf finite), collisionOperator,
    collisionGain_toReal_eq_iteratedIntegral hf finite,
    collisionLoss_toReal_eq_iteratedIntegral hf finite]

end

end Boltzmann.Kinetic
