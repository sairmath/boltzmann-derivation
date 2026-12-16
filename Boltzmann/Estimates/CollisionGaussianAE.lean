module

public import Boltzmann.Estimates.AEPairedGaussian
public import Boltzmann.Estimates.GaussianCollisionMajorant
public import Boltzmann.Kinetic.CollisionJointMeasurable

/-!
# Actual collision estimates from the essential Maxwellian bound

Source: locked paper 2408.07818v3, complete pages 5--7 and 188--189,
especially (1.13)--(1.16) and (A.6)--(A.10). The fixed-position velocity-pair
bound is first transported by the measure-preserving collision map, then
the normal and velocity-pair AE quantifiers are exchanged using a measurable
comparison set. Integrating in the original partner-velocity/full-sphere
order gives phase-AE bounds for the actual gain and loss integrals.

The source's essential bound is not strengthened to a pointwise bound. No
independent spatial coordinates are identified. The finite Gaussian majorant
depends only on velocity and the supplied parameters, not on position or the
density. These are phase-AE estimates, not time-integrability conclusions.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ} {f : NonnegativePhaseDensity d} {A b : ℝ}

/-- Joint measurability permits exchanging the normal and velocity-pair AE
quantifiers, after the same-position collision change of variables. -/
theorem ae_ae_ae_ae_collisionGainIntegrand_le_gaussian_of_essSup
    (hf : Measurable f)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ v : Boltzmann.Velocity d ∂volume,
        ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
          ∀ᵐ ω : Boltzmann.HardSphere.CollisionNormal d
              ∂Boltzmann.HardSphere.collisionSphereMeasure d,
            collisionGainIntegrand f x v v₁ ω ≤
              (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
                (collisionKernelENNReal v v₁ ω *
                  ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))) := by
  filter_upwards [ae_allNormal_ae_postCollision_velocityPair_product_le_gaussian_of_essSup
    bound] with x hx
  have hfirst : Measurable (fun p : Boltzmann.HardSphere.CollisionNormal d ×
      (Boltzmann.Velocity d × Boltzmann.Velocity d) ↦
      (x, Boltzmann.HardSphere.postVelocity p.2.1 p.2.2 p.1)) := by
    unfold Boltzmann.HardSphere.postVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hsecond : Measurable (fun p : Boltzmann.HardSphere.CollisionNormal d ×
      (Boltzmann.Velocity d × Boltzmann.Velocity d) ↦
      (x, Boltzmann.HardSphere.postPartnerVelocity p.2.1 p.2.2 p.1)) := by
    unfold Boltzmann.HardSphere.postPartnerVelocity Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  have hright : Measurable (fun p : Boltzmann.HardSphere.CollisionNormal d ×
      (Boltzmann.Velocity d × Boltzmann.Velocity d) ↦
      ENNReal.ofReal A ^ 2 *
        (ENNReal.ofReal (Real.exp (-b * ‖p.2.1‖ ^ 2)) *
          ENNReal.ofReal (Real.exp (-b * ‖p.2.2‖ ^ 2)))) := by
    fun_prop
  have hset := measurableSet_le ((hf.comp hfirst).mul (hf.comp hsecond)) hright
  have reversed := (Measure.ae_ae_comm
    (μ := Boltzmann.HardSphere.collisionSphereMeasure d)
    (ν := (volume : Measure (Boltzmann.Velocity d × Boltzmann.Velocity d)))
    hset).mp (Filter.Eventually.of_forall hx)
  rw [Measure.volume_eq_prod] at reversed
  filter_upwards [Measure.ae_ae_of_ae_prod reversed] with v hv
  filter_upwards [hv] with v₁ hv₁
  filter_upwards [hv₁] with ω hproduct
  calc
    collisionGainIntegrand f x v v₁ ω = collisionKernelENNReal v v₁ ω *
        (f (x, Boltzmann.HardSphere.postVelocity v v₁ ω) *
          f (x, Boltzmann.HardSphere.postPartnerVelocity v v₁ ω)) := by
      rw [collisionGainIntegrand, mul_assoc]
    _ ≤ collisionKernelENNReal v v₁ ω *
        (ENNReal.ofReal A ^ 2 *
          (ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))) :=
      mul_le_mul_right hproduct _
    _ = _ := by ring

/-- The incoming pair bound already gives the loss estimate in the original
integration order; it requires no change of collision variables. -/
theorem ae_ae_ae_all_collisionLossIntegrand_le_gaussian_of_essSup
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ v : Boltzmann.Velocity d ∂volume,
        ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
          ∀ ω : Boltzmann.HardSphere.CollisionNormal d,
            collisionLossIntegrand f x v v₁ ω ≤
              (ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) *
                (collisionKernelENNReal v v₁ ω *
                  ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))) := by
  filter_upwards [ae_ae_velocityPair_product_le_gaussian_of_essSup bound] with x hx
  rw [Measure.volume_eq_prod] at hx
  filter_upwards [Measure.ae_ae_of_ae_prod hx] with v hv
  filter_upwards [hv] with v₁ hproduct
  intro ω
  calc
    collisionLossIntegrand f x v v₁ ω =
        collisionKernelENNReal v v₁ ω * (f (x, v) * f (x, v₁)) := by
      rw [collisionLossIntegrand, mul_assoc]
    _ ≤ collisionKernelENNReal v v₁ ω *
        (ENNReal.ofReal A ^ 2 *
          (ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)) *
            ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))) :=
      mul_le_mul_right hproduct _
    _ = _ := by ring

/-- The paper's essential bound controls both actual collision integrals
for almost every phase point by the same explicit velocity-only majorant. -/
theorem ae_collisionGainLoss_le_gaussianMajorant_of_essSup
    (hf : Measurable f)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      collisionGain f z.1 z.2 ≤ gaussianCollisionMajorant A b z.2 ∧
        collisionLoss f z.1 z.2 ≤ gaussianCollisionMajorant A b z.2 := by
  have hfamily : Measurable (fun p : Unit × Boltzmann.PhasePoint d ↦ f p.2) :=
    hf.comp measurable_snd
  have gainFamily := measurable_collisionGain_with_parameter
    (α := Unit) (d := d) (F := fun _ : Unit ↦ f) hfamily
  have hgain : Measurable (fun z : Boltzmann.PhasePoint d ↦ collisionGain f z.1 z.2) :=
    gainFamily.of_uncurry_left
      (f := fun _ : Unit ↦ fun z : Boltzmann.PhasePoint d ↦ collisionGain f z.1 z.2) (x := ())
  have lossFamily := measurable_collisionLoss_with_parameter
    (α := Unit) (d := d) (F := fun _ : Unit ↦ f) hfamily
  have hloss : Measurable (fun z : Boltzmann.PhasePoint d ↦ collisionLoss f z.1 z.2) :=
    lossFamily.of_uncurry_left
      (f := fun _ : Unit ↦ fun z : Boltzmann.PhasePoint d ↦ collisionLoss f z.1 z.2) (x := ())
  have hmajorant : Measurable (fun z : Boltzmann.PhasePoint d ↦
      gaussianCollisionMajorant A b z.2) :=
    (measurable_gaussianCollisionMajorant (d := d) A b).comp measurable_snd
  have hset : MeasurableSet {z : Boltzmann.PhasePoint d |
      collisionGain f z.1 z.2 ≤ gaussianCollisionMajorant A b z.2 ∧
        collisionLoss f z.1 z.2 ≤ gaussianCollisionMajorant A b z.2} :=
    (measurableSet_le hgain hmajorant).inter (measurableSet_le hloss hmajorant)
  rw [Boltzmann.phasePoint_volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae hset).mpr
  filter_upwards [ae_ae_ae_ae_collisionGainIntegrand_le_gaussian_of_essSup hf bound,
    ae_ae_ae_all_collisionLossIntegrand_le_gaussian_of_essSup bound] with x hxgain hxloss
  filter_upwards [hxgain, hxloss] with v hvgain hvloss
  let C := ENNReal.ofReal A ^ 2 * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have integration : (∫⁻ v₁ : Boltzmann.Velocity d,
      ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
        C * (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
        ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume) =
      gaussianCollisionMajorant A b v := by
    simp_rw [lintegral_const_mul' C _ hC]
    rfl
  constructor
  · calc
      collisionGain f x v ≤ ∫⁻ v₁ : Boltzmann.Velocity d,
          ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
            C * (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
            ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [hvgain] with v₁ hv₁
        exact lintegral_mono_ae hv₁
      _ = _ := integration
  · calc
      collisionLoss f x v ≤ ∫⁻ v₁ : Boltzmann.Velocity d,
          ∫⁻ ω : Boltzmann.HardSphere.CollisionNormal d,
            C * (collisionKernelENNReal v v₁ ω * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2)))
            ∂Boltzmann.HardSphere.collisionSphereMeasure d ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [hvloss] with v₁ hv₁
        exact lintegral_mono hv₁
      _ = _ := integration

/-- Both actual collision integrals are finite almost everywhere under
the measurable-density essential Maxwellian bound, when its weight is positive. -/
theorem ae_collisionIntegralsFinite_of_essSup
    (hf : Measurable f) (hb : 0 < b)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume, CollisionIntegralsFinite f z.1 z.2 := by
  filter_upwards [ae_collisionGainLoss_le_gaussianMajorant_of_essSup hf bound] with z hz
  exact ⟨ne_top_of_le_ne_top (gaussianCollisionMajorant_ne_top A hb z.2) hz.1,
    ne_top_of_le_ne_top (gaussianCollisionMajorant_ne_top A hb z.2) hz.2⟩

/-- The real collision operator, wherever its existing domain certificates
are supplied, has the same finite velocity-only majorant almost everywhere.
Nonnegative gain and loss bounded by one constant have difference bounded
in absolute value by that constant, so no extra factor is inserted. -/
theorem ae_abs_collisionOperator_le_gaussianMajorant_of_essSup
    (hf : Measurable f) (hb : 0 < b)
    (finite : ∀ z : Boltzmann.PhasePoint d, CollisionIntegralsFinite f z.1 z.2)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      |collisionOperator f z.1 z.2 (finite z)| ≤ (gaussianCollisionMajorant A b z.2).toReal := by
  filter_upwards [ae_collisionGainLoss_le_gaussianMajorant_of_essSup hf bound] with z hz
  have hgain := ENNReal.toReal_mono (gaussianCollisionMajorant_ne_top A hb z.2) hz.1
  have hloss := ENNReal.toReal_mono (gaussianCollisionMajorant_ne_top A hb z.2) hz.2
  rw [collisionOperator, abs_le]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := collisionGain f z.1 z.2),
    ENNReal.toReal_nonneg (a := collisionLoss f z.1 z.2)]

end

end Boltzmann.Kinetic
