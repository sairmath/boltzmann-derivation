module

public import Boltzmann.Estimates.GaussianCollisionMajorant

/-!
# Velocity integrability of the actual Gaussian collision majorant

Source: Definition 1.4 and Theorem 1, printed pages 5--7, and Proposition
A.1 with its complete proof, pages 188--189 of the locked paper.

This is an implementation analytic prerequisite for (1.13), (1.16), and
(A.6). It proves velocity integrability of the existing majorant using
Gaussian mass and first moments. The positive-part collision kernel and
the ordinary unnormalized full-sphere surface measure are unchanged.
It asserts neither whole-space integrability nor (A.5) nor Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Kinetic

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

private theorem integrable_gaussian_collision_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun p : (Boltzmann.Velocity d × Boltzmann.Velocity d) ×
        Boltzmann.HardSphere.CollisionNormal d ↦
      Real.exp (-b * ‖p.1.1‖ ^ 2) *
        (collisionKernel p.1.1 p.1.2 p.2 * Real.exp (-b * ‖p.1.2‖ ^ 2)))
      (((volume : Measure (Boltzmann.Velocity d)).prod volume).prod
        (Boltzmann.HardSphere.collisionSphereMeasure d)) := by
  have hmass := Boltzmann.Estimates.integrable_gaussian (d := d) hb
  have hmoment := Boltzmann.Estimates.integrable_norm_mul_gaussian (d := d) hb
  have hmajorant := ((hmoment.mul_prod hmass).add (hmass.mul_prod hmoment)).comp_fst
    (Boltzmann.HardSphere.collisionSphereMeasure d)
  apply hmajorant.mono_nonneg
  · unfold collisionKernel Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  · exact Filter.Eventually.of_forall fun p ↦
      mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (collisionKernel_nonneg _ _ _) (Real.exp_nonneg _))
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    calc
      Real.exp (-b * ‖p.1.1‖ ^ 2) *
          (collisionKernel p.1.1 p.1.2 p.2 * Real.exp (-b * ‖p.1.2‖ ^ 2)) ≤
          Real.exp (-b * ‖p.1.1‖ ^ 2) *
            ((‖p.1.1‖ + ‖p.1.2‖) * Real.exp (-b * ‖p.1.2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (collisionKernel_le_norm_add _ _ _)
            (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = _ := by dsimp; ring

/-- The exact Gaussian collision majorant has finite velocity integral for
positive Gaussian weight, without any assumed collision-integral bound. -/
theorem lintegral_gaussianCollisionMajorant_ne_top (A : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫⁻ v : Boltzmann.Velocity d, gaussianCollisionMajorant A b v ∂volume) ≠ ⊤ := by
  have hint := integrable_gaussian_collision_gaussian (d := d) hb
  have hnonneg : ∀ p : (Boltzmann.Velocity d × Boltzmann.Velocity d) ×
      Boltzmann.HardSphere.CollisionNormal d,
      0 ≤ Real.exp (-b * ‖p.1.1‖ ^ 2) *
        (collisionKernel p.1.1 p.1.2 p.2 * Real.exp (-b * ‖p.1.2‖ ^ 2)) :=
    fun p ↦ mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (collisionKernel_nonneg _ _ _) (Real.exp_nonneg _))
  have hfinite := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall hnonneg)).mp hint.hasFiniteIntegral
  have hmeasurable : Measurable
      (fun p : (Boltzmann.Velocity d × Boltzmann.Velocity d) ×
          Boltzmann.HardSphere.CollisionNormal d ↦
        ENNReal.ofReal (Real.exp (-b * ‖p.1.1‖ ^ 2) *
          (collisionKernel p.1.1 p.1.2 p.2 * Real.exp (-b * ‖p.1.2‖ ^ 2)))) := by
    unfold collisionKernel Boltzmann.HardSphere.collisionCoefficient
    fun_prop
  rw [lintegral_prod _ hmeasurable.aemeasurable,
    lintegral_prod _ hmeasurable.lintegral_prod_right'.aemeasurable] at hfinite
  simp_rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_mul (collisionKernel_nonneg _ _ _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hfinite
  have hA : ENNReal.ofReal A ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  simp only [gaussianCollisionMajorant, mul_assoc]
  rw [lintegral_const_mul' _ _ hA]
  exact ENNReal.mul_ne_top hA (by simpa only [collisionKernelENNReal] using hfinite.ne)

/-- The real-valued version of the existing majorant is genuinely integrable
over velocity space. No finiteness hypothesis has been added. -/
theorem integrable_gaussianCollisionMajorant_toReal (A : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Boltzmann.Velocity d ↦ (gaussianCollisionMajorant A b v).toReal)
      volume :=
  integrable_toReal_of_lintegral_ne_top
    (measurable_gaussianCollisionMajorant A b).aemeasurable
    (lintegral_gaussianCollisionMajorant_ne_top A hb)

end Boltzmann.Kinetic

end
