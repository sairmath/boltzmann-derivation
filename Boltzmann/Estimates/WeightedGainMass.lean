module

public import Boltzmann.Estimates.CollisionMassBound
public import Boltzmann.Estimates.ExponentialGaussianMoment

/-!
# Exponentially velocity-weighted gain bounded by the spatial density

Source context: locked arXiv:2408.07818v3, complete Definition 1.4 and
Theorem 1, printed pages 5--7, and Proposition A.1 with its complete proof,
pages 188--189. This is an analytic prerequisite toward spatial localization
of the actual Duhamel gain term, not the propagation estimate (A.5).

Normal reversal and the collision involution give an exact weighted gain
change of variables, transporting the velocity weight to the outgoing
velocity in the loss integral. Energy conservation bounds the outgoing
speed by the sum of the two incoming speeds. Splitting by the faster
incoming speed lets its density absorb the kernel and exponential weight
against the source Gaussian; the other density remains to be integrated
as the actual spatial density.

The final bound holds at almost every position, uses the original positive
kernel and unnormalized full-sphere measure, and has an explicit finite
coefficient. No global mass-finiteness, global velocity moment, pointwise
Gaussian upgrade, time-integrability, or spatial propagation is asserted.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open MeasureTheory Boltzmann.HardSphere
open scoped ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

variable {d : ℕ} {f : NonnegativePhaseDensity d} {A b c : ℝ}

private theorem lintegral_weighted_negativeGain_eq_postVelocity_loss
    (w : Boltzmann.Velocity d → ℝ≥0∞) (x : Boltzmann.Position d)
    (ω : CollisionNormal d) :
    (∫⁻ p : Boltzmann.Velocity d × Boltzmann.Velocity d,
      w p.1 * collisionNegativeGainIntegrand f x p.1 p.2 ω ∂volume) =
      ∫⁻ p : Boltzmann.Velocity d × Boltzmann.Velocity d,
        w (postVelocity p.1 p.2 ω) * collisionLossIntegrand f x p.1 p.2 ω ∂volume := by
  have h := lintegral_collisionMap (ω : Boltzmann.Velocity d)
    (CollisionNormal.norm_coe ω)
    (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d ↦
      w (postVelocity p.1 p.2 ω) * collisionLossIntegrand f x p.1 p.2 ω)
  refine Eq.trans ?_ h
  apply lintegral_congr
  intro p
  simp only [collisionMap_fst, collisionMap_snd,
    postVelocity_twice _ _ _ (CollisionNormal.norm_coe ω), collisionLossIntegrand_post]

/-- Exact weighted gain/loss change of variables. The weight is transported
to the actual outgoing velocity; the positive kernel and full sphere remain unchanged. -/
theorem lintegral_weight_mul_collisionGain_eq_postVelocity_loss
    (hf : Measurable f) (w : Boltzmann.Velocity d → ℝ≥0∞)
    (hw : Measurable w) (hwfinite : ∀ v, w v ≠ ⊤) (x : Boltzmann.Position d) :
    (∫⁻ v : Boltzmann.Velocity d, w v * collisionGain f x v ∂volume) =
      ∫⁻ ω : CollisionNormal d,
        ∫⁻ p : Boltzmann.Velocity d × Boltzmann.Velocity d,
          w (postVelocity p.1 p.2 ω) * collisionLossIntegrand f x p.1 p.2 ω
          ∂(volume.prod volume) ∂collisionSphereMeasure d := by
  have hnegative : Measurable (fun p :
      (Boltzmann.Velocity d × Boltzmann.Velocity d) × CollisionNormal d ↦
      w p.1.1 * collisionNegativeGainIntegrand f x p.1.1 p.1.2 p.2) :=
    (hw.comp (measurable_fst.comp measurable_fst)).mul
      (measurable_collisionNegativeGainIntegrand_prod hf x)
  calc
    (∫⁻ v : Boltzmann.Velocity d, w v * collisionGain f x v ∂volume) =
        ∫⁻ v : Boltzmann.Velocity d, ∫⁻ v₁ : Boltzmann.Velocity d,
          ∫⁻ ω : CollisionNormal d,
            w v * collisionNegativeGainIntegrand f x v v₁ ω
            ∂collisionSphereMeasure d ∂volume ∂volume := by
      apply lintegral_congr
      intro v
      rw [collisionGain, ← lintegral_const_mul' (w v) _ (hwfinite v)]
      apply lintegral_congr
      intro v₁
      rw [← lintegral_collisionNegativeGainIntegrand hf x v v₁,
        lintegral_const_mul' (w v) _ (hwfinite v)]
    _ = ∫⁻ ω : CollisionNormal d,
        ∫⁻ p : Boltzmann.Velocity d × Boltzmann.Velocity d,
          w p.1 * collisionNegativeGainIntegrand f x p.1 p.2 ω
          ∂(volume.prod volume) ∂collisionSphereMeasure d := by
      rw [lintegral_lintegral hnegative.lintegral_prod_right'.aemeasurable]
      exact lintegral_lintegral_swap hnegative.aemeasurable
    _ = _ := by
      rw [← Measure.volume_eq_prod]
      exact lintegral_congr (lintegral_weighted_negativeGain_eq_postVelocity_loss w x)

private theorem norm_postVelocity_le_norm_add
    (v v₁ : Boltzmann.Velocity d) (ω : CollisionNormal d) :
    ‖postVelocity v v₁ ω‖ ≤ ‖v‖ + ‖v₁‖ := by
  have henergy := postCollision_energy v v₁ ω (CollisionNormal.norm_coe ω)
  have hnonnegative := norm_nonneg (postVelocity v v₁ ω)
  have hpartner := sq_nonneg ‖postPartnerVelocity v v₁ ω‖
  have hfirst := norm_nonneg v
  have hsecond := norm_nonneg v₁
  nlinarith [mul_nonneg hfirst hsecond]

private theorem exponential_weight_mul_lossIntegrand_le
    (hc : 0 ≤ c) (x : Boltzmann.Position d)
    (v v₁ : Boltzmann.Velocity d) (ω : CollisionNormal d)
    (hv : f (x, v) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2)))
    (hv₁ : f (x, v₁) ≤ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))) :
    ENNReal.ofReal (Real.exp (c * ‖postVelocity v v₁ ω‖)) *
        collisionLossIntegrand f x v v₁ ω ≤
      2 * ENNReal.ofReal A *
        (ENNReal.ofReal (‖v‖ * Real.exp (2 * c * ‖v‖ - b * ‖v‖ ^ 2)) * f (x, v₁) +
          f (x, v) * ENNReal.ofReal (‖v₁‖ * Real.exp (2 * c * ‖v₁‖ - b * ‖v₁‖ ^ 2))) := by
  let M : Boltzmann.Velocity d → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal (‖u‖ * Real.exp (2 * c * ‖u‖ - b * ‖u‖ ^ 2))
  have hM (u : Boltzmann.Velocity d) : M u =
      ENNReal.ofReal ‖u‖ * (ENNReal.ofReal (Real.exp (2 * c * ‖u‖)) *
        ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2))) := by
    dsimp [M]
    rw [ENNReal.ofReal_mul (norm_nonneg _),
      show 2 * c * ‖u‖ - b * ‖u‖ ^ 2 = 2 * c * ‖u‖ + (-b * ‖u‖ ^ 2) by ring,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have majorize (u : Boltzmann.Velocity d) (D : ℝ≥0∞)
      (hpost : ‖postVelocity v v₁ ω‖ ≤ 2 * ‖u‖)
      (hkernel : collisionKernelENNReal v v₁ ω ≤ ENNReal.ofReal (2 * ‖u‖))
      (hproduct : f (x, v) * f (x, v₁) ≤
        (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2))) * D) :
      ENNReal.ofReal (Real.exp (c * ‖postVelocity v v₁ ω‖)) *
          collisionLossIntegrand f x v v₁ ω ≤ 2 * ENNReal.ofReal A * (M u * D) := by
    have hweight : ENNReal.ofReal (Real.exp (c * ‖postVelocity v v₁ ω‖)) ≤
        ENNReal.ofReal (Real.exp (2 * c * ‖u‖)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hpost hc]
    have htwo : ENNReal.ofReal (2 * ‖u‖) = 2 * ENNReal.ofReal ‖u‖ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc
      ENNReal.ofReal (Real.exp (c * ‖postVelocity v v₁ ω‖)) *
          collisionLossIntegrand f x v v₁ ω =
          ENNReal.ofReal (Real.exp (c * ‖postVelocity v v₁ ω‖)) *
            (collisionKernelENNReal v v₁ ω * (f (x, v) * f (x, v₁))) := by
        simp only [collisionLossIntegrand, mul_assoc]
      _ ≤ ENNReal.ofReal (Real.exp (2 * c * ‖u‖)) *
          (ENNReal.ofReal (2 * ‖u‖) *
            ((ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖u‖ ^ 2))) * D)) :=
        mul_le_mul' hweight (mul_le_mul' hkernel hproduct)
      _ = 2 * ENNReal.ofReal A * (M u * D) := by rw [htwo, hM]; ring
  have hpost := norm_postVelocity_le_norm_add v v₁ ω
  have hkernel := collisionKernel_le_norm_add v v₁ ω
  change _ ≤ 2 * ENNReal.ofReal A * (M v * f (x, v₁) + f (x, v) * M v₁)
  by_cases hfast : ‖v₁‖ ≤ ‖v‖
  · have hpost' : ‖postVelocity v v₁ ω‖ ≤ 2 * ‖v‖ := by linarith
    have hkernel' : collisionKernelENNReal v v₁ ω ≤ ENNReal.ofReal (2 * ‖v‖) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have h := majorize v (f (x, v₁)) hpost' hkernel' (mul_le_mul' hv le_rfl)
    exact h.trans (mul_le_mul' le_rfl
      (le_add_of_nonneg_right (show 0 ≤ f (x, v) * M v₁ from zero_le)))
  · have hfast' : ‖v‖ ≤ ‖v₁‖ := le_of_not_ge hfast
    have hpost' : ‖postVelocity v v₁ ω‖ ≤ 2 * ‖v₁‖ := by linarith
    have hkernel' : collisionKernelENNReal v v₁ ω ≤ ENNReal.ofReal (2 * ‖v₁‖) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hproduct : f (x, v) * f (x, v₁) ≤
        (ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-b * ‖v₁‖ ^ 2))) * f (x, v) := by
      rw [mul_comm (f (x, v))]
      exact mul_le_mul' hv₁ le_rfl
    have h := majorize v₁ (f (x, v)) hpost' hkernel' hproduct
    rw [mul_comm (M v₁)] at h
    exact h.trans (mul_le_mul' le_rfl
      (le_add_of_nonneg_left (show 0 ≤ M v * f (x, v₁) from zero_le)))

/-- The weighted gain coefficient is finite for positive Gaussian weight,
with the actual unnormalized full-sphere measure. -/
theorem exponentialGainMassBound_coefficient_ne_top (A c : ℝ) (hb : 0 < b) :
    4 * collisionSphereMeasure d Set.univ * ENNReal.ofReal A *
      exponentialGaussianFirstMoment b c d ≠ ⊤ :=
  ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top) (exponentialGaussianFirstMoment_ne_top hb)

/-- At almost every position, the exponentially velocity-weighted actual
gain integral is bounded by a finite coefficient times the spatial density.
No global mass or global velocity-moment finiteness is assumed. -/
theorem ae_lintegral_exp_mul_collisionGain_le_density_of_essSup
    (hf : Measurable f) (hb : 0 < b) (hc : 0 ≤ c)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight b z * f z) volume ≤ ENNReal.ofReal A) :
    ∀ᵐ x : Boltzmann.Position d ∂volume,
      (∫⁻ v : Boltzmann.Velocity d,
        ENNReal.ofReal (Real.exp (c * ‖v‖)) * collisionGain f x v ∂volume) ≤
        4 * collisionSphereMeasure d Set.univ * ENNReal.ofReal A *
          exponentialGaussianFirstMoment b c d *
            (∫⁻ v : Boltzmann.Velocity d, f (x, v) ∂volume) := by
  let w : Boltzmann.Velocity d → ℝ≥0∞ := fun v ↦ ENNReal.ofReal (Real.exp (c * ‖v‖))
  let M : Boltzmann.Velocity d → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal (‖v‖ * Real.exp (2 * c * ‖v‖ - b * ‖v‖ ^ 2))
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hM : Measurable M := by dsimp [M]; fun_prop
  have htwo : 2 * ENNReal.ofReal A ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hC : 4 * ENNReal.ofReal A * exponentialGaussianFirstMoment b c d ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      (exponentialGaussianFirstMoment_ne_top hb)
  have hgaussian := Boltzmann.Estimates.ae_le_gaussian_of_essSup bound
  rw [Boltzmann.phasePoint_volume_eq_prod] at hgaussian
  filter_upwards [Measure.ae_ae_of_ae_prod hgaussian] with x hx
  let F : Boltzmann.Velocity d → ℝ≥0∞ := fun v ↦ f (x, v)
  have hF : Measurable F := hf.comp measurable_prodMk_left
  have hfirstPair : Measurable (fun p : Boltzmann.Velocity d × Boltzmann.Velocity d ↦
      M p.1 * F p.2) :=
    (hM.comp measurable_fst).mul (hF.comp measurable_snd)
  calc
    (∫⁻ v : Boltzmann.Velocity d,
        ENNReal.ofReal (Real.exp (c * ‖v‖)) * collisionGain f x v ∂volume) =
        ∫⁻ ω : CollisionNormal d,
          ∫⁻ p : Boltzmann.Velocity d × Boltzmann.Velocity d,
            w (postVelocity p.1 p.2 ω) * collisionLossIntegrand f x p.1 p.2 ω
            ∂(volume.prod volume) ∂collisionSphereMeasure d :=
      lintegral_weight_mul_collisionGain_eq_postVelocity_loss hf w hw
        (fun _ ↦ ENNReal.ofReal_ne_top) x
    _ ≤ ∫⁻ _ω : CollisionNormal d,
        ∫⁻ p : Boltzmann.Velocity d × Boltzmann.Velocity d,
          2 * ENNReal.ofReal A * (M p.1 * F p.2 + F p.1 * M p.2)
          ∂(volume.prod volume) ∂collisionSphereMeasure d := by
      apply lintegral_mono
      intro ω
      apply lintegral_mono_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
        Measure.quasiMeasurePreserving_snd.ae hx] with p hp hp₁
      exact exponential_weight_mul_lossIntegrand_le hc x p.1 p.2 ω hp hp₁
    _ = ∫⁻ _ω : CollisionNormal d,
        (4 * ENNReal.ofReal A * exponentialGaussianFirstMoment b c d) *
          (∫⁻ v : Boltzmann.Velocity d, F v ∂volume) ∂collisionSphereMeasure d := by
      apply lintegral_congr
      intro ω
      rw [lintegral_const_mul' (2 * ENNReal.ofReal A) _ htwo,
        lintegral_add_left hfirstPair _,
        lintegral_prod_mul hM.aemeasurable hF.aemeasurable,
        lintegral_prod_mul hF.aemeasurable hM.aemeasurable]
      change 2 * ENNReal.ofReal A *
          (exponentialGaussianFirstMoment b c d * (∫⁻ v, F v ∂volume) +
            (∫⁻ v, F v ∂volume) * exponentialGaussianFirstMoment b c d) = _
      ring
    _ = _ := by
      rw [lintegral_const_mul' _ _ hC, lintegral_const]
      dsimp [F]
      ring

end

end Boltzmann.Kinetic
