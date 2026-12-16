module

public import Boltzmann.Estimates.BolSpatialEssentialLocalization
public import Boltzmann.Estimates.FixedVelocityGainLocalization

/-!
# Actual fixed-velocity gain with spatially essential local factors

Source: locked arXiv:2408.07818v3, complete printed Appendix A pages
188--189, the first outgoing factor and spatial localization in
(A.7)--(A.10). The first outgoing density uses the genuine fixed-incoming
null-set pullback of the source essential bound. The second outgoing
velocity is substituted into the spatially essential localizer BEFORE
measurable Fubini in position, partner velocity, and the full sphere.

Every incoming velocity remains fixed before the position-AE event. The
local quantity keeps every velocity outside a spatial essential supremum
on the original closed ball. No second-outgoing velocity null-set map or
uncountable intersection over outgoing velocities is used. Measurability
of the actual density is required exactly for the Fubini comparison set.

The actual positive kernel, full unnormalized collision sphere, Gaussian
partner mass, one source factor A, and literal nearby radii are retained.
No finite local lattice norm, temporal norm measurability, representative
regularity, ordinary-norm equality, or propagation theorem is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Kinetic Boltzmann.HardSphere MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem kernel_dyadic_bound
    {c r T : ℝ} (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (v v₁ : Boltzmann.Velocity d) (ω : CollisionNormal d) (n : ℕ)
    (hshell : n = 0 ∨ (2 : ℝ) ^ n ≤ 2 * r * max ‖v‖ ‖v₁‖) :
    collisionKernel v v₁ ω * Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) ≤
      ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
        Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2) := by
  have hT : 0 < T := hr.trans_le hrT
  have htheta : 0 < c / (8 * T) := by positivity
  rcases hshell with rfl | hshell
  · have hzero := collisionKernel_mul_timeGaussian_le_displacementTail
      hc hr hrT (le_refl (0 : ℝ)) v v₁ ω (by positivity)
    have hexp : Real.exp (c / (8 * T)) * Real.exp (-(c / (8 * T))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    simpa only [pow_zero, one_pow, mul_one, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero, zero_div, Real.exp_zero, mul_assoc, hexp] using hzero
  · have htail := collisionKernel_mul_timeGaussian_le_displacementTail
      hc hr hrT (by positivity : 0 ≤ (2 : ℝ) ^ n) v v₁ ω hshell
    have hfactor : 2 / Real.sqrt (c * r) ≤
        (2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_exp htheta.le)
        (show 0 ≤ 2 / Real.sqrt (c * r) by positivity)
    have htail' : collisionKernel v v₁ ω *
        Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2)) ≤
          (2 / Real.sqrt (c * r)) *
            Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2) := by
      convert htail using 1
      congr 2
      ring
    exact htail'.trans (mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _))

private theorem ae_position_kernel_spatialEssential_bound
    (hcover : LatticeBallsCover d) {beta c r T : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (f : NonnegativePhaseDensity d) (k : Fin d → ℤ)
    (v v₁ u : Boltzmann.Velocity d) (ω : CollisionNormal d) :
    ∀ᵐ x : Boltzmann.Position d
        ∂volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)},
      ENNReal.ofReal (collisionKernel v v₁ ω *
          Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
        bolIntegrand beta f (x - r • v, u) ≤
          ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
            ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
              ∑' j : {j : Fin d → ℤ //
                ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
                ⨆ w : Boltzmann.Velocity d, essSup
                  (fun y : Boltzmann.Position d ↦ bolIntegrand beta f (y, w))
                  (volume.restrict {y | ‖y - latticePosition j.1‖ ≤ Real.sqrt (d : ℝ)}) := by
  obtain ⟨n, _, hshell, hshift, _⟩ := exists_incoming_dyadic_displacement_shell hr v v₁
  let W : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ m) ^ 2))
  let N : ℕ → ℝ≥0∞ := fun m ↦
    ∑' j : {j : Fin d → ℤ //
      ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ m + 2 * ((d : ℝ) + 1)},
      ⨆ w : Boltzmann.Velocity d, essSup
        (fun y : Boltzmann.Position d ↦ bolIntegrand beta f (y, w))
        (volume.restrict {y | ‖y - latticePosition j.1‖ ≤ Real.sqrt (d : ℝ)})
  have hkernel : ENNReal.ofReal (collisionKernel v v₁ ω *
      Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) ≤
      ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) * W n := by
    calc
      _ ≤ ENNReal.ofReal (((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
          Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) :=
        ENNReal.ofReal_le_ofReal (kernel_dyadic_bound hc hr hrT v v₁ ω n hshell)
      _ = _ := ENNReal.ofReal_mul (by positivity)
  filter_upwards
    [ae_position_bolIntegrand_characteristic_shift_le_tsum_iSup_essSup_position
      hcover f k v u hshift] with x hx
  calc
    _ ≤ (ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) * W n) * N n :=
      mul_le_mul' hkernel hx
    _ = ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) * (W n * N n) :=
      mul_assoc _ _ _
    _ ≤ ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
        ∑' m : ℕ, W m * N m :=
      mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun m : ℕ ↦ W m * N m) n)
    _ = _ := rfl

private theorem measurable_kernel_partner_density
    {f : NonnegativePhaseDensity d} (hf : Measurable f) (beta c r : ℝ)
    (v : Boltzmann.Velocity d) :
    Measurable (fun p : Boltzmann.Position d × (Boltzmann.Velocity d × CollisionNormal d) ↦
      ENNReal.ofReal (collisionKernel v p.2.1 p.2.2 *
          Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖p.2.1‖ ^ 2))) *
        bolIntegrand beta f (p.1 - r • v, postPartnerVelocity v p.2.1 p.2.2)) := by
  have hpost : Continuous (fun p : Boltzmann.Position d ×
      (Boltzmann.Velocity d × CollisionNormal d) ↦ postPartnerVelocity v p.2.1 p.2.2) := by
    unfold postPartnerVelocity collisionCoefficient
    fun_prop
  have hkernel : Continuous (fun p : Boltzmann.Position d ×
      (Boltzmann.Velocity d × CollisionNormal d) ↦
        collisionKernel v p.2.1 p.2.2 *
          Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖p.2.1‖ ^ 2))) := by
    unfold collisionKernel collisionCoefficient
    fun_prop
  have hcoordinates : Measurable (fun p : Boltzmann.Position d ×
      (Boltzmann.Velocity d × CollisionNormal d) ↦
        (p.1 - r • v, postPartnerVelocity v p.2.1 p.2.2)) :=
    (measurable_fst.sub_const _).prodMk hpost.measurable
  have hweight : Measurable (fun p : Boltzmann.Position d ×
      (Boltzmann.Velocity d × CollisionNormal d) ↦
        maxwellianWeight beta (p.1 - r • v, postPartnerVelocity v p.2.1 p.2.2)) := by
    unfold maxwellianWeight
    exact (Real.continuous_exp.comp ((hpost.norm.pow 2).const_mul beta)).measurable.ennreal_ofReal
  exact hkernel.measurable.ennreal_ofReal.mul (hweight.mul (hf.comp hcoordinates))

/-- The actual gain is localized for every fixed incoming velocity and
AE position in the original cell. The first outgoing source factor and
the spatially essential second factor are combined before the unchanged
partner/full-sphere integral is taken. -/
theorem forall_velocity_ae_position_maxwellianWeight_mul_collisionGain_characteristic_le_spatialEssential_dyadic_of_essSup
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T A : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    {f : NonnegativePhaseDensity d} (hf : Measurable f)
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight betaEarlier z * f z) volume ≤ ENNReal.ofReal A)
    (k : Fin d → ℤ) (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d
        ∂volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)},
      maxwellianWeight betaTime (x, v) * collisionGain f (x - r • v) v ≤
        collisionLocalizationMass betaBase d * ENNReal.ofReal A *
          ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
            ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
              ∑' j : {j : Fin d → ℤ //
                ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
                ⨆ w : Boltzmann.Velocity d, essSup
                  (fun y : Boltzmann.Position d ↦ bolIntegrand betaEarlier f (y, w))
                  (volume.restrict {y | ‖y - latticePosition j.1‖ ≤ Real.sqrt (d : ℝ)}) := by
  let L : ℝ≥0∞ :=
    ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
        ∑' j : {j : Fin d → ℤ //
          ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
          ⨆ w : Boltzmann.Velocity d, essSup
            (fun y : Boltzmann.Position d ↦ bolIntegrand betaEarlier f (y, w))
            (volume.restrict {y | ‖y - latticePosition j.1‖ ≤ Real.sqrt (d : ℝ)})
  let μ : Measure (Boltzmann.Position d) :=
    volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)}
  let ν : Measure (Boltzmann.Velocity d × CollisionNormal d) :=
    (volume : Measure (Boltzmann.Velocity d)).prod (collisionSphereMeasure d)
  let G : Boltzmann.Position d × (Boltzmann.Velocity d × CollisionNormal d) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (collisionKernel v p.2.1 p.2.2 *
        Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖p.2.1‖ ^ 2))) *
      bolIntegrand betaEarlier f (p.1 - r • v, postPartnerVelocity v p.2.1 p.2.2)
  have hG : Measurable G := measurable_kernel_partner_density hf betaEarlier c r v
  have each : ∀ᵐ p : Boltzmann.Velocity d × CollisionNormal d ∂ν,
      ∀ᵐ x : Boltzmann.Position d ∂μ, G (x, p) ≤ L :=
    Filter.Eventually.of_forall fun p ↦ ae_position_kernel_spatialEssential_bound
      hcover hc hr hrT f k v p.1 (postPartnerVelocity v p.1 p.2) p.2
  have swapped : ∀ᵐ x : Boltzmann.Position d ∂μ,
      ∀ᵐ p : Boltzmann.Velocity d × CollisionNormal d ∂ν, G (x, p) ≤ L :=
    (Measure.ae_ae_comm (μ := μ) (ν := ν) (measurableSet_le hG measurable_const)).mpr each
  have hsource : ∀ᵐ x : Boltzmann.Position d ∂μ,
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        bolIntegrand betaEarlier f (x - r • v, v₁) ≤ ENNReal.ofReal A := ae_restrict_of_ae
    (forall_velocity_ae_position_ae_partner_weightedFactor_characteristic_le_of_essSup bound r v)
  filter_upwards [swapped, hsource] with x hxlocal hxsource
  have hlocal := Measure.ae_ae_of_ae_prod hxlocal
  have hfirst := ae_ae_postVelocity_fixedIncoming_of_ae v hxsource
  have hmajor : ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d,
        maxwellianWeight betaTime (x, v) * collisionGainIntegrand f (x - r • v) v v₁ ω ≤
          ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * (ENNReal.ofReal A * L) := by
    filter_upwards [hfirst, hlocal] with v₁ hv₁ hvl
    filter_upwards [hv₁, hvl] with ω hω hl
    have hpartnerGaussian : ENNReal.ofReal (Real.exp (-betaTime * ‖v₁‖ ^ 2)) ≤
        ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hbetaBase (sq_nonneg ‖v₁‖)]
    have henergyGaussian :
        ENNReal.ofReal (Real.exp ((betaTime - betaEarlier) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) ≤
          ENNReal.ofReal (Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hdecay (by positivity)
    change maxwellianWeight betaTime (x - r • v, v) *
      collisionGainIntegrand f (x - r • v) v v₁ ω ≤ _
    rw [maxwellianWeight_mul_collisionGainIntegrand_eq betaTime betaEarlier]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
          (ENNReal.ofReal (Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
            (collisionKernelENNReal v v₁ ω * (ENNReal.ofReal A *
              bolIntegrand betaEarlier f (x - r • v, postPartnerVelocity v v₁ ω)))) :=
        mul_le_mul' hpartnerGaussian (mul_le_mul' henergyGaussian
          (mul_le_mul' le_rfl (mul_le_mul' hω le_rfl)))
      _ = (ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A) *
          G (x, (v₁, ω)) := by
        dsimp only [G]
        rw [ENNReal.ofReal_mul (collisionKernel_nonneg v v₁ ω)]
        unfold collisionKernelENNReal
        ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul' (le_refl
          (ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A)) hl
  have integrated := weighted_lintegral_partnerSphere_le_of_ae_gaussian betaBase
    (fun v₁ ω ↦ collisionGainIntegrand f (x - r • v) v v₁ ω)
    (maxwellianWeight betaTime (x, v)) (ENNReal.ofReal A * L) ENNReal.ofReal_ne_top hmajor
  simpa only [collisionGain, L, mul_assoc] using integrated

end

end Boltzmann.Estimates
