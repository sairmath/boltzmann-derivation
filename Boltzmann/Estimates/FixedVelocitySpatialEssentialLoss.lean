module

public import Boltzmann.Estimates.FixedVelocitySpatialEssentialGain

/-!
# Actual loss and signed collision bounds at spatial-essential local scope

Source: locked arXiv:2408.07818v3, complete printed Appendix A pages
188--189, the weighted collision estimate (A.7)--(A.10). Countably many
dyadic spatial-localization events give one position-AE event on which
the one-density kernel bound holds for every partner velocity and normal.
The outgoing density velocity is chosen before that event; it remains
arbitrary. No uncountable intersection of position-AE events is used.

For loss this velocity is the fixed incoming velocity. Only the actual
incoming partner factor uses the source essential bound, so this loss
estimate requires no density measurability. The signed collision consumer
combines it with the existing genuine measurable-density gain estimate.
Its physical collision-finiteness certificate stays inside the AE event.

The original closed cell, all velocities outside spatial essential suprema,
positive kernel, full unnormalized sphere, one factor A per collision term,
exact factor two for the absolute real operator, and dyadic radii remain
unchanged. No finite lattice norm, temporal norm measurability, evolved
regularity, ordinary-norm equality, or propagation assertion is introduced.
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

/-- For each fixed incoming and chosen density velocity, one AE-position
event supports the actual one-density kernel bound for every partner and
normal. Only the countable dyadic scale events are intersected. -/
theorem ae_position_forall_partner_collisionKernel_mul_bolIntegrand_characteristic_le_spatialEssential_dyadic
    (hcover : LatticeBallsCover d) {beta c r T : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (f : NonnegativePhaseDensity d) (k : Fin d → ℤ)
    (v u : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d
        ∂volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)},
      ∀ v₁ : Boltzmann.Velocity d, ∀ ω : CollisionNormal d,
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
  let W : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2))
  let N : ℕ → ℝ≥0∞ := fun n ↦
    ∑' j : {j : Fin d → ℤ //
      ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
      ⨆ w : Boltzmann.Velocity d, essSup
        (fun y : Boltzmann.Position d ↦ bolIntegrand beta f (y, w))
        (volume.restrict {y | ‖y - latticePosition j.1‖ ≤ Real.sqrt (d : ℝ)})
  have each (n : ℕ) : ∀ᵐ x : Boltzmann.Position d
      ∂volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)},
      |r| * ‖v‖ ≤ (2 : ℝ) ^ n → bolIntegrand beta f (x - r • v, u) ≤ N n := by
    by_cases hn : |r| * ‖v‖ ≤ (2 : ℝ) ^ n
    · exact (ae_position_bolIntegrand_characteristic_shift_le_tsum_iSup_essSup_position
        hcover f k v u hn).mono fun _ hx _ ↦ hx
    · exact Filter.Eventually.of_forall fun _ hx ↦ (hn hx).elim
  have allScales : ∀ᵐ x : Boltzmann.Position d
      ∂volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)},
      ∀ n : ℕ, |r| * ‖v‖ ≤ (2 : ℝ) ^ n → bolIntegrand beta f (x - r • v, u) ≤ N n :=
    ae_all_iff.mpr each
  filter_upwards [allScales] with x hx
  intro v₁ ω
  obtain ⟨n, _, hshell, hshift, _⟩ := exists_incoming_dyadic_displacement_shell hr v v₁
  have hkernel : ENNReal.ofReal (collisionKernel v v₁ ω *
      Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) ≤
      ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) * W n := by
    calc
      _ ≤ ENNReal.ofReal (((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
          Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) :=
        ENNReal.ofReal_le_ofReal (kernel_dyadic_bound hc hr hrT v v₁ ω n hshell)
      _ = _ := ENNReal.ofReal_mul (by positivity)
  calc
    _ ≤ (ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) * W n) * N n :=
      mul_le_mul' hkernel (hx n hshift)
    _ = ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) * (W n * N n) :=
      mul_assoc _ _ _
    _ ≤ ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
        ∑' m : ℕ, W m * N m :=
      mul_le_mul' le_rfl (ENNReal.le_tsum (f := fun m : ℕ ↦ W m * N m) n)
    _ = _ := rfl

/-- The actual loss has the same one-source-factor spatial-essential
localization as gain, for every fixed incoming velocity. No density
measurability or collision-finiteness assumption is needed for this bound. -/
theorem forall_velocity_ae_position_maxwellianWeight_mul_collisionLoss_characteristic_le_spatialEssential_dyadic_of_essSup
    (hcover : LatticeBallsCover d) {betaBase betaTime betaEarlier c r T A : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrT : r ≤ T)
    (hbetaBase : betaBase ≤ betaTime)
    (hdecay : betaTime - betaEarlier ≤ -(c * r))
    {f : NonnegativePhaseDensity d}
    (bound : essSup (fun z : Boltzmann.PhasePoint d ↦
      maxwellianWeight betaEarlier z * f z) volume ≤ ENNReal.ofReal A)
    (k : Fin d → ℤ) (v : Boltzmann.Velocity d) :
    ∀ᵐ x : Boltzmann.Position d
        ∂volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)},
      maxwellianWeight betaTime (x, v) * collisionLoss f (x - r • v) v ≤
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
  have hsource : ∀ᵐ x : Boltzmann.Position d
      ∂volume.restrict {x | ‖x - latticePosition k‖ ≤ Real.sqrt (d : ℝ)},
      ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
        bolIntegrand betaEarlier f (x - r • v, v₁) ≤ ENNReal.ofReal A := ae_restrict_of_ae
    (forall_velocity_ae_position_ae_partner_weightedFactor_characteristic_le_of_essSup bound r v)
  filter_upwards [hsource,
    ae_position_forall_partner_collisionKernel_mul_bolIntegrand_characteristic_le_spatialEssential_dyadic
      hcover hc hr hrT f k v v] with x hxsource hxlocal
  have hmajor : ∀ᵐ v₁ : Boltzmann.Velocity d ∂volume,
      ∀ᵐ ω : CollisionNormal d ∂collisionSphereMeasure d,
        maxwellianWeight betaTime (x, v) * collisionLossIntegrand f (x - r • v) v v₁ ω ≤
          ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * (ENNReal.ofReal A * L) := by
    filter_upwards [hxsource] with v₁ hv₁
    apply Filter.Eventually.of_forall
    intro ω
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
      collisionLossIntegrand f (x - r • v) v v₁ ω ≤ _
    rw [maxwellianWeight_mul_collisionLossIntegrand_eq betaTime betaEarlier]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) *
          (ENNReal.ofReal (Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
            (collisionKernelENNReal v v₁ ω *
              (bolIntegrand betaEarlier f (x - r • v, v) * ENNReal.ofReal A))) :=
        mul_le_mul' hpartnerGaussian (mul_le_mul' henergyGaussian
          (mul_le_mul' le_rfl (mul_le_mul' le_rfl hv₁)))
      _ = (ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A) *
          (ENNReal.ofReal (collisionKernel v v₁ ω *
            Real.exp (-(c * r) * (‖v‖ ^ 2 + ‖v₁‖ ^ 2))) *
              bolIntegrand betaEarlier f (x - r • v, v)) := by
        rw [ENNReal.ofReal_mul (collisionKernel_nonneg v v₁ ω)]
        unfold collisionKernelENNReal
        ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul' (le_refl
          (ENNReal.ofReal (Real.exp (-betaBase * ‖v₁‖ ^ 2)) * ENNReal.ofReal A)) (hxlocal v₁ ω)
  have integrated := weighted_lintegral_partnerSphere_le_of_ae_gaussian betaBase
    (fun v₁ ω ↦ collisionLossIntegrand f (x - r • v) v v₁ ω)
    (maxwellianWeight betaTime (x, v)) (ENNReal.ofReal A * L) ENNReal.ofReal_ne_top hmajor
  simpa only [collisionLoss, L, mul_assoc] using integrated

private theorem ofReal_abs_collisionOperator_le_gain_add_loss
    (f : NonnegativePhaseDensity d) (x : Boltzmann.Position d)
    (v : Boltzmann.Velocity d) (finite : CollisionIntegralsFinite f x v) :
    ENNReal.ofReal |collisionOperator f x v finite| ≤
      collisionGain f x v + collisionLoss f x v := by
  have habs : |(collisionGain f x v).toReal - (collisionLoss f x v).toReal| ≤
      (collisionGain f x v).toReal + (collisionLoss f x v).toReal := by
    simpa only [sub_zero, zero_sub, abs_neg, ENNReal.abs_toReal] using
      abs_sub_le (collisionGain f x v).toReal 0 (collisionLoss f x v).toReal
  calc
    _ ≤ ENNReal.ofReal ((collisionGain f x v).toReal + (collisionLoss f x v).toReal) :=
      ENNReal.ofReal_le_ofReal habs
    _ = _ := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal finite.gain_ne_top, ENNReal.ofReal_toReal finite.loss_ne_top]

/-- The genuine finite gain-minus-loss operator has the exact factor-two
spatial-essential localization for every fixed incoming velocity and AE
cell position. Its physical finiteness certificate remains local. -/
theorem forall_velocity_ae_position_maxwellianWeight_mul_ofReal_abs_collisionOperator_characteristic_le_spatialEssential_dyadic_of_essSup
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
      ∀ finite : CollisionIntegralsFinite f (x - r • v) v,
        maxwellianWeight betaTime (x, v) *
          ENNReal.ofReal |collisionOperator f (x - r • v) v finite| ≤
            2 * collisionLocalizationMass betaBase d * ENNReal.ofReal A *
              ENNReal.ofReal ((2 / Real.sqrt (c * r)) * Real.exp (c / (8 * T))) *
                ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c / (8 * T)) * ((2 : ℝ) ^ n) ^ 2)) *
                  ∑' j : {j : Fin d → ℤ //
                    ‖latticePosition j - latticePosition k‖ ≤ (2 : ℝ) ^ n + 2 * ((d : ℝ) + 1)},
                    ⨆ w : Boltzmann.Velocity d, essSup
                      (fun y : Boltzmann.Position d ↦ bolIntegrand betaEarlier f (y, w))
                      (volume.restrict {y | ‖y - latticePosition j.1‖ ≤ Real.sqrt (d : ℝ)}) := by
  filter_upwards
    [forall_velocity_ae_position_maxwellianWeight_mul_collisionGain_characteristic_le_spatialEssential_dyadic_of_essSup
      hcover hc hr hrT hbetaBase hdecay hf bound k v,
     forall_velocity_ae_position_maxwellianWeight_mul_collisionLoss_characteristic_le_spatialEssential_dyadic_of_essSup
      hcover hc hr hrT hbetaBase hdecay bound k v] with x hgain hloss
  intro finite
  calc
    _ ≤ maxwellianWeight betaTime (x, v) *
        (collisionGain f (x - r • v) v + collisionLoss f (x - r • v) v) :=
      mul_le_mul' le_rfl (ofReal_abs_collisionOperator_le_gain_add_loss f _ _ finite)
    _ = maxwellianWeight betaTime (x, v) * collisionGain f (x - r • v) v +
        maxwellianWeight betaTime (x, v) * collisionLoss f (x - r • v) v := mul_add _ _ _
    _ ≤ _ := by
      convert add_le_add hgain hloss using 1 <;> first | rfl | ring

end

end Boltzmann.Estimates
