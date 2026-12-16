module

public import Boltzmann.Estimates.GaussianCollisionFrequencyTailBound
public import Boltzmann.Estimates.SingularVolterra

/-!
# Time estimates for the literal Gaussian collision moment

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the physical collision kernel and the decreasing-time Gaussian
after (A.7). The fixed real moment uses partner volume and the unchanged
full unnormalized sphere. Its fixed b/2 mass coefficient is not an
iteration-weight change or a reserve spent anew at each step.

The actual time integrands are continuous and are proved interval
integrable independently of the singular comparison. The inverse-square-
root comparison is used only on the open time interval; no pointwise
singular bound is asserted at the diagonal. The exact coefficients and
the zero-time endpoint are retained. These are kernel time estimates,
not a density/derivative invariant, iteration, or convergence theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates Boltzmann.HardSphere MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {d : ℕ}

private theorem speed_mul_gaussian_le_inverse_sqrt {a : ℝ} (ha : 0 < a) (x : ℝ) :
    x * Real.exp (-a * x ^ 2) ≤ 1 / Real.sqrt a := by
  have hq : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hqsq := Real.sq_sqrt ha.le
  have hpoly : Real.sqrt a * x ≤ 1 + a * x ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt a * x - 1), sq_nonneg x]
  have hle : Real.sqrt a * x ≤ Real.exp (a * x ^ 2) :=
    hpoly.trans (by simpa only [add_comm] using Real.add_one_le_exp (a * x ^ 2))
  apply (le_div_iff₀ hq).mpr
  calc
    _ = (Real.sqrt a * x) * Real.exp (-a * x ^ 2) := by ring
    _ ≤ Real.exp (a * x ^ 2) * Real.exp (-a * x ^ 2) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

private theorem exp_mul_collisionMoment_le_inverse_sqrt
    {b c r : ℝ} (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) (v : Velocity d) :
    Real.exp (-(c * r) * ‖v‖ ^ 2) *
        (∫ p : Velocity d × CollisionNormal d,
          collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
            ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) ≤
      (collisionLocalizationMass (b / 2) d).toReal *
        (1 / Real.sqrt (c * r) + (1 + 2 / b)) := by
  let H := (collisionLocalizationMass (b / 2) d).toReal
  let m := 1 + 2 / b
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hexp : Real.exp (-(c * r) * ‖v‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_pos hc hr).le) (sq_nonneg ‖v‖))
  calc
    _ ≤ Real.exp (-(c * r) * ‖v‖ ^ 2) * (H * (‖v‖ + m)) :=
      mul_le_mul_of_nonneg_left (integral_collisionKernel_mul_gaussian_le_linear hb v)
        (Real.exp_nonneg _)
    _ = H * (‖v‖ * Real.exp (-(c * r) * ‖v‖ ^ 2) +
        m * Real.exp (-(c * r) * ‖v‖ ^ 2)) := by ring
    _ ≤ H * (1 / Real.sqrt (c * r) + m * 1) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (speed_mul_gaussian_le_inverse_sqrt (mul_pos hc hr) ‖v‖)
        (mul_le_mul_of_nonneg_left hexp hm)) ENNReal.toReal_nonneg
    _ = _ := by rw [mul_one]

private theorem integral_halfSingularKernel_eq_two_sqrt {t : ℝ} (_ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ)) = 2 * Real.sqrt t := by
  rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r ^ (-1 / 2 : ℝ)) t,
    sub_self, sub_zero, integral_rpow (Or.inl (by norm_num :
      (-1 : ℝ) < -1 / 2))]
  norm_num
  rw [← Real.sqrt_eq_rpow]
  ring

/-- Both literal time integrands are genuinely interval integrable by
continuity. Positivity of b is needed for later physical moment bounds,
not for continuity of a function times a fixed totalized real constant. -/
theorem intervalIntegrable_gaussian_collisionMoment_time (b c t : ℝ) (v : Velocity d) :
    let J := ∫ p : Velocity d × CollisionNormal d,
      collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
        ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))
    IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(c * (t - s)) * ‖v‖ ^ 2) * J) volume 0 t ∧
      IntervalIntegrable (fun s : ℝ ↦ (t - s) *
        Real.exp (-(c * (t - s)) * ‖v‖ ^ 2) * J ^ 2) volume 0 t := by
  intro J
  constructor <;> apply Continuous.intervalIntegrable <;> fun_prop

/-- The initial attenuation-tail factor has the exact square-root bound,
including t=0, for the actual full-product Gaussian collision moment. -/
theorem mul_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt
    {b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (ht : 0 ≤ t) (v : Velocity d) :
    t * Real.exp (-(c * t) * ‖v‖ ^ 2) *
        (∫ p : Velocity d × CollisionNormal d,
          collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
            ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) ≤
      (collisionLocalizationMass (b / 2) d).toReal *
        (Real.sqrt t / Real.sqrt c + (1 + 2 / b) * t) := by
  rcases eq_or_lt_of_le ht with hzero | htpos
  · rw [← hzero]
    simp
  have hroot : t / Real.sqrt (c * t) = Real.sqrt t / Real.sqrt c := by
    rw [Real.sqrt_mul hc.le]
    field_simp [(Real.sqrt_pos.mpr hc).ne', (Real.sqrt_pos.mpr htpos).ne']
    nlinarith [Real.sq_sqrt ht]
  calc
    _ ≤ t * ((collisionLocalizationMass (b / 2) d).toReal *
        (1 / Real.sqrt (c * t) + (1 + 2 / b))) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (exp_mul_collisionMoment_le_inverse_sqrt hb hc htpos v) ht
    _ = (collisionLocalizationMass (b / 2) d).toReal *
        (t / Real.sqrt (c * t) + (1 + 2 / b) * t) := by ring
    _ = _ := by rw [hroot]

/-- The actual continuous time integrand is compared with the integrable
half-kernel only off the endpoint, giving the exact coefficient 2. -/
theorem integral_timeGaussian_integral_collisionKernel_mul_gaussian_le_sqrt
    {b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (ht : 0 ≤ t) (v : Velocity d) :
    (∫ s in (0 : ℝ)..t, Real.exp (-(c * (t - s)) * ‖v‖ ^ 2) *
      (∫ p : Velocity d × CollisionNormal d,
        collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d)))) ≤
      (collisionLocalizationMass (b / 2) d).toReal *
        (2 * Real.sqrt t / Real.sqrt c + (1 + 2 / b) * t) := by
  let H := (collisionLocalizationMass (b / 2) d).toReal
  let m := 1 + 2 / b
  have hk := intervalIntegrable_halfSingularKernel t
  have hmajor : IntervalIntegrable (fun s : ℝ ↦
      H * ((1 / Real.sqrt c) * (t - s) ^ (-1 / 2 : ℝ) + m)) volume 0 t :=
    ((hk.const_mul (1 / Real.sqrt c)).add intervalIntegrable_const).const_mul H
  have hhalf := integral_halfSingularKernel_eq_two_sqrt ht
  calc
    _ ≤ ∫ s in (0 : ℝ)..t,
        H * ((1 / Real.sqrt c) * (t - s) ^ (-1 / 2 : ℝ) + m) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht
        (intervalIntegrable_gaussian_collisionMoment_time b c t v).1 hmajor
      intro s hs
      have hr : 0 < t - s := sub_pos.mpr hs.2
      have hinv : 1 / Real.sqrt (c * (t - s)) =
          (1 / Real.sqrt c) * (t - s) ^ (-1 / 2 : ℝ) := by
        rw [neg_div, Real.sqrt_mul hc.le, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
        simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
        exact mul_comm _ _
      simpa only [H, m, hinv] using exp_mul_collisionMoment_le_inverse_sqrt hb hc hr v
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hk.const_mul (1 / Real.sqrt c)) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hhalf]
      simp only [sub_zero, smul_eq_mul]
      dsimp only [H, m]
      ring

/-- Integrating the retained-tail square estimate gives the exact finite
polynomial expression, with no inverse-time singularity. -/
theorem integral_mul_timeGaussian_sq_integral_collisionKernel_mul_gaussian_le
    {b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (ht : 0 ≤ t) (v : Velocity d) :
    (∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-(c * (t - s)) * ‖v‖ ^ 2) *
      (∫ p : Velocity d × CollisionNormal d,
        collisionKernel v p.1 p.2 * Real.exp (-b * ‖p.1‖ ^ 2)
          ∂((volume : Measure (Velocity d)).prod (collisionSphereMeasure d))) ^ 2) ≤
      (collisionLocalizationMass (b / 2) d).toReal ^ 2 *
        (2 * t / c + (1 + 2 / b) ^ 2 * t ^ 2) := by
  let H := (collisionLocalizationMass (b / 2) d).toReal
  let m := 1 + 2 / b
  have hlinear : IntervalIntegrable (fun s : ℝ ↦ t - s) volume 0 t :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 t
  have hmajor : IntervalIntegrable (fun s : ℝ ↦
      2 * H ^ 2 / c + 2 * H ^ 2 * m ^ 2 * (t - s)) volume 0 t :=
    intervalIntegrable_const.add (hlinear.const_mul _)
  have hlin : (∫ s in (0 : ℝ)..t, t - s) = t ^ 2 / 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r) t,
      sub_self, sub_zero, integral_id]
    simp
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, 2 * H ^ 2 / c + 2 * H ^ 2 * m ^ 2 * (t - s) := by
      apply intervalIntegral.integral_mono_on ht
        (intervalIntegrable_gaussian_collisionMoment_time b c t v).2 hmajor
      intro s hs
      exact mul_timeGaussian_sq_integral_collisionKernel_mul_gaussian_le hb hc
        (sub_nonneg.mpr hs.2) v
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hlinear.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hlin]
      simp only [sub_zero, smul_eq_mul]
      dsimp only [H, m]
      ring

end

end Boltzmann.Kinetic
