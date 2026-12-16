module

public import Boltzmann.Estimates.FrozenGainLossFlow
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Stability of two literal frozen gain--loss flows

Source context: the locked paper's gain-minus-loss equation (1.13), pages
5--7, and Duhamel formula (A.6), pages 188--189. This generic scalar
comparison preserves the exact attenuation from each gain time to the
target. The frequencies are nonnegative and genuinely time-integrable;
the initial values and gains may be signed.

Every attenuation, weighted gain, difference, and outer tail product is
proved interval integrable before subtracting or comparing integrals. The
frequency-difference tail is continuous and bounded by the finite full
interval L1 integral. No product of two arbitrary L1 functions is treated
as integrable. This is a Cauchy prerequisite, not an iteration/convergence,
spatial regularity, Gaussian-reserve, or clipping theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set Filter
open scoped Interval
open intervalIntegral

/-- The negative exponential is one-Lipschitz on nonnegative real inputs. -/
theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s : ℝ => Real.exp (-s))
      (-Real.exp (-r)) (Ici 0) r := by
    intro r _
    simpa only [Pi.neg_apply, id_eq, mul_neg_one] using ((hasDerivAt_id r).neg.exp).hasDerivWithinAt
  have hbound : ∀ r ∈ Ici (0 : ℝ), ‖-Real.exp (-r)‖ ≤ (1 : ℝ) := by
    intro r hr
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  simpa only [Real.norm_eq_abs, one_mul] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (convex_Ici 0) hb ha

private theorem continuousOn_tail_integral_of_intervalIntegrable
    {F : ℝ → ℝ} {t : ℝ} (hF : IntervalIntegrable F volume 0 t) :
    ContinuousOn (fun s => ∫ r in s..t, F r) (uIcc 0 t) := by
  have hc := (continuousOn_primitive_interval' hF (right_mem_uIcc : t ∈ uIcc 0 t)).neg
  change ContinuousOn (fun s => -(∫ r in t..s, F r)) (uIcc 0 t) at hc
  simpa only [integral_symm t] using hc

private theorem tail_intervalIntegrable
    {F : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hF : IntervalIntegrable F volume 0 t)
    {s : ℝ} (hs : s ∈ Icc 0 t) : IntervalIntegrable F volume s t :=
  hF.mono_set (by
    rw [uIcc_of_le hs.2, uIcc_of_le ht]
    exact Icc_subset_Icc hs.1 le_rfl)

/-- The actual attenuation difference is controlled by the exact tail
integral of the absolute frequency difference. -/
theorem abs_attenuation_sub_le_integral_abs_sub
    {t : ℝ} (ht : 0 ≤ t) {nu mu : ℝ → ℝ}
    (hnu : IntervalIntegrable nu volume 0 t) (hmu : IntervalIntegrable mu volume 0 t)
    (hnu0 : ∀ s ∈ Icc 0 t, 0 ≤ nu s) (hmu0 : ∀ s ∈ Icc 0 t, 0 ≤ mu s)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    |Real.exp (-(∫ r in s..t, nu r)) - Real.exp (-(∫ r in s..t, mu r))| ≤
      ∫ r in s..t, |nu r - mu r| := by
  have hn : 0 ≤ ∫ r in s..t, nu r := integral_nonneg hs.2
    (fun r hr => hnu0 r ⟨hs.1.trans hr.1, hr.2⟩)
  have hm : 0 ≤ ∫ r in s..t, mu r := integral_nonneg hs.2
    (fun r hr => hmu0 r ⟨hs.1.trans hr.1, hr.2⟩)
  calc
    _ ≤ |(∫ r in s..t, nu r) - ∫ r in s..t, mu r| := abs_exp_neg_sub_exp_neg_le hn hm
    _ = |∫ r in s..t, nu r - mu r| := by
      rw [intervalIntegral.integral_sub (tail_intervalIntegrable ht hnu hs)
        (tail_intervalIntegrable ht hmu hs)]
    _ ≤ _ := abs_integral_le_integral_abs hs.2

/-- Genuine integrability of all terms needed for the stability comparison.
The last field records a finite uniform bound for the actual tail; its
continuity also justifies multiplication by the merely integrable gain. -/
theorem frozenGainLossFlow_stability_intervalIntegrable
    {t : ℝ} (_ht : 0 ≤ t) {nu mu G H : ℝ → ℝ}
    (hnu : IntervalIntegrable nu volume 0 t) (hmu : IntervalIntegrable mu volume 0 t)
    (hG : IntervalIntegrable G volume 0 t) (hH : IntervalIntegrable H volume 0 t) :
    IntervalIntegrable (fun s => Real.exp (-(∫ r in s..t, nu r))) volume 0 t ∧
      IntervalIntegrable (fun s => Real.exp (-(∫ r in s..t, mu r))) volume 0 t ∧
      IntervalIntegrable (fun s => Real.exp (-(∫ r in s..t, nu r)) * G s) volume 0 t ∧
      IntervalIntegrable (fun s => Real.exp (-(∫ r in s..t, mu r)) * H s) volume 0 t ∧
      IntervalIntegrable (fun s => |nu s - mu s|) volume 0 t ∧
      IntervalIntegrable (fun s => |G s - H s|) volume 0 t ∧
      IntervalIntegrable (fun s => |H s| * (∫ r in s..t, |nu r - mu r|)) volume 0 t ∧
      (∀ s ∈ Icc 0 t,
        0 ≤ (∫ r in s..t, |nu r - mu r|) ∧
          (∫ r in s..t, |nu r - mu r|) ≤ ∫ r in (0 : ℝ)..t, |nu r - mu r|) := by
  have hEn := (continuousOn_tail_integral_of_intervalIntegrable hnu).neg.rexp
  have hEm := (continuousOn_tail_integral_of_intervalIntegrable hmu).neg.rexp
  have hdiff := (hnu.sub hmu).abs
  have htail := continuousOn_tail_integral_of_intervalIntegrable hdiff
  refine ⟨hEn.intervalIntegrable, hEm.intervalIntegrable, hG.continuousOn_mul hEn,
    hH.continuousOn_mul hEm, hdiff, (hG.sub hH).abs, hH.abs.mul_continuousOn htail, ?_⟩
  intro s hs
  refine ⟨integral_nonneg hs.2 (fun _ _ => abs_nonneg _), ?_⟩
  exact integral_mono_interval hs.1 hs.2 le_rfl
    (Eventually.of_forall fun _ => abs_nonneg _) hdiff

private theorem abs_attenuated_product_sub_le
    {e f a b : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) :
    |e * a - f * b| ≤ |a - b| + |b| * |e - f| := by
  calc
    _ = |e * (a - b) + (e - f) * b| := by congr 1; ring
    _ ≤ |e * (a - b)| + |(e - f) * b| := abs_add_le _ _
    _ = e * |a - b| + |b| * |e - f| := by
      rw [abs_mul, abs_mul, abs_of_nonneg he, mul_comm |e - f|]
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (abs_nonneg _) he1) le_rfl

/-- Quantitative stability of two literal frozen flows. All coefficient
L1 hypotheses are genuine; the gains and initial values may be signed.
The exact tail retains the gain-time-to-target attenuation geometry. -/
theorem abs_frozenGainLossFlow_sub_le
    {t : ℝ} (ht : 0 ≤ t) {nu mu G H : ℝ → ℝ}
    (hnu : IntervalIntegrable nu volume 0 t) (hmu : IntervalIntegrable mu volume 0 t)
    (hG : IntervalIntegrable G volume 0 t) (hH : IntervalIntegrable H volume 0 t)
    (hnu0 : ∀ s ∈ Icc 0 t, 0 ≤ nu s) (hmu0 : ∀ s ∈ Icc 0 t, 0 ≤ mu s)
    (a a' : ℝ) :
    |frozenGainLossFlow a nu G t - frozenGainLossFlow a' mu H t| ≤
      |a - a'| + |a'| * (∫ r in (0 : ℝ)..t, |nu r - mu r|) +
        (∫ s in (0 : ℝ)..t, |G s - H s|) +
        ∫ s in (0 : ℝ)..t, |H s| * (∫ r in s..t, |nu r - mu r|) := by
  let En := fun s => Real.exp (-(∫ r in s..t, nu r))
  let Em := fun s => Real.exp (-(∫ r in s..t, mu r))
  let L := fun s => ∫ r in s..t, |nu r - mu r|
  obtain ⟨_, _, hEnG, hEmH, _, hGH, hHL, _⟩ :=
    frozenGainLossFlow_stability_intervalIntegrable ht hnu hmu hG hH
  have hEn (s : ℝ) (hs : s ∈ Icc 0 t) : 0 ≤ En s ∧ En s ≤ 1 := by
    refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
    exact integral_nonneg hs.2 (fun r hr => hnu0 r ⟨hs.1.trans hr.1, hr.2⟩)
  have hdiff (s : ℝ) (hs : s ∈ Icc 0 t) : |En s - Em s| ≤ L s :=
    abs_attenuation_sub_le_integral_abs_sub ht hnu hmu hnu0 hmu0 hs
  have hzero : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hinit : |En 0 * a - Em 0 * a'| ≤ |a - a'| + |a'| * L 0 :=
    (abs_attenuated_product_sub_le (hEn 0 hzero).1 (hEn 0 hzero).2).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdiff 0 hzero) (abs_nonneg a')))
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 t) :
      |En s * G s - Em s * H s| ≤ |G s - H s| + |H s| * L s :=
    (abs_attenuated_product_sub_le (hEn s hs).1 (hEn s hs).2).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdiff s hs) (abs_nonneg (H s))))
  have hrewrite : frozenGainLossFlow a nu G t - frozenGainLossFlow a' mu H t =
      (En 0 * a - Em 0 * a') + ∫ s in (0 : ℝ)..t, (En s * G s - Em s * H s) := by
    rw [intervalIntegral.integral_sub hEnG hEmH]
    dsimp only [frozenGainLossFlow, En, Em]
    ring
  rw [hrewrite]
  calc
    _ ≤ |En 0 * a - Em 0 * a'| + |∫ s in (0 : ℝ)..t, (En s * G s - Em s * H s)| :=
      abs_add_le _ _
    _ ≤ (|a - a'| + |a'| * L 0) + ∫ s in (0 : ℝ)..t, |En s * G s - Em s * H s| :=
      add_le_add hinit (abs_integral_le_integral_abs ht)
    _ ≤ (|a - a'| + |a'| * L 0) +
        ∫ s in (0 : ℝ)..t, (|G s - H s| + |H s| * L s) :=
      add_le_add le_rfl (integral_mono_on ht (hEnG.sub hEmH).abs (hGH.add hHL) hpoint)
    _ = _ := by
      rw [intervalIntegral.integral_add hGH hHL]
      dsimp only [L]
      ring

end Boltzmann.Kinetic
