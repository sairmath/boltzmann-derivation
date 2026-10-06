module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Positive frozen gain--loss evolution on a closed time interval

The scalar attenuation formula is the integrating-factor form of the gain
minus density-times-loss-frequency equation underlying the locked paper's
equation (1.13), pages 5--7, and its Duhamel formula (A.6), pages 188--189.
Here the two real coefficient functions are explicitly continuous only on
the admitted interval. This is a generic scalar theorem, not an additional
regularity field for the paper's original solution predicate.

All time integrability is derived before FTC. The literal positive formula,
its differential equation, and uniqueness include the zero-length interval.
No spatial differentiation, iteration, fixed point, or signed clipping is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
open scoped Interval
open intervalIntegral

namespace Boltzmann.Kinetic

/-- The literal attenuation step, with the actual loss primitive from each
gain time to the target time. -/
noncomputable def frozenGainLossFlow (a : ℝ) (nu G : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ s in (0 : ℝ)..t, nu s)) * a +
    ∫ s in (0 : ℝ)..t, Real.exp (-(∫ u in s..t, nu u)) * G s

private theorem primitive_intervalIntegrable
    {T : ℝ} {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable F volume 0 t :=
  (hF.mono (fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩)).intervalIntegrable_of_Icc ht.1

private theorem primitive_hasDerivWithinAt
    {T : ℝ} {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => ∫ s in (0 : ℝ)..r, F s) (F t) (Icc 0 T) t := by
  haveI : Fact (t ∈ Icc (0 : ℝ) T) := ⟨ht⟩
  exact integral_hasDerivWithinAt_right (primitive_intervalIntegrable hF ht)
    (hF.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hF t ht)

private theorem primitive_continuousOn
    {T : ℝ} {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, F s) (Icc 0 T) :=
  fun _ ht => (primitive_hasDerivWithinAt hF ht).continuousWithinAt

private theorem attenuation_eq
    {T : ℝ} {nu : ℝ → ℝ} (hnu : ContinuousOn nu (Icc 0 T))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Real.exp (-(∫ u in s..t, nu u)) =
      Real.exp (-(∫ u in (0 : ℝ)..t, nu u)) *
        Real.exp (∫ u in (0 : ℝ)..s, nu u) := by
  rw [← integral_interval_sub_left (primitive_intervalIntegrable hnu ht)
    (primitive_intervalIntegrable hnu hs), ← Real.exp_add]
  congr 1
  ring

/-- Both loss primitives and both equivalent gain integrands are genuinely
interval integrable; no value of either coefficient outside `[0,T]` is used. -/
theorem frozenGainLossFlow_intervalIntegrable
    {T : ℝ} {nu G : ℝ → ℝ}
    (hnu : ContinuousOn nu (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable nu volume 0 t ∧
      (∀ s ∈ Icc 0 T, IntervalIntegrable nu volume s t) ∧
      IntervalIntegrable (fun s => Real.exp (∫ u in (0 : ℝ)..s, nu u) * G s)
        volume 0 t ∧
      IntervalIntegrable (fun s => Real.exp (-(∫ u in s..t, nu u)) * G s)
        volume 0 t := by
  have hn := primitive_intervalIntegrable hnu ht
  have hw := primitive_intervalIntegrable ((primitive_continuousOn hnu).rexp.mul hG) ht
  refine ⟨hn, fun s hs => (primitive_intervalIntegrable hnu hs).symm.trans hn, hw, ?_⟩
  apply (hw.const_mul (Real.exp (-(∫ u in (0 : ℝ)..t, nu u)))).congr
  intro s hs
  rw [uIoc_of_le ht.1] at hs
  dsimp only [Pi.mul_apply]
  rw [attenuation_eq hnu ⟨hs.1.le, hs.2.trans ht.2⟩ ht]
  exact (mul_assoc _ _ _).symm

/-- The literal attenuation formula equals its fixed-base integrating-factor
form on the physical interval. -/
theorem frozenGainLossFlow_eq_integratingFactor
    {T : ℝ} (a : ℝ) {nu G : ℝ → ℝ}
    (hnu : ContinuousOn nu (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    frozenGainLossFlow a nu G t =
      Real.exp (-(∫ s in (0 : ℝ)..t, nu s)) *
        (a + ∫ s in (0 : ℝ)..t, Real.exp (∫ u in (0 : ℝ)..s, nu u) * G s) := by
  unfold frozenGainLossFlow
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  dsimp only
  rw [attenuation_eq hnu ⟨hs.1, hs.2.trans ht.2⟩ ht, mul_assoc]

/-- The initial value is exact, independently of coefficient assumptions. -/
theorem frozenGainLossFlow_zero (a : ℝ) (nu G : ℝ → ℝ) :
    frozenGainLossFlow a nu G 0 = a := by
  simp [frozenGainLossFlow]

/-- Nonnegative initial value and gain give a nonnegative literal flow.
The loss frequency need not have either sign for this conclusion. -/
theorem frozenGainLossFlow_nonneg
    {T a : ℝ} {nu G : ℝ → ℝ} (ha : 0 ≤ a)
    (hG : ∀ s ∈ Icc 0 T, 0 ≤ G s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ frozenGainLossFlow a nu G t := by
  refine add_nonneg (mul_nonneg (Real.exp_nonneg _) ha) ?_
  exact integral_nonneg ht.1 (fun s hs =>
    mul_nonneg (Real.exp_nonneg _) (hG s ⟨hs.1, hs.2.trans ht.2⟩))

/-- The actual attenuation flow solves the gain--loss ODE within the closed
interval, including both endpoints and the singleton interval. -/
theorem frozenGainLossFlow_hasDerivWithinAt
    {T : ℝ} (a : ℝ) {nu G : ℝ → ℝ}
    (hnu : ContinuousOn nu (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (frozenGainLossFlow a nu G)
      (G t - nu t * frozenGainLossFlow a nu G t) (Icc 0 T) t := by
  have hn := primitive_hasDerivWithinAt hnu ht
  have hw := primitive_hasDerivWithinAt ((primitive_continuousOn hnu).rexp.mul hG) ht
  have hd := (hn.neg.exp.mul (hw.const_add a)).congr_of_mem
    (f₁ := frozenGainLossFlow a nu G)
    (fun s hs => frozenGainLossFlow_eq_integratingFactor a hnu hs) ht
  simp only [Pi.neg_apply, Pi.mul_apply] at hd
  apply hd.congr_deriv
  rw [frozenGainLossFlow_eq_integratingFactor a hnu ht]
  have he : Real.exp (-(∫ s in (0 : ℝ)..t, nu s)) *
      Real.exp (∫ s in (0 : ℝ)..t, nu s) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (G t) * he

/-- Continuity is derived from the actual within-interval derivative. -/
theorem frozenGainLossFlow_continuousOn
    {T : ℝ} (a : ℝ) {nu G : ℝ → ℝ}
    (hnu : ContinuousOn nu (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T)) :
    ContinuousOn (frozenGainLossFlow a nu G) (Icc 0 T) :=
  fun _ ht => (frozenGainLossFlow_hasDerivWithinAt a hnu hG ht).continuousWithinAt

/-- A genuine solution of the scalar ODE with the same initial value equals
the literal attenuation formula. The integrating-factor derivative is
continuous and hence integrable before applying FTC; no desired formula or
integrability assumption is supplied by the caller. -/
theorem eq_frozenGainLossFlow_of_hasDerivWithinAt
    {T a : ℝ} {nu G u : ℝ → ℝ} (hT : 0 ≤ T)
    (hnu : ContinuousOn nu (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T))
    (hder : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt u (G t - nu t * u t) (Icc 0 T) t)
    (hinit : u 0 = a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t = frozenGainLossFlow a nu G t := by
  have hweight := (primitive_continuousOn hnu).rexp
  have hw := hweight.mul hG
  have hint : IntervalIntegrable
      (fun s => Real.exp (∫ r in (0 : ℝ)..s, nu r) * G s) volume 0 t :=
    (hw.intervalIntegrable_of_Icc hT).mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2)
  have hd : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r => Real.exp (∫ b in (0 : ℝ)..r, nu b) * u r)
        (Real.exp (∫ b in (0 : ℝ)..s, nu b) * G s) s := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hprod := ((primitive_hasDerivWithinAt hnu hsT).exp.mul (hder s hsT)).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    apply hprod.congr_deriv
    ring
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((hweight.mul hu).mono (Icc_subset_Icc le_rfl ht.2)) hd hint
  simp only [Pi.mul_apply, integral_same, Real.exp_zero, one_mul, hinit] at hFTC
  rw [frozenGainLossFlow_eq_integratingFactor a hnu ht]
  rw [hFTC]
  have he : Real.exp (-(∫ s in (0 : ℝ)..t, nu s)) *
      Real.exp (∫ s in (0 : ℝ)..t, nu s) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination -(u t) * he

end Boltzmann.Kinetic
