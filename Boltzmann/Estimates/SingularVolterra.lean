module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Half-singular Volterra comparison for a bounded measurable input

The scalar kernel is literally `(t - s) ^ (-1 / 2 : ℝ)`. Real powers assign
value zero at the endpoint `s = t`; this single-point convention has no
effect on the interval integral. Kernel and product integrability are proved,
not assumed. The input need only be AE strongly measurable and bounded
nonnegative on the closed finite interval; it need not be continuous.

Source context: complete locked arXiv:2408.07818v3 Appendix A, printed pages
188--189, especially the singular Volterra inequality following (A.10).
This scalar comparison does not derive that inequality for the actual Bol
norm, its temporal measurability, or its preliminary finite bound. It makes
no lattice-cover assumption, changes no Euclidean unit-ball definition, and
claims neither the density estimate (A.5) nor its derivative counterpart.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory Set

noncomputable section

/-- The literal inverse-square-root time kernel is interval-integrable,
including its assigned endpoint value and the zero-length interval. -/
theorem intervalIntegrable_halfSingularKernel (t : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ)) volume 0 t := by
  have h := (intervalIntegral.intervalIntegrable_rpow'
    (a := (0 : ℝ)) (b := t) (r := (-1 / 2 : ℝ)) (by norm_num)).comp_sub_left t
  simpa only [sub_zero, sub_self] using h.symm

/-- Measurability and a finite scalar bound genuinely supply the product
integrability required by the singular Volterra integral. -/
theorem intervalIntegrable_halfSingularKernel_mul_of_bounded
    {w : ℝ → ℝ} {T M : ℝ}
    (hw : AEStronglyMeasurable w (volume.restrict (Icc 0 T)))
    (hbounds : ∀ s ∈ Icc 0 T, 0 ≤ w s ∧ w s ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * w s) volume 0 t := by
  rw [intervalIntegrable_iff, uIoc_of_le ht.1]
  have hk : Integrable (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ))
      (volume.restrict (Ioc 0 t)) := by
    simpa only [IntegrableOn, uIoc_of_le ht.1] using
      intervalIntegrable_iff.mp (intervalIntegrable_halfSingularKernel t)
  apply hk.mul_bdd (AEStronglyMeasurable.mono_set
    (show Ioc 0 t ⊆ Icc 0 T from fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩) hw)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hbounds s hsT).1]
  exact (hbounds s hsT).2

private theorem integrableOn_halfSingularKernel_exp {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ) * Real.exp (-(ρ * u))) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := (-1 / 2 : ℝ)) (by norm_num) zero_lt_one hρ

private theorem integral_halfSingularKernel_exp {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ u : ℝ in Ioi 0, u ^ (-1 / 2 : ℝ) * Real.exp (-(ρ * u))) =
      Real.sqrt Real.pi / Real.sqrt ρ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 / 2 : ℝ)) (by norm_num) hρ
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] at h
  rw [h, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  ring

/-- The discounted singular kernel has the exact full-half-line Laplace
majorant. Positivity of the discount is explicit. -/
theorem integral_halfSingularKernel_exp_le
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) * Real.exp (-(ρ * (t - s)))) ≤
      Real.sqrt Real.pi / Real.sqrt ρ := by
  rw [intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ) * Real.exp (-(ρ * u))) t,
    sub_self, sub_zero, intervalIntegral.integral_of_le ht]
  rw [← integral_halfSingularKernel_exp hρ]
  apply setIntegral_mono_set (integrableOn_halfSingularKernel_exp hρ)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  · exact Filter.Eventually.of_forall fun u hu ↦ hu.1

/-- Exponential comparison for the exact singular kernel, without input
continuity. The preliminary bound `M` is absent from the conclusion. -/
theorem le_exp_of_nonneg_bounded_halfSingularVolterra
    {w : ℝ → ℝ} {T B C M ρ : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hsmall : C * (Real.sqrt Real.pi / Real.sqrt ρ) < 1)
    (hw : AEStronglyMeasurable w (volume.restrict (Icc 0 T)))
    (hbounds : ∀ s ∈ Icc 0 T, 0 ≤ w s ∧ w s ≤ M)
    (hvolterra : ∀ t ∈ Icc 0 T,
      w t ≤ B + C * ∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) * w s) :
    ∀ t ∈ Icc 0 T,
      w t ≤ (B / (1 - C * (Real.sqrt Real.pi / Real.sqrt ρ))) * Real.exp (ρ * t) := by
  classical
  let H : ℝ := Real.sqrt Real.pi / Real.sqrt ρ
  let values : Set ℝ := (fun t : ℝ ↦ Real.exp (-(ρ * t)) * w t) '' Icc 0 T
  let R : ℝ := sSup values
  have hexp_le (t : ℝ) (ht : t ∈ Icc 0 T) : Real.exp (-(ρ * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hρ.le ht.1))
  have hvalues : BddAbove values := by
    refine ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (mul_le_of_le_one_left (hbounds t ht).1 (hexp_le t ht)).trans (hbounds t ht).2
  have hnonempty : values.Nonempty :=
    ⟨Real.exp (-(ρ * 0)) * w 0, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩
  have hR (t : ℝ) (ht : t ∈ Icc 0 T) : Real.exp (-(ρ * t)) * w t ≤ R :=
    le_csSup hvalues ⟨t, ht, rfl⟩
  have hRnonneg : 0 ≤ R :=
    (mul_nonneg (Real.exp_pos _).le (hbounds 0 ⟨le_rfl, hT⟩).1).trans (hR 0 ⟨le_rfl, hT⟩)
  have hwexp (t : ℝ) (ht : t ∈ Icc 0 T) : w t ≤ R * Real.exp (ρ * t) := by
    calc
      w t = Real.exp (ρ * t) * (Real.exp (-(ρ * t)) * w t) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (ρ * t) * R := mul_le_mul_of_nonneg_left (hR t ht) (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  have each (t : ℝ) (ht : t ∈ Icc 0 T) :
      Real.exp (-(ρ * t)) * w t ≤ B + C * R * H := by
    have hkR : IntervalIntegrable
        (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * (R * Real.exp (ρ * s))) volume 0 t :=
      (intervalIntegrable_halfSingularKernel t).mul_continuousOn (by fun_prop)
    have hint : (∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) * w s) ≤
        (R * Real.exp (ρ * t)) * H := by
      calc
        _ ≤ ∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) * (R * Real.exp (ρ * s)) := by
          apply intervalIntegral.integral_mono_on ht.1
            (intervalIntegrable_halfSingularKernel_mul_of_bounded hw hbounds ht) hkR
          intro s hs
          exact mul_le_mul_of_nonneg_left (hwexp s ⟨hs.1, hs.2.trans ht.2⟩)
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
        _ = (R * Real.exp (ρ * t)) *
            ∫ s in (0 : ℝ)..t,
              (t - s) ^ (-1 / 2 : ℝ) * Real.exp (-(ρ * (t - s))) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro s _hs
          have he : Real.exp (ρ * t) * Real.exp (-(ρ * (t - s))) = Real.exp (ρ * s) := by
            rw [← Real.exp_add]
            congr 1
            ring
          calc
            _ = (t - s) ^ (-1 / 2 : ℝ) *
                (R * (Real.exp (ρ * t) * Real.exp (-(ρ * (t - s))))) := by rw [he]
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (integral_halfSingularKernel_exp_le hρ ht.1)
          (mul_nonneg hRnonneg (Real.exp_pos _).le)
    have hwt := (hvolterra t ht).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint hC))
    calc
      Real.exp (-(ρ * t)) * w t ≤
          Real.exp (-(ρ * t)) * (B + C * ((R * Real.exp (ρ * t)) * H)) :=
        mul_le_mul_of_nonneg_left hwt (Real.exp_pos _).le
      _ = Real.exp (-(ρ * t)) * B + C * R * H := by
        have he : Real.exp (-(ρ * t)) * Real.exp (ρ * t) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc
          _ = Real.exp (-(ρ * t)) * B +
              C * R * H * (Real.exp (-(ρ * t)) * Real.exp (ρ * t)) := by ring
          _ = _ := by rw [he, mul_one]
      _ ≤ _ := add_le_add (mul_le_of_le_one_left hB (hexp_le t ht)) le_rfl
  have hRineq : R ≤ B + C * R * H := by
    apply csSup_le hnonempty
    rintro _ ⟨t, ht, rfl⟩
    exact each t ht
  have hden : 0 < 1 - C * H := sub_pos.mpr hsmall
  have hRbound : R ≤ B / (1 - C * H) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith [hRineq]
  intro t ht
  exact (hwexp t ht).trans (mul_le_mul_of_nonneg_right hRbound (Real.exp_pos _).le)

/-- A concrete discount removes the smallness condition for every finite
time interval. The resulting constant depends only on `B`, `C`, and time,
not on the preliminary bound for the measurable input. -/
theorem le_two_mul_exp_of_nonneg_bounded_halfSingularVolterra
    {w : ℝ → ℝ} {T B C M : ℝ}
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hw : AEStronglyMeasurable w (volume.restrict (Icc 0 T)))
    (hbounds : ∀ s ∈ Icc 0 T, 0 ≤ w s ∧ w s ≤ M)
    (hvolterra : ∀ t ∈ Icc 0 T,
      w t ≤ B + C * ∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) * w s) :
    ∀ t ∈ Icc 0 T,
      w t ≤ 2 * B * Real.exp ((1 + 2 * C * Real.sqrt Real.pi) ^ 2 * t) := by
  let r : ℝ := 1 + 2 * C * Real.sqrt Real.pi
  have hr : 0 < r := by dsimp [r]; positivity
  have hrho : 0 < r ^ 2 := sq_pos_of_pos hr
  have hhalf : C * (Real.sqrt Real.pi / Real.sqrt (r ^ 2)) ≤ 1 / 2 := by
    rw [Real.sqrt_sq hr.le, ← mul_div_assoc]
    apply (div_le_iff₀ hr).mpr
    dsimp [r]
    linarith
  have hsmall : C * (Real.sqrt Real.pi / Real.sqrt (r ^ 2)) < 1 :=
    lt_of_le_of_lt hhalf (by norm_num)
  have hden : 0 < 1 - C * (Real.sqrt Real.pi / Real.sqrt (r ^ 2)) := sub_pos.mpr hsmall
  have hBbound : B / (1 - C * (Real.sqrt Real.pi / Real.sqrt (r ^ 2))) ≤ 2 * B := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have comparison := le_exp_of_nonneg_bounded_halfSingularVolterra
    hT hB hC hrho hsmall hw hbounds hvolterra
  intro t ht
  exact (comparison t ht).trans (mul_le_mul_of_nonneg_right hBbound (Real.exp_pos _).le)

end

end Boltzmann.Kinetic
