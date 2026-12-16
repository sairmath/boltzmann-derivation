module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Volterra comparison without continuity of the input

This is an implementation lemma for later weighted-mass estimates. It does
not assert a Boltzmann mass inequality or derive its hypotheses from a
solution. The input is merely integrable on the closed time interval.
Two genuine primitives provide the continuous differentiable comparison
function required by the derivative form of Gronwall's inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set

namespace Boltzmann.Kinetic

/-- A nonnegative integrable scalar Volterra subsolution has the exponential
bound. No continuity or differentiability of the input is required. -/
theorem le_exp_of_nonneg_integrable_volterra
    {w : ℝ → ℝ} {T B C : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hw : IntegrableOn w (Icc 0 T) volume)
    (hw_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hvolterra : ∀ t ∈ Icc 0 T, w t ≤ B + C * ∫ s in 0..t, w s) :
    ∀ t ∈ Icc 0 T, w t ≤ B * Real.exp (C * t) := by
  classical
  let g : ℝ → ℝ := (Icc 0 T).indicator w
  have hg : Integrable g volume := hw.integrable_indicator measurableSet_Icc
  have hg_eq (t : ℝ) (ht : t ∈ Icc 0 T) : g t = w t :=
    indicator_of_mem ht w
  have hg_nonneg (t : ℝ) : 0 ≤ g t := by
    by_cases ht : t ∈ Icc 0 T
    · rw [hg_eq t ht]
      exact hw_nonneg t ht
    · simp only [g, indicator_of_notMem ht, le_refl]
  have integral_eq (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ s in 0..t, g s) = ∫ s in 0..t, w s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hg_eq s ⟨hs.1, hs.2.trans ht.2⟩
  let v : ℝ → ℝ := fun t => B + C * ∫ s in 0..t, g s
  have hv_cont : Continuous v :=
    continuous_const.add ((hg.continuous_primitive 0).const_mul C)
  have hwv (t : ℝ) (ht : t ∈ Icc 0 T) : w t ≤ v t := by
    simpa only [v, integral_eq t ht] using hvolterra t ht
  have hv_nonneg (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ v t :=
    add_nonneg hB (mul_nonneg hC
      (intervalIntegral.integral_nonneg_of_forall ht.1 hg_nonneg))
  let u : ℝ → ℝ := fun t => B + C * ∫ s in 0..t, v s
  have hu_cont : Continuous u :=
    continuous_const.add ((intervalIntegral.continuous_primitive
      (fun a b => hv_cont.intervalIntegrable a b) 0).const_mul C)
  have hvu (t : ℝ) (ht : t ∈ Icc 0 T) : v t ≤ u t := by
    apply add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC)
    apply intervalIntegral.integral_mono_on ht.1 hg.intervalIntegrable
      (hv_cont.intervalIntegrable 0 t)
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [hg_eq s hsT]
    exact hwv s hsT
  have hu_nonneg (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ u t :=
    (hv_nonneg t ht).trans (hvu t ht)
  have hu_deriv (t : ℝ) : HasDerivAt u (C * v t) t := by
    exact ((intervalIntegral.integral_hasDerivAt_right
      (hv_cont.intervalIntegrable 0 t)
      hv_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hv_cont.continuousAt).const_mul C).const_add B
  have hu_bound := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := u) (f' := fun t => C * v t) (δ := B) (K := C) (ε := 0)
    (a := 0) (b := T) hu_cont.continuousOn
    (fun t _ => (hu_deriv t).hasDerivWithinAt)
    (by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu_nonneg 0 ⟨le_rfl, hT⟩)]
      simp only [u, intervalIntegral.integral_same, mul_zero, add_zero, le_refl])
    (by
      intro t ht
      have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (hv_nonneg t htT)),
        Real.norm_eq_abs, abs_of_nonneg (hu_nonneg t htT), add_zero]
      exact mul_le_mul_of_nonneg_left (hvu t htT) hC)
  intro t ht
  have hut := hu_bound t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hu_nonneg t ht), gronwallBound_ε0,
    sub_zero] at hut
  exact (hwv t ht).trans ((hvu t ht).trans hut)

/-- Measurability and a finite scalar bound supply the integrability needed
by the comparison theorem. The zero-length interval is included. -/
theorem le_exp_of_nonneg_aestronglyMeasurable_bounded_volterra
    {w : ℝ → ℝ} {T B C M : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hw : AEStronglyMeasurable w (volume.restrict (Icc 0 T)))
    (hw_bounds : ∀ t ∈ Icc 0 T, 0 ≤ w t ∧ w t ≤ M)
    (hvolterra : ∀ t ∈ Icc 0 T, w t ≤ B + C * ∫ s in 0..t, w s) :
    ∀ t ∈ Icc 0 T, w t ≤ B * Real.exp (C * t) := by
  apply le_exp_of_nonneg_integrable_volterra hT hB hC
    (IntegrableOn.of_bound measure_Icc_lt_top hw M ?_)
    (fun t ht => (hw_bounds t ht).1) hvolterra
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hw_bounds t ht).1]
  exact (hw_bounds t ht).2

end Boltzmann.Kinetic
