module

public import Boltzmann.Estimates.SingularVolterra

/-!
# Finite ENNReal half-singular integral conversion

This scalar interface converts the literal extended time integral only after
the coefficient and every admitted value are known finite, and the real
half-singular product is genuinely interval-integrable. It does not infer
finiteness from `toReal`, assume an evolution inequality implicitly, or impose
measurability on any uncountable supremum. The closed physical interval and
the zero-length case are retained explicitly.

Source context: the exact half-singular Volterra comparison following (A.10)
on the completely read locked Appendix A, printed pages 188--189. No actual
density propagation or ordinary Bol-norm bound is asserted by this conversion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Exact extended-to-real conversion on the admitted interval, with the real
product integrability supplied before the integral is converted. -/
theorem lintegral_const_mul_halfSingularKernel_ennreal_eq_ofReal
    {T t : ℝ} {U : ℝ → ℝ≥0∞} {K : ℝ≥0∞}
    (hK : K ≠ ⊤) (hU : ∀ s ∈ Icc 0 T, U s ≠ ⊤)
    (ht : t ∈ Icc 0 T)
    (hI : IntervalIntegrable
      (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * (U s).toReal) volume 0 t) :
    (∫⁻ s in Ioc 0 t, K * ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) * U s) =
      ENNReal.ofReal (K.toReal *
        ∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) * (U s).toReal) := by
  let R : ℝ → ℝ := fun s ↦ (t - s) ^ (-1 / 2 : ℝ) * (U s).toReal
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) ENNReal.toReal_nonneg
  have hconversion : (∫⁻ s in Ioc 0 t, ENNReal.ofReal (R s)) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, R s) := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hI) hnonneg).symm
  calc
    _ = ∫⁻ s in Ioc 0 t, K *
        (ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) * U s) := by
      simp only [mul_assoc]
    _ = K * ∫⁻ s in Ioc 0 t, ENNReal.ofReal (R s) := by
      rw [lintegral_const_mul' K _ hK]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp only [R]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _),
        ENNReal.ofReal_toReal (hU s ⟨hs.1.le, hs.2.trans ht.2⟩)]
    _ = ENNReal.ofReal (K.toReal * ∫ s in (0 : ℝ)..t, R s) := by
      rw [hconversion, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hK]
    _ = _ := rfl

/-- An explicitly supplied extended inequality converts to the corresponding
real Volterra inequality. Finiteness is established before every inverse. -/
theorem toReal_le_add_halfSingularIntegral_of_ennreal_le
    {T t : ℝ} {U : ℝ → ℝ≥0∞} {K : ℝ≥0∞}
    (hK : K ≠ ⊤) (hU : ∀ s ∈ Icc 0 T, U s ≠ ⊤)
    (ht : t ∈ Icc 0 T)
    (hI : IntervalIntegrable
      (fun s : ℝ ↦ (t - s) ^ (-1 / 2 : ℝ) * (U s).toReal) volume 0 t)
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hle : U t ≤ B +
      ∫⁻ s in Ioc 0 t, K * ENNReal.ofReal ((t - s) ^ (-1 / 2 : ℝ)) * U s) :
    (U t).toReal ≤ B.toReal + K.toReal *
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) * (U s).toReal := by
  rw [lintegral_const_mul_halfSingularKernel_ennreal_eq_ofReal hK hU ht hI] at hle
  have hnonneg : 0 ≤ K.toReal *
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-1 / 2 : ℝ) * (U s).toReal := by
    apply mul_nonneg ENNReal.toReal_nonneg
    apply intervalIntegral.integral_nonneg ht.1
    intro s hs
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) ENNReal.toReal_nonneg
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hB, ENNReal.ofReal_ne_top⟩) hle
  simpa only [ENNReal.toReal_add hB ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hnonneg] using hreal

end

end Boltzmann.Estimates
