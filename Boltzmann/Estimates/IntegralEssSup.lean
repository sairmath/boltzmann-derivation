module

public import Boltzmann.Estimates.ParameterizedEssSup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrating actual essential bounds over a parameter

This is a generic measure-theoretic prerequisite for the spatial-translation
Duhamel comparison in locked arXiv:2408.07818v3, complete printed Appendix A
pages 188--189. Both carriers are arbitrary measurable spaces and both
measures are s-finite, so an exact restricted time measure is permitted.

Joint measurability makes the actual parameterized essential supremum
measurable. Measurable Fubini then reverses the two almost-everywhere
quantifiers before integration. The conclusion is a one-sided inequality,
not an interchange identity or a common exceptional set for all parameters.

The signed-integral companion uses the norm-integral inequality and a
finite measurable weight. It does not assert Bochner integrability: an
actual Duhamel consumer must establish its time integrability separately.
No ordinary supremum, spatial regularity, density bound, or desired
translation modulus is assumed or concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The essential supremum of a nonnegative integral is at most the
integral of the actual essential suprema, under joint measurability. -/
theorem essSup_lintegral_le_lintegral_essSup
    {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω]
    (μ : Measure ι) (ν : Measure Ω) [SFinite μ] [SFinite ν]
    {G : ι × Ω → ℝ≥0∞} (hG : Measurable G) :
    essSup (fun z : Ω ↦ ∫⁻ s : ι, G (s, z) ∂μ) ν ≤
      ∫⁻ s : ι, essSup (fun z : Ω ↦ G (s, z)) ν ∂μ := by
  have hsup := measurable_parameterized_essSup ν hG
  have hevent : MeasurableSet {p : ι × Ω |
      G p ≤ essSup (fun z : Ω ↦ G (p.1, z)) ν} :=
    measurableSet_le hG (hsup.comp measurable_fst)
  have each : ∀ᵐ s : ι ∂μ, ∀ᵐ z : Ω ∂ν,
      G (s, z) ≤ essSup (fun w : Ω ↦ G (s, w)) ν :=
    Filter.Eventually.of_forall fun s ↦ ENNReal.ae_le_essSup (fun z : Ω ↦ G (s, z))
  have swapped := (Measure.ae_ae_comm (μ := μ) (ν := ν) hevent).mp each
  exact essSup_le_of_ae_le _ (swapped.mono fun _ hz ↦ lintegral_mono_ae hz)

/-- Bound the weighted absolute value of an actual real integral by the
integrated weighted essential bounds. This inequality alone does not
establish integrability of the real integrand. -/
theorem essSup_weighted_abs_integral_le_lintegral_essSup
    {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω]
    (μ : Measure ι) (ν : Measure Ω) [SFinite μ] [SFinite ν]
    {H : ι × Ω → ℝ} {W : Ω → ℝ≥0∞}
    (hH : Measurable H) (hW : Measurable W) (hWfinite : ∀ z, W z ≠ ⊤) :
    essSup (fun z : Ω ↦ W z * ENNReal.ofReal |∫ s : ι, H (s, z) ∂μ|) ν ≤
      ∫⁻ s : ι, essSup (fun z : Ω ↦ W z * ENNReal.ofReal |H (s, z)|) ν ∂μ := by
  have habs : Measurable (fun p : ι × Ω ↦ |H p|) :=
    continuous_abs.measurable.comp hH
  have hG : Measurable (fun p : ι × Ω ↦ W p.2 * ENNReal.ofReal |H p|) :=
    (hW.comp measurable_snd).mul habs.ennreal_ofReal
  have pointwise (z : Ω) :
      W z * ENNReal.ofReal |∫ s : ι, H (s, z) ∂μ| ≤
        ∫⁻ s : ι, W z * ENNReal.ofReal |H (s, z)| ∂μ := by
    have hnorm : ENNReal.ofReal |∫ s : ι, H (s, z) ∂μ| ≤
        ∫⁻ s : ι, ENNReal.ofReal |H (s, z)| ∂μ := by
      simpa only [Real.enorm_eq_ofReal_abs] using
        enorm_integral_le_lintegral_enorm (μ := μ) (fun s : ι ↦ H (s, z))
    calc
      _ ≤ W z * ∫⁻ s : ι, ENNReal.ofReal |H (s, z)| ∂μ := mul_le_mul' le_rfl hnorm
      _ = _ := (lintegral_const_mul' (W z) _ (hWfinite z)).symm
  exact (essSup_mono_ae (μ := ν) (Filter.Eventually.of_forall pointwise)).trans
    (essSup_lintegral_le_lintegral_essSup μ ν
      (G := fun p : ι × Ω ↦ W p.2 * ENNReal.ofReal |H p|) hG)

end

end Boltzmann.Estimates
