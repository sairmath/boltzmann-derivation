module

public import Boltzmann.Statistical.ConfigurationAppendMeasure

/-!
# Tonelli for a series of tail integrals

Locked source: arXiv:2408.07818v3, equations (1.7)-(1.8), printed page 4;
Definition 4.8, equations (4.17)-(4.18), printed page 37.

The correlation series `Σ_n (1/n!) ∫ W_{s+n}(z, z_tail) dz_tail` is summed
under an integral over the retained configuration `z`.  When the weighted
`L^1` norms `Σ_n (1/n!) ‖W_{s+n}‖_{L^1}` have a finite sum, Tonelli gives
that the weighted tail integrals converge absolutely at almost every `z`.
This file proves that for an arbitrary sequence of integrable
`(s+n)`-particle functions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The `L^1` norm of an `(s+n)`-particle function is the iterated integral
of its tail norms. -/
theorem lintegral_enorm_eq_lintegral_tail {d s n : ℕ}
    {F : Boltzmann.Configuration d (s + n) → ℝ} (hF : AEStronglyMeasurable F volume) :
    ∫⁻ w, ‖F w‖ₑ =
      ∫⁻ z : Boltzmann.Configuration d s,
        ∫⁻ zTail : Boltzmann.Configuration d n, ‖F (appendConfiguration z zTail)‖ₑ := by
  haveI : SigmaFinite (volume : Measure (Boltzmann.Configuration d s)) :=
    Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Boltzmann.Configuration d n)) :=
    Measure.pi.sigmaFinite _
  let e := configurationAppendMeasurableEquiv d s n
  have hmp := measurePreserving_configurationAppendMeasurableEquiv d s n
  have hcomp : AEMeasurable (fun p : Boltzmann.Configuration d s × Boltzmann.Configuration d n ↦
      ‖F (e p)‖ₑ)
      ((volume : Measure (Boltzmann.Configuration d s)).prod
        (volume : Measure (Boltzmann.Configuration d n))) :=
    hF.enorm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding (fun w ↦ ‖F w‖ₑ),
    lintegral_prod _ hcomp]
  refine lintegral_congr fun z ↦ lintegral_congr fun zTail ↦ ?_
  show ‖F (e (z, zTail))‖ₑ = ‖F (appendConfiguration z zTail)‖ₑ
  rw [configurationAppendMeasurableEquiv_apply]

/-- **Tonelli for a series of tails.**  If the weighted `L^1` norms of a
sequence of `(s+n)`-particle functions have a finite sum, then at almost
every retained configuration the weighted tail integrals converge
absolutely. -/
theorem ae_summable_tail_integral_of_tsum_ne_top {d s : ℕ}
    (F : ∀ n : ℕ, Boltzmann.Configuration d (s + n) → ℝ)
    (hF : ∀ n, Integrable (F n))
    (c : ℕ → ℝ≥0∞) (hc : ∀ n, c n ≠ ⊤)
    (hbound : (∑' n : ℕ, c n * ∫⁻ w, ‖F n w‖ₑ) ≠ ⊤) :
    ∀ᵐ z : Boltzmann.Configuration d s,
      Summable fun n : ℕ ↦ (c n).toReal *
        ∫ zTail : Boltzmann.Configuration d n, F n (appendConfiguration z zTail) := by
  haveI : SigmaFinite (volume : Measure (Boltzmann.Configuration d s)) :=
    Measure.pi.sigmaFinite _
  haveI : ∀ n, SigmaFinite (volume : Measure (Boltzmann.Configuration d n)) :=
    fun n ↦ Measure.pi.sigmaFinite _
  let G : ℕ → Boltzmann.Configuration d s → ℝ≥0∞ := fun n z ↦
    ∫⁻ zTail : Boltzmann.Configuration d n, ‖F n (appendConfiguration z zTail)‖ₑ
  have hGmeas : ∀ n, AEMeasurable (G n) := by
    intro n
    let e := configurationAppendMeasurableEquiv d s n
    have hmp := measurePreserving_configurationAppendMeasurableEquiv d s n
    have hcomp : AEMeasurable
        (fun p : Boltzmann.Configuration d s × Boltzmann.Configuration d n ↦ ‖F n (e p)‖ₑ)
        ((volume : Measure (Boltzmann.Configuration d s)).prod
          (volume : Measure (Boltzmann.Configuration d n))) :=
      (hF n).aestronglyMeasurable.enorm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    have := hcomp.lintegral_prod_right'
    refine this.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    refine lintegral_congr fun zTail ↦ ?_
    show ‖F n (e (z, zTail))‖ₑ = ‖F n (appendConfiguration z zTail)‖ₑ
    rw [configurationAppendMeasurableEquiv_apply]
  have hseries : (∫⁻ z : Boltzmann.Configuration d s, ∑' n : ℕ, c n * G n z) ≠ ⊤ := by
    rw [lintegral_tsum fun n ↦ (hGmeas n).const_mul (c n)]
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) (lt_top_iff_ne_top.mpr hbound))
    refine tsum_congr fun n ↦ ?_
    rw [lintegral_const_mul' _ _ (hc n),
      lintegral_enorm_eq_lintegral_tail (hF n).aestronglyMeasurable]
  have hae : ∀ᵐ z : Boltzmann.Configuration d s, (∑' n : ℕ, c n * G n z) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun n ↦ (hGmeas n).const_mul (c n)) hseries
  have htails : ∀ᵐ z : Boltzmann.Configuration d s, ∀ n : ℕ,
      Integrable fun zTail : Boltzmann.Configuration d n ↦ F n (appendConfiguration z zTail) := by
    rw [ae_all_iff]
    exact fun n ↦ Integrable.ae_integrable_tail_of_append (hF n)
  filter_upwards [hae, htails] with z hz htail
  have hsumReal : Summable fun n : ℕ ↦ (c n).toReal * (G n z).toReal := by
    have := ENNReal.summable_toReal (lt_top_iff_ne_top.mp hz)
    refine this.congr fun n ↦ ?_
    rw [ENNReal.toReal_mul]
  refine Summable.of_norm_bounded hsumReal fun n ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  calc ‖∫ zTail : Boltzmann.Configuration d n, F n (appendConfiguration z zTail)‖
      ≤ ∫ zTail : Boltzmann.Configuration d n, ‖F n (appendConfiguration z zTail)‖ :=
        norm_integral_le_integral_norm _
    _ = (G n z).toReal :=
        integral_norm_eq_lintegral_enorm (htail n).aestronglyMeasurable

end

end Boltzmann.Statistical
