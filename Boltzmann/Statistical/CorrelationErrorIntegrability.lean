module

public import Boltzmann.Statistical.FiniteCorrelationError

/-!
# The guarded correlation error is a genuine real L1 error

The finite, extended error bound from `Boltzmann.Statistical.FiniteCorrelationError` is converted here
to integrability of the real density difference and to the literal absolute
value integral in equation (1.18), locked paper pages 5--7.

Measurability of the actual rescaled correlation and the one-particle density
are explicit representation premises. This file does not construct the sector
evolution or infer its measurability from an unrelated operator family. The
comparison's measurability is proved from its actual finite product and the
literal non-overlap indicator.

Finiteness is proved before using a real integral or `ENNReal.toReal`. Thus
neither totalization of a nonintegrable Bochner integral nor conversion of an
infinite extended error to zero can certify any of the bounds below.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- The actual real difference in equation (1.18), on the unchanged ambient
configuration carrier and with the unchanged product comparison. -/
def realCorrelationDifference {d : ℕ} (ε : ℝ) (W : SectorDensityEvolution d)
    (s : ℕ) (t : ℝ≥0) (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (z : Boltzmann.Configuration d s) : ℝ :=
  (rescaledCorrelation ε W s t z).toReal -
    (boltzmannProductComparison ε s f z).toReal

/-- The exact finite product comparison is measurable whenever the
one-particle density is measurable. -/
theorem measurable_boltzmannProductComparison {d : ℕ} (ε : ℝ) (s : ℕ)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (hf : Measurable f) :
    Measurable (boltzmannProductComparison ε s f) :=
  (measurable_productDensity hf).mul (measurable_nonoverlapIndicator d s ε)

/-- The real difference is measurable under the two explicit representation
premises; taking real values is a measurable operation. -/
theorem measurable_realCorrelationDifference {d : ℕ}
    (ε : ℝ) (W : SectorDensityEvolution d) (s : ℕ) (t : ℝ≥0)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (hcorrelation : Measurable (rescaledCorrelation ε W s t))
    (hf : Measurable f) :
    Measurable (realCorrelationDifference ε W s t f) :=
  (ENNReal.measurable_toReal.comp hcorrelation).sub
    (ENNReal.measurable_toReal.comp
      (measurable_boltzmannProductComparison ε s f hf))

namespace FiniteCorrelationErrorBound

variable {d : ℕ} {ε : ℝ} {W : SectorDensityEvolution d}
  {s : ℕ} {t : ℝ≥0} {f : Boltzmann.PhasePoint d → ℝ≥0∞} {bound : ℝ}

/-- The extended integral of the real absolute difference is finite, by the
guarded error bound and its proved finite-representative identification. -/
theorem realError_ne_top (h : FiniteCorrelationErrorBound ε W s t f bound) :
    realCorrelationErrorL1 ε W s t f ≠ ⊤ := by
  rw [← correlationErrorL1_eq_realCorrelationErrorL1 ε W s t f h.1 h.2.1]
  exact h.error_ne_top

/-- The guarded finite bound supplies the finite integral of the norm, and
the explicit measurability premises supply the other half of integrability. -/
theorem integrable_realDifference
    (h : FiniteCorrelationErrorBound ε W s t f bound)
    (hcorrelation : Measurable (rescaledCorrelation ε W s t))
    (hf : Measurable f) :
    Integrable (realCorrelationDifference ε W s t f) volume := by
  refine ⟨(measurable_realCorrelationDifference ε W s t f hcorrelation hf).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [realCorrelationDifference, Real.norm_eq_abs,
    realCorrelationErrorL1] using lt_top_iff_ne_top.mpr h.realError_ne_top

/-- The absolute-value integrand of the literal real L1 error is itself
integrable, not merely an expression to which a totalized integral is applied. -/
theorem integrable_abs_realDifference
    (h : FiniteCorrelationErrorBound ε W s t f bound)
    (hcorrelation : Measurable (rescaledCorrelation ε W s t))
    (hf : Measurable f) :
    Integrable (fun z : Boltzmann.Configuration d s ↦
      |realCorrelationDifference ε W s t f z|) volume :=
  (h.integrable_realDifference hcorrelation hf).abs

/-- Exact equality between the extended representation and the ordinary
absolute-value integral, with genuine integrability established first. -/
theorem ofReal_integral_abs_eq_realCorrelationErrorL1
    (h : FiniteCorrelationErrorBound ε W s t f bound)
    (hcorrelation : Measurable (rescaledCorrelation ε W s t))
    (hf : Measurable f) :
    ENNReal.ofReal (∫ z : Boltzmann.Configuration d s,
      |realCorrelationDifference ε W s t f z| ∂volume) =
        realCorrelationErrorL1 ε W s t f := by
  simpa only [Real.norm_eq_abs, Real.enorm_eq_ofReal_abs,
    realCorrelationDifference, realCorrelationErrorL1] using
    ofReal_integral_norm_eq_lintegral_enorm
      (h.integrable_realDifference hcorrelation hf)

/-- The real L1 integral is exactly the real value of the finite extended
absolute-difference integral. -/
theorem integral_abs_eq_realCorrelationErrorL1_toReal
    (h : FiniteCorrelationErrorBound ε W s t f bound)
    (hcorrelation : Measurable (rescaledCorrelation ε W s t))
    (hf : Measurable f) :
    (∫ z : Boltzmann.Configuration d s,
      |realCorrelationDifference ε W s t f z| ∂volume) =
        (realCorrelationErrorL1 ε W s t f).toReal := by
  simpa only [Real.norm_eq_abs, Real.enorm_eq_ofReal_abs,
    realCorrelationDifference, realCorrelationErrorL1] using
    integral_norm_eq_lintegral_enorm
      (h.integrable_realDifference hcorrelation hf).aestronglyMeasurable

/-- The same real L1 integral is the original correlation error, after its
finite-density representation bridge and finiteness have both been proved. -/
theorem integral_abs_eq_correlationErrorL1_toReal
    (h : FiniteCorrelationErrorBound ε W s t f bound)
    (hcorrelation : Measurable (rescaledCorrelation ε W s t))
    (hf : Measurable f) :
    (∫ z : Boltzmann.Configuration d s,
      |realCorrelationDifference ε W s t f z| ∂volume) =
        (correlationErrorL1 ε W s t f).toReal := by
  rw [correlationErrorL1_eq_realCorrelationErrorL1 ε W s t f h.1 h.2.1]
  exact h.integral_abs_eq_realCorrelationErrorL1_toReal hcorrelation hf

/-- The literal real L1 inequality in (1.18), retaining the explicit
nonnegative real bound and the unchanged ambient measure. -/
theorem integral_abs_le
    (h : FiniteCorrelationErrorBound ε W s t f bound)
    (hcorrelation : Measurable (rescaledCorrelation ε W s t))
    (hf : Measurable f) (hbound : 0 ≤ bound) :
    (∫ z : Boltzmann.Configuration d s,
      |realCorrelationDifference ε W s t f z| ∂volume) ≤ bound := by
  rw [h.integral_abs_eq_correlationErrorL1_toReal hcorrelation hf]
  exact h.toReal_le hbound

end FiniteCorrelationErrorBound

/-- Under the explicit measurable, finite-density representation conditions,
the guarded extended error bound is equivalent to the genuine real L1 bound:
the difference is integrable and its ordinary absolute-value integral is
bounded. The reverse implication also uses integrability before identifying
the real and extended integrals. -/
theorem finiteCorrelationErrorBound_iff_integrable_integral_abs_le {d : ℕ}
    (ε : ℝ) (W : SectorDensityEvolution d) (s : ℕ) (t : ℝ≥0)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (bound : ℝ)
    (hcorrelation : Measurable (rescaledCorrelation ε W s t))
    (hf : Measurable f)
    (correlationAEfinite : ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
      rescaledCorrelation ε W s t z ≠ ⊤)
    (comparisonAEfinite : ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
      boltzmannProductComparison ε s f z ≠ ⊤)
    (hbound : 0 ≤ bound) :
    FiniteCorrelationErrorBound ε W s t f bound ↔
      Integrable (realCorrelationDifference ε W s t f) volume ∧
        (∫ z : Boltzmann.Configuration d s,
          |realCorrelationDifference ε W s t f z| ∂volume) ≤ bound := by
  constructor
  · intro h
    exact ⟨h.integrable_realDifference hcorrelation hf,
      h.integral_abs_le hcorrelation hf hbound⟩
  · rintro ⟨integrable, integral_le⟩
    apply (finiteCorrelationErrorBound_iff_realCorrelationErrorL1_le
      ε W s t f bound correlationAEfinite comparisonAEfinite).mpr
    have identification :
        ENNReal.ofReal (∫ z : Boltzmann.Configuration d s,
          |realCorrelationDifference ε W s t f z| ∂volume) =
            realCorrelationErrorL1 ε W s t f := by
      simpa only [Real.norm_eq_abs, Real.enorm_eq_ofReal_abs,
        realCorrelationDifference, realCorrelationErrorL1] using
        ofReal_integral_norm_eq_lintegral_enorm integrable
    rw [← identification]
    exact ENNReal.ofReal_le_ofReal integral_le

end

end Boltzmann.Statistical
