module

public import Boltzmann.Statistical.CorrelationError

/-!
# Finite, literal equation-(1.18) error bounds

The extended nonnegative bound keeps infinity visible. Its real-valued
interpretation requires both density representatives to be finite almost
everywhere. These requirements are conclusions of the guarded predicate,
not hypotheses allowing an infinite error to pass through `toReal`.

Source: Definition 1.3 and Theorem 1, locked paper pages 5--7.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- The literal extended `L1` integral of the difference of real density
representatives. Its identification with equation (1.18) is proved below
under explicit almost-everywhere finiteness, not assumed by totalization. -/
def realCorrelationErrorL1 {d : ℕ} (ε : ℝ) (W : SectorDensityEvolution d)
    (s : ℕ) (t : ℝ≥0) (f : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z : Boltzmann.Configuration d s,
    ENNReal.ofReal |(rescaledCorrelation ε W s t z).toReal -
      (boltzmannProductComparison ε s f z).toReal| ∂volume

/-- A finite-valued one-particle density gives a finite product comparison
at every configuration, including the zero-particle product. -/
theorem boltzmannProductComparison_ne_top_of_finite {d : ℕ}
    (ε : ℝ) (s : ℕ) (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (hfinite : ∀ z, f z ≠ ⊤) (z : Boltzmann.Configuration d s) :
    boltzmannProductComparison ε s f z ≠ ⊤ := by
  classical
  apply ENNReal.mul_ne_top
  · exact ENNReal.prod_ne_top (fun i _ => hfinite (z i))
  · unfold nonoverlapIndicator
    split <;> simp

/-- The comparison's real value is exactly the product of the real values
times the same non-overlap indicator. No normalization is changed. -/
theorem boltzmannProductComparison_toReal {d : ℕ}
    (ε : ℝ) (s : ℕ) (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (z : Boltzmann.Configuration d s) :
    (boltzmannProductComparison ε s f z).toReal =
      (∏ i, (f (z i)).toReal) * (nonoverlapIndicator d s ε z).toReal := by
  simp only [boltzmannProductComparison, productDensity,
    ENNReal.toReal_mul, ENNReal.toReal_prod]

/-- Equation (1.18) with its finite-density interpretation made explicit.
In particular neither an infinite integral nor two infinite density values
can certify this bound. The final numerical inequality is in `ENNReal`. -/
def FiniteCorrelationErrorBound {d : ℕ} (ε : ℝ)
    (W : SectorDensityEvolution d) (s : ℕ) (t : ℝ≥0)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (bound : ℝ) : Prop :=
  (∀ᵐ z : Boltzmann.Configuration d s ∂volume,
    rescaledCorrelation ε W s t z ≠ ⊤) ∧
  (∀ᵐ z : Boltzmann.Configuration d s ∂volume,
    boltzmannProductComparison ε s f z ≠ ⊤) ∧
  correlationErrorL1 ε W s t f ≤ ENNReal.ofReal bound

/-- The representation bridge to the real absolute difference holds under
exactly the two displayed almost-everywhere finiteness conditions. -/
theorem correlationErrorL1_eq_realCorrelationErrorL1 {d : ℕ}
    (ε : ℝ) (W : SectorDensityEvolution d) (s : ℕ) (t : ℝ≥0)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (hcorrelation : ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
      rescaledCorrelation ε W s t z ≠ ⊤)
    (hcomparison : ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
      boltzmannProductComparison ε s f z ≠ ⊤) :
    correlationErrorL1 ε W s t f = realCorrelationErrorL1 ε W s t f := by
  apply lintegral_congr_ae
  filter_upwards [hcorrelation, hcomparison] with z hzcor hzcomp
  exact absoluteDifference_eq_ofReal_abs hzcor hzcomp

/-- A guarded finite numerical bound forces the error integral to be finite. -/
theorem FiniteCorrelationErrorBound.error_ne_top {d : ℕ} {ε : ℝ}
    {W : SectorDensityEvolution d} {s : ℕ} {t : ℝ≥0}
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} {bound : ℝ}
    (h : FiniteCorrelationErrorBound ε W s t f bound) :
    correlationErrorL1 ε W s t f ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.2.2

/-- Passing to a real-valued error is sound only after the extended bound
has been established; it is never used to hide an infinite integral. -/
theorem FiniteCorrelationErrorBound.toReal_le {d : ℕ} {ε : ℝ}
    {W : SectorDensityEvolution d} {s : ℕ} {t : ℝ≥0}
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} {bound : ℝ}
    (h : FiniteCorrelationErrorBound ε W s t f bound) (hbound : 0 ≤ bound) :
    (correlationErrorL1 ε W s t f).toReal ≤ bound :=
  ENNReal.toReal_le_of_le_ofReal hbound h.2.2

/-- With finite density representatives, the guarded formulation is exactly
the literal real `L1` inequality, rather than merely a one-way estimate. -/
theorem finiteCorrelationErrorBound_iff_realCorrelationErrorL1_le {d : ℕ}
    (ε : ℝ) (W : SectorDensityEvolution d) (s : ℕ) (t : ℝ≥0)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (bound : ℝ)
    (hcorrelation : ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
      rescaledCorrelation ε W s t z ≠ ⊤)
    (hcomparison : ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
      boltzmannProductComparison ε s f z ≠ ⊤) :
    FiniteCorrelationErrorBound ε W s t f bound ↔
      realCorrelationErrorL1 ε W s t f ≤ ENNReal.ofReal bound := by
  rw [FiniteCorrelationErrorBound,
    correlationErrorL1_eq_realCorrelationErrorL1 ε W s t f hcorrelation hcomparison]
  simp only [hcorrelation, hcomparison, true_and]

end

end Boltzmann.Statistical
