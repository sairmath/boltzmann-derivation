module

public import Boltzmann.Estimates.OriginalBolUncoveredPositiveMass
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Historical unit-radius example: a real-valued positive-mass function invisible to the original Bol norm

Historical printed source, superseded by the author radius correction: arXiv:2408.07818v3, equation (1.15) and the L1 conversion
following (6.2), printed pages 6 and 62. The source norm includes the
absolute value of a real or complex function. Here the function is an
ACTUAL real-valued indicator of the same explicit position-hole times
velocity-ball carrier, not an ENNReal function treated as real-valued.

The pointwise converter identity is proved from the indicator definition.
It transfers the existing zero original Bol norm for every real beta and
the positive finite absolute mass. The real function is also genuinely
Bochner integrable; its ordinary integral and absolute integral equal the
positive real value of the same finite phase volume. No zero-by-default
nonintegrable integral, modified norm, or converter hypothesis is used.

This concerns only the explicitly named legacy unit-radius seminorm.
The corrected radius-sqrt(d) Bol norm covers every dimension.

This is a counterexample to mass detection by the printed Euclidean-ball
norm in dimensions at least five. It is not asserted to satisfy all other
source hypotheses, and no refutation of Theorem 1 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Kinetic
open scoped ENNReal

noncomputable section

/-- The literal REAL indicator of the already constructed phase hole. -/
def originalBolUncoveredRealDensity (d : ℕ) : Boltzmann.PhasePoint d → ℝ :=
  (originalBolUncoveredPhaseSet d).indicator (fun _ ↦ 1)

/-- Nonnegativity is pointwise and follows from the actual indicator. -/
theorem originalBolUncoveredRealDensity_nonneg
    (d : ℕ) (z : Boltzmann.PhasePoint d) :
    0 ≤ originalBolUncoveredRealDensity d z := by
  by_cases member : z ∈ originalBolUncoveredPhaseSet d
  · simp [originalBolUncoveredRealDensity, member]
  · simp [originalBolUncoveredRealDensity, member]

/-- The source's absolute value, followed by `ENNReal.ofReal`, is exactly
the existing nonnegative density at every phase point. -/
theorem ofReal_abs_originalBolUncoveredRealDensity
    (d : ℕ) (z : Boltzmann.PhasePoint d) :
    ENNReal.ofReal |originalBolUncoveredRealDensity d z| =
      originalBolUncoveredDensity d z := by
  by_cases member : z ∈ originalBolUncoveredPhaseSet d
  · simp [originalBolUncoveredRealDensity, originalBolUncoveredDensity, member]
  · simp [originalBolUncoveredRealDensity, originalBolUncoveredDensity, member]

/-- The real-valued function is measurable on the original phase carrier. -/
theorem measurable_originalBolUncoveredRealDensity (d : ℕ) :
    Measurable (originalBolUncoveredRealDensity d) :=
  measurable_const.indicator (measurableSet_originalBolUncoveredPhaseSet d)

/-- The original real-function Bol norm vanishes for every real beta in
dimension at least five, using the PROVED pointwise absolute-value bridge. -/
theorem bolNormReal_originalBolUncoveredRealDensity_eq_zero
    {d : ℕ} (hd : 5 ≤ d) (beta : ℝ) :
    legacyUnitBolNormReal beta (originalBolUncoveredRealDensity d) = 0 := by
  unfold legacyUnitBolNormReal
  simp_rw [ofReal_abs_originalBolUncoveredRealDensity]
  exact bolNorm_originalBolUncoveredDensity_eq_zero hd beta

/-- The actual absolute mass, expressed by the original Lebesgue integral
of `ENNReal.ofReal |f|`, is strictly positive and finite. -/
theorem lintegral_abs_originalBolUncoveredRealDensity_pos_lt_top (d : ℕ) :
    0 < (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal |originalBolUncoveredRealDensity d z| ∂volume) ∧
      (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal |originalBolUncoveredRealDensity d z| ∂volume) < ⊤ := by
  simp_rw [ofReal_abs_originalBolUncoveredRealDensity]
  exact lintegral_originalBolUncoveredDensity_pos_lt_top d

/-- Genuine Bochner integrability follows from the measurable finite
carrier and the actual real constant one on that carrier. -/
theorem integrable_originalBolUncoveredRealDensity (d : ℕ) :
    Integrable (originalBolUncoveredRealDensity d) volume := by
  have onCarrier : IntegrableOn (fun _ : Boltzmann.PhasePoint d ↦ (1 : ℝ))
      (originalBolUncoveredPhaseSet d) volume :=
    integrableOn_const (volume_originalBolUncoveredPhaseSet_pos_lt_top d).2.ne
  exact onCarrier.integrable_indicator (measurableSet_originalBolUncoveredPhaseSet d)

/-- The ordinary real integral is the exact real value of the SAME
ordinary phase volume, not an unspecified positive constant. -/
theorem integral_originalBolUncoveredRealDensity (d : ℕ) :
    (∫ z : Boltzmann.PhasePoint d, originalBolUncoveredRealDensity d z ∂volume) =
      (volume (originalBolUncoveredPhaseSet d)).toReal :=
  integral_indicator_one (measurableSet_originalBolUncoveredPhaseSet d)

/-- The ordinary absolute integral has the same exact value. -/
theorem integral_abs_originalBolUncoveredRealDensity (d : ℕ) :
    (∫ z : Boltzmann.PhasePoint d, |originalBolUncoveredRealDensity d z| ∂volume) =
      (volume (originalBolUncoveredPhaseSet d)).toReal := by
  have absolute : (fun z : Boltzmann.PhasePoint d ↦ |originalBolUncoveredRealDensity d z|) =
      originalBolUncoveredRealDensity d := by
    funext z
    exact abs_of_nonneg (originalBolUncoveredRealDensity_nonneg d z)
  rw [absolute]
  exact integral_originalBolUncoveredRealDensity d

/-- Ordinary mass is strictly positive because the displayed volume is
both positive and finite; neither condition is supplied as a premise. -/
theorem integral_originalBolUncoveredRealDensity_pos (d : ℕ) :
    0 < (∫ z : Boltzmann.PhasePoint d, originalBolUncoveredRealDensity d z ∂volume) := by
  rw [integral_originalBolUncoveredRealDensity]
  exact ENNReal.toReal_pos_iff.mpr (volume_originalBolUncoveredPhaseSet_pos_lt_top d)

/-- An ACTUAL real, nonnegative, integrable positive-mass counterexample
to original Bol-norm mass detection in every dimension at least five. -/
theorem exists_integrable_positive_mass_zero_bolNormReal
    {d : ℕ} (hd : 5 ≤ d) :
    ∃ f : Boltzmann.PhasePoint d → ℝ,
      (∀ z, 0 ≤ f z) ∧ Integrable f volume ∧
        0 < (∫ z, f z ∂volume) ∧ ∀ beta : ℝ, legacyUnitBolNormReal beta f = 0 := by
  refine ⟨originalBolUncoveredRealDensity d,
    originalBolUncoveredRealDensity_nonneg d,
    integrable_originalBolUncoveredRealDensity d,
    integral_originalBolUncoveredRealDensity_pos d, ?_⟩
  exact bolNormReal_originalBolUncoveredRealDensity_eq_zero hd

end

end Boltzmann.Estimates
