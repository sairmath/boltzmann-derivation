module

public import Boltzmann.Statistical.Correlation

/-!
# The equation-(1.18) correlation error

The Theorem 1 candidate carries its error as an abstract nonnegative real,
required only to be nonnegative, so nothing in it refers to the hard sphere
system.  This file defines the error concretely, from ingredients the library
already has.

Equation (1.18) compares the rescaled `s`-particle correlation function with the
product of the Boltzmann solution over the `s` particles, cut down to the
non-overlap domain, in `L¹`.  All three ingredients are present:
`rescaledCorrelation` is equation (1.11) verbatim, `productDensity` is the
product over particles, and `nonoverlapIndicator` is the indicator of `D_s^ε`.

What is still abstract here is the one-particle density itself.  This file takes
it as a plain argument and says nothing about the Boltzmann equation, which the
library does not yet have.  So this defines the left-hand side of (1.18); it
proves no bound, and asserts nothing about the value.

Convention on infinities, stated because it is a real choice.  Both sides are
`ℝ≥0∞`-valued, so the integrand is written with truncated subtraction as
`(a - b) + (b - a)`.  Where both values are finite this is the absolute
difference, which is what `L¹` means in (1.18), and that identification is
proved below.  Where a value is infinite it is not: two infinite values give
`0`, not an undefined quantity.  Any downstream use must therefore carry
finiteness, and this file does not supply it.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- The comparison density of equation (1.18): the product of a one-particle
density over the `s` particles, restricted to the non-overlap domain. -/
def boltzmannProductComparison {d : ℕ} (ε : ℝ) (s : ℕ)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) : ConfigurationDensity d s :=
  fun z => productDensity f z * nonoverlapIndicator d s ε z

/-- The symmetric truncated difference used as the `L¹` integrand. -/
def absoluteDifference (a b : ℝ≥0∞) : ℝ≥0∞ := (a - b) + (b - a)

/-- On finite values the symmetric truncated difference is the absolute
difference of the real values, which is the quantity `L¹` refers to. -/
theorem absoluteDifference_eq_ofReal_abs {a b : ℝ≥0∞} (ha : a ≠ ⊤)
    (hb : b ≠ ⊤) :
    absoluteDifference a b = ENNReal.ofReal |a.toReal - b.toReal| := by
  unfold absoluteDifference
  rcases le_total a b with hab | hab
  · have real_le : a.toReal ≤ b.toReal := (ENNReal.toReal_le_toReal ha hb).2 hab
    have : |a.toReal - b.toReal| = b.toReal - a.toReal := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [tsub_eq_zero_of_le hab, zero_add, this,
      ← ENNReal.toReal_sub_of_le hab hb, ENNReal.ofReal_toReal
        (by simpa using (tsub_le_self.trans_lt (lt_top_iff_ne_top.2 hb)).ne)]
  · have real_le : b.toReal ≤ a.toReal := (ENNReal.toReal_le_toReal hb ha).2 hab
    rw [tsub_eq_zero_of_le hab, add_zero,
      abs_of_nonneg (by linarith),
      ← ENNReal.toReal_sub_of_le hab ha, ENNReal.ofReal_toReal
        (by simpa using (tsub_le_self.trans_lt (lt_top_iff_ne_top.2 ha)).ne)]

/-- The left-hand side of equation (1.18): the `L¹` distance between the
rescaled `s`-particle correlation function and the product comparison density.

This is a definition of the error, not a bound on it. -/
def correlationErrorL1 {d : ℕ} (ε : ℝ) (W : SectorDensityEvolution d) (s : ℕ)
    (t : ℝ≥0) (f : Boltzmann.PhasePoint d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z : Boltzmann.Configuration d s,
    absoluteDifference (rescaledCorrelation ε W s t z)
      (boltzmannProductComparison ε s f z) ∂volume

/-- The error vanishes exactly when the two densities agree almost
everywhere. -/
theorem correlationErrorL1_eq_zero_iff {d : ℕ} (ε : ℝ)
    (W : SectorDensityEvolution d) (s : ℕ) (t : ℝ≥0)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (measurable : Measurable fun z : Boltzmann.Configuration d s ↦
      absoluteDifference (rescaledCorrelation ε W s t z)
        (boltzmannProductComparison ε s f z)) :
    correlationErrorL1 ε W s t f = 0 ↔
      ∀ᵐ z : Boltzmann.Configuration d s ∂volume,
        rescaledCorrelation ε W s t z =
          boltzmannProductComparison ε s f z := by
  unfold correlationErrorL1
  rw [lintegral_eq_zero_iff measurable]
  constructor
  · intro vanishing
    filter_upwards [vanishing] with z hz
    have first : rescaledCorrelation ε W s t z -
        boltzmannProductComparison ε s f z = 0 :=
      by simpa [absoluteDifference] using
        (add_eq_zero.1 (by simpa [absoluteDifference] using hz)).1
    have second : boltzmannProductComparison ε s f z -
        rescaledCorrelation ε W s t z = 0 :=
      by simpa [absoluteDifference] using
        (add_eq_zero.1 (by simpa [absoluteDifference] using hz)).2
    exact le_antisymm (tsub_eq_zero_iff_le.1 first)
      (tsub_eq_zero_iff_le.1 second)
  · intro agree
    filter_upwards [agree] with z hz
    simp [absoluteDifference, hz]

end

end Boltzmann.Statistical
