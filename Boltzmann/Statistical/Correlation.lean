module

public import Boltzmann.Statistical.GrandCanonical

/-!
# Grand-canonical correlation functions

This file encodes equation (1.11).  The correlation is a factorial
grand-canonical correlation: it sums over every number `n` of integrated
particles with coefficient `1/n!`, then applies the rescaling
`ε^((d-1)s)`.  It is not a fixed-`N` marginal.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- A time-dependent family of ambient sector densities, indexed by particle
number. -/
abbrev SectorDensityEvolution (d : ℕ) :=
  ∀ N : ℕ, ℝ≥0 → ConfigurationDensity d N

/-- The positive correlation rescaling `ε^((d-1)s)` in equation (1.11). -/
def correlationRescaling (d : ℕ) (ε : ℝ) (s : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ε ^ ((d - 1) * s)

/-- Integrate the last `n` particle variables of an `(s+n)`-particle sector
density while holding the first `s` variables fixed. -/
def correlationTailIntegral {d s : ℕ} (W : SectorDensityEvolution d)
    (t : ℝ≥0) (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ zTail : Boltzmann.Configuration d n,
    W (s + n) t (appendConfiguration z zTail) ∂volume

/-- The exact `n`th factorial summand in equation (1.11). -/
def correlationSummand {d s : ℕ} (W : SectorDensityEvolution d)
    (t : ℝ≥0) (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ≥0∞ :=
  inverseFactorial n * correlationTailIntegral W t z n

/-- The rescaled `s`-particle grand-canonical correlation function in
equation (1.11). No `s!`, binomial coefficient, or additional normalization
factor occurs. -/
def rescaledCorrelation {d : ℕ} (ε : ℝ) (W : SectorDensityEvolution d)
    (s : ℕ) (t : ℝ≥0) : ConfigurationDensity d s :=
  fun z => correlationRescaling d ε s *
    ∑' n : ℕ, correlationSummand W t z n

/-- Pointwise expansion of equation (1.11). -/
theorem rescaledCorrelation_eq {d : ℕ} (ε : ℝ)
    (W : SectorDensityEvolution d) (s : ℕ) (t : ℝ≥0)
    (z : Boltzmann.Configuration d s) :
    rescaledCorrelation ε W s t z =
      ENNReal.ofReal ε ^ ((d - 1) * s) *
        ∑' n : ℕ, inverseFactorial n *
          ∫⁻ zTail : Boltzmann.Configuration d n,
            W (s + n) t (appendConfiguration z zTail) ∂volume := by
  rfl

/-- The `n = 0` factorial coefficient is one. -/
@[simp]
theorem correlationSummand_zero_coefficient {d s : ℕ}
    (W : SectorDensityEvolution d) (t : ℝ≥0)
    (z : Boltzmann.Configuration d s) :
    correlationSummand W t z 0 = correlationTailIntegral W t z 0 := by
  simp [correlationSummand]

end

end Boltzmann.Statistical
