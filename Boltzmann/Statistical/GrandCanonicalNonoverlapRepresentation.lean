module

public import Boltzmann.Statistical.GrandCanonical

/-!
# Non-overlap-domain representation of grand-canonical sector terms

Equation (1.8) writes each partition-sector integral directly over the
hard-sphere domain `D_N^epsilon`.  `GrandCanonical` implements the same
quantity on the ambient configuration space by multiplying by the
non-overlap indicator.  The first two theorems below are the explicit
equivalence bridge between those representations.

The final theorem isolates the exact partition-function cancellation used
after the change of variable `N = n - m` in equation (5.82).  These are only
representation and normalization facts.  They do not construct the initial
cumulants, prove Proposition 5.18, transport the zero-time sector identity
through the correlation series, or establish any zero-time correlation
bound.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- The ambient-indicator definition of one equation-(1.8) sector term is
exactly the corresponding integral over `D_N^epsilon`. -/
theorem partitionSectorTerm_eq_lintegral_nonoverlapSet
    (d : ℕ) (epsilon : ℝ)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) (N : ℕ) :
    partitionSectorTerm d epsilon f₀ N =
      inverseFactorial N *
        ∫⁻ z : Boltzmann.Configuration d N in
            Boltzmann.nonoverlapSet d N epsilon,
          boltzmannGradActivity d epsilon ^ N * productDensity f₀ z ∂volume := by
  unfold partitionSectorTerm unnormalizedInitialSectorDensity
  congr 1
  rw [← lintegral_indicator
    (Boltzmann.measurableSet_nonoverlapSet d N epsilon)]
  apply lintegral_congr
  intro z
  by_cases hz : Boltzmann.Nonoverlap epsilon z
  · simp [nonoverlapIndicator, Boltzmann.nonoverlapSet, hz]
  · simp [nonoverlapIndicator, Boltzmann.nonoverlapSet, hz]

/-- For positive diameter, the Boltzmann--Grad activity can be pulled outside
the paper-domain integral, giving the literal coefficient placement in
equation (1.8). -/
theorem partitionSectorTerm_eq_activity_mul_lintegral_nonoverlapSet
    (d : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞) (N : ℕ) :
    partitionSectorTerm d epsilon f₀ N =
      inverseFactorial N * boltzmannGradActivity d epsilon ^ N *
        ∫⁻ z : Boltzmann.Configuration d N in
            Boltzmann.nonoverlapSet d N epsilon,
          productDensity f₀ z ∂volume := by
  rw [partitionSectorTerm_eq_lintegral_nonoverlapSet]
  rw [lintegral_const_mul'
    (boltzmannGradActivity d epsilon ^ N) _
    (ENNReal.pow_ne_top (boltzmannGradActivity_ne_top d hepsilon))]
  rw [mul_assoc]

/-- The inverse partition function cancels the complete sector sum exactly,
which is the normalization step used in equation (5.82) after reindexing by
`N = n - m`. -/
theorem inv_mul_tsum_partitionSectorTerm_eq_one
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f₀ : OneParticleProbabilityDensity d) :
    (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
        (∑' N : ℕ, partitionSectorTerm d epsilon f₀ N) = 1 := by
  rw [tsum_partitionSectorTerm]
  exact ENNReal.inv_mul_cancel
    (grandCanonicalPartitionFunction_ne_zero d epsilon f₀)
    (grandCanonicalPartitionFunction_ne_top d hepsilon f₀)

end

end Boltzmann.Statistical
