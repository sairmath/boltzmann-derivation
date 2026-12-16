module

public import Boltzmann.Statistical.GrandCanonicalNonoverlapRepresentation

/-!
# Fixed-cardinality grand-canonical scalar cancellation

This module isolates the scalar factorial and partition-function cancellation
that occurs in the fixed-cardinality regrouping behind the series on printed
page 56, equation (5.82).  For `m ≤ n`, it proves the `ℝ≥0∞` identity

`1 / n! * choose n m = (1 / m!) * (1 / (n - m)!)`.

After the change of variables `n = m + N`, the second theorem applies this
identity term by term to the explicit grand-canonical sector series.  It then
uses the existing nonoverlap-sector representation of the partition function
from (1.8) to cancel its inverse, leaving exactly `1 / m!`.  The only new use
of a configuration integral is the displayed sector term already identified
by `partitionSectorTerm_eq_activity_mul_lintegral_nonoverlapSet`.

These are scalar representation results only.  In particular, this module
does not connect the cardinality regrouping in (5.80) to an integrand, prove a
sum--integral interchange or a new measurability statement, prove the local
mass estimate printed as (5.81), split activity exponents, or transport the
real factorial-tail estimates occurring in (5.82) to `ℝ≥0∞`.  It also does
not choose `H₁`, establish its cardinality or cutoff, identify `f_A(0)` with
`f₀`, prove any forest or cumulant expansion, prove Proposition 5.18, or
derive the zero-time correlation rate.  Thus it is not a proof of printed
equation (5.82) as a whole.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- The inverse-factorial form of the standard binomial-factorial identity. -/
theorem inverseFactorial_mul_choose
    {n m : ℕ} (hmn : m ≤ n) :
    inverseFactorial n * (n.choose m : ℝ≥0∞) =
      inverseFactorial m * inverseFactorial (n - m) := by
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero n))
      (ENNReal.natCast_ne_top _))
    (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero m))
      (ENNReal.inv_ne_top.mpr
        (by exact_mod_cast Nat.factorial_ne_zero (n - m))))).mp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv]
  simp only [inv_eq_one_div]
  have hmFactorial : (m.factorial : ℝ) ≠ 0 := by positivity
  have hnmFactorial : ((n - m).factorial : ℝ) ≠ 0 := by positivity
  have hnFactorial : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn

/--
At fixed retained cardinality `m`, the binomially weighted explicit sector
series cancels the grand-canonical partition function and leaves `1 / m!`.
-/
theorem fixedCard_partitionFunction_cancellation
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f₀ : OneParticleProbabilityDensity d) (m : ℕ) :
    (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
        (∑' N : ℕ,
          inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
            (boltzmannGradActivity d epsilon ^ N *
              ∫⁻ z : Boltzmann.Configuration d N in
                  Boltzmann.nonoverlapSet d N epsilon,
                productDensity f₀ z ∂volume)) =
      inverseFactorial m := by
  have hsummand : ∀ N : ℕ,
      inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
            (boltzmannGradActivity d epsilon ^ N *
              ∫⁻ z : Boltzmann.Configuration d N in
                  Boltzmann.nonoverlapSet d N epsilon,
                productDensity f₀ z ∂volume) =
        inverseFactorial m * partitionSectorTerm d epsilon f₀ N := by
    intro N
    rw [inverseFactorial_mul_choose (Nat.le_add_right m N)]
    simp only [Nat.add_sub_cancel_left]
    rw [partitionSectorTerm_eq_activity_mul_lintegral_nonoverlapSet
      d hepsilon f₀ N]
    ac_rfl
  simp_rw [hsummand]
  rw [ENNReal.tsum_mul_left]
  calc
    (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
        (inverseFactorial m * ∑' N : ℕ, partitionSectorTerm d epsilon f₀ N) =
        inverseFactorial m *
          ((grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
            ∑' N : ℕ, partitionSectorTerm d epsilon f₀ N) := by
      ac_rfl
    _ = inverseFactorial m := by
      rw [inv_mul_tsum_partitionSectorTerm_eq_one hepsilon f₀, mul_one]

end

end Boltzmann.Statistical
