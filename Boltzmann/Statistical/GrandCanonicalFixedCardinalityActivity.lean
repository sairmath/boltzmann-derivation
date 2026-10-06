module

public import Boltzmann.Statistical.GrandCanonicalActivitySplit
public import Boltzmann.Statistical.GrandCanonicalFixedCardinality

/-!
# Fixed-cardinality activity and partition-function cancellation

The first equality in equation (5.82) on printed page 56 combines three
scalar steps after inserting (5.81) into (5.79): the binomial--factorial
coefficient at fixed cardinality `m`, the split of

`epsilon^(-(d - 1) * n) * epsilon^((d - 1/2) * m)`,

and cancellation of the remaining grand-canonical sector sum against the
partition function `Z`.  This module composes the two previously frozen
scalar bridges after writing `n = m + N`.  It keeps the exact nonoverlap-set
integral over configurations of size `N` and concludes

`inverseFactorial m * ENNReal.ofReal (epsilon^(m/2))`.

The hypotheses fix `d`, positive `epsilon`, a normalized one-particle density
`f₀`, and `m`.  The algebraic dimension premise is `1 <= d`; the paper's
`2 <= d` assumption supplies it.  The theorem includes `m = 0` and the
`N = 0`, hence `n = m`, boundary term.  It uses the existing equation-(1.8)
sector normalization and proves no new property of that integral or of `Z`.

This is only the fixed-cardinality scalar composition occurring inside
(5.82).  It does not prove the local-mass estimate in (5.81), construct its
factor or a cardinality majorant, connect the equation-(5.80) candidate to an
equation-(5.79) integrand, or justify a sum--integral exchange.  It does not
identify `f_A(0)` with `f₀`, construct `H1` or its cutoff, sum over `m`, or
transport the independent real factorial-tail estimate to `ENNReal`.  It
supplies no forest, cumulant, Proposition-5.18, or zero-time estimate and is
not a proof of equation (5.82) as a whole.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- The fixed-`m` expanded sector series in the first equality of (5.82)
reduces exactly to `1 / m!` times the remaining real half-power. -/
theorem fixedCard_partitionFunction_activitySplit_cancellation
    {d : ℕ} {epsilon : ℝ} (hd : 1 ≤ d) (hepsilon : 0 < epsilon)
    (f₀ : OneParticleProbabilityDensity d) (m : ℕ) :
    (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
        (∑' N : ℕ,
          inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
            (boltzmannGradActivity d epsilon ^ (m + N) *
              ENNReal.ofReal
                  (Real.rpow epsilon ((d : ℝ) - (1 / 2 : ℝ))) ^ m *
              ∫⁻ z : Boltzmann.Configuration d N in
                  Boltzmann.nonoverlapSet d N epsilon,
                productDensity f₀ z ∂volume)) =
      inverseFactorial m *
        ENNReal.ofReal (Real.rpow epsilon ((m : ℝ) / 2)) := by
  have hsummand : ∀ N : ℕ,
      inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
            (boltzmannGradActivity d epsilon ^ (m + N) *
              ENNReal.ofReal
                  (Real.rpow epsilon ((d : ℝ) - (1 / 2 : ℝ))) ^ m *
              ∫⁻ z : Boltzmann.Configuration d N in
                  Boltzmann.nonoverlapSet d N epsilon,
                productDensity f₀ z ∂volume) =
        ENNReal.ofReal (Real.rpow epsilon ((m : ℝ) / 2)) *
          (inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
            (boltzmannGradActivity d epsilon ^ N *
              ∫⁻ z : Boltzmann.Configuration d N in
                  Boltzmann.nonoverlapSet d N epsilon,
                productDensity f₀ z ∂volume)) := by
    intro N
    rw [boltzmannGradActivity_pow_mul_correctedLocalFactor_pow
      hd (Nat.le_add_right m N) hepsilon]
    simp only [Nat.add_sub_cancel_left]
    ac_rfl
  simp_rw [hsummand]
  rw [ENNReal.tsum_mul_left]
  calc
    (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
        (ENNReal.ofReal (Real.rpow epsilon ((m : ℝ) / 2)) *
          ∑' N : ℕ,
            inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
              (boltzmannGradActivity d epsilon ^ N *
                ∫⁻ z : Boltzmann.Configuration d N in
                    Boltzmann.nonoverlapSet d N epsilon,
                  productDensity f₀ z ∂volume)) =
        ENNReal.ofReal (Real.rpow epsilon ((m : ℝ) / 2)) *
          ((grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
            ∑' N : ℕ,
              inverseFactorial (m + N) * ((m + N).choose m : ℝ≥0∞) *
                (boltzmannGradActivity d epsilon ^ N *
                  ∫⁻ z : Boltzmann.Configuration d N in
                      Boltzmann.nonoverlapSet d N epsilon,
                    productDensity f₀ z ∂volume)) := by
      ac_rfl
    _ = ENNReal.ofReal (Real.rpow epsilon ((m : ℝ) / 2)) *
        inverseFactorial m := by
      rw [fixedCard_partitionFunction_cancellation hepsilon f₀ m]
    _ = inverseFactorial m *
        ENNReal.ofReal (Real.rpow epsilon ((m : ℝ) / 2)) := by
      rw [mul_comm]

end

end Boltzmann.Statistical
