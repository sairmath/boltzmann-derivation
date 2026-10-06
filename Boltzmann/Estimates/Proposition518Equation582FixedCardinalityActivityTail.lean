module

public import Boltzmann.Estimates.Proposition518Equation582FactorialTailENNReal
public import Boltzmann.Statistical.GrandCanonicalFixedCardinalityActivity

/-!
# Fixed-cardinality activity series and the equation-(5.82) factorial tail

The first equality in equation (5.82) on printed page 56 sums the
fixed-cardinality scalar expression over natural `m` satisfying the literal
real cutoff

`3 * initialLinkUpsilon d * k <= m`.

This module keeps that cutoff as the exact subtype used by
`equation582FactorialTailENNReal`.  At each `m`, its left side is the complete
expanded fixed-cardinality series after writing `n = m + N`: it retains the
inverse partition function, inverse factorial, binomial coefficient,
Boltzmann--Grad activity, corrected local factor, and the integral of
`productDensity f₀` over the same `N`-particle nonoverlap set.  The previously
proved fixed-cardinality activity cancellation rewrites each term to

`inverseFactorial m * ENNReal.ofReal (epsilon^(m/2))`,

so the outer sum is exactly the frozen ENNReal factorial tail.

The parameters are `d`, the abstract cutoff cardinality `k`, positive
`epsilon`, and a normalized one-particle density `f₀`.  The algebraic premise
is `1 <= d`; the paper's `2 <= d` assumption supplies it.  No `1 <= k`,
smallness threshold, or summability premise is needed.  In particular, the
identity retains the complete `k = 0` tail and its empty-carrier remainder.
The proof uses only termwise equality and does not interchange the outer `m`
sum with the inner `N` sum or with an integral.

This is an exact representation of the displayed expanded scalar series, not
a construction of that series from the preceding analytic argument.  It does
not connect equations (5.79)--(5.80) to the left side, prove the local-mass
estimate in (5.81), construct `H1`, identify `k = |H1|`, establish the cutoff,
or identify `f_A(0)` with `f₀`.  It proves no factorial-tail decay or
empty-remainder absorption and supplies no forest, cumulant, Proposition-5.18,
or zero-time estimate.  Thus it is not a proof of equation (5.82) as a whole.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- Summing the exact fixed-cardinality activity cancellation over the
literal equation-(5.82) cutoff gives the frozen ENNReal factorial tail. -/
theorem equation582FixedCardinalityActivityTail_eq_factorialTailENNReal
    (d k : ℕ) (epsilon : ℝ) (hd : 1 ≤ d) (hepsilon : 0 < epsilon)
    (f₀ : OneParticleProbabilityDensity d) :
    (∑' m : {m : ℕ //
        3 * Boltzmann.Molecule.initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)},
      (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
        (∑' N : ℕ,
          inverseFactorial (m.1 + N) * ((m.1 + N).choose m.1 : ℝ≥0∞) *
            (boltzmannGradActivity d epsilon ^ (m.1 + N) *
              ENNReal.ofReal
                  (Real.rpow epsilon ((d : ℝ) - (1 / 2 : ℝ))) ^ m.1 *
              ∫⁻ z : Boltzmann.Configuration d N in
                  Boltzmann.nonoverlapSet d N epsilon,
                productDensity f₀ z ∂volume))) =
      equation582FactorialTailENNReal d k epsilon := by
  unfold equation582FactorialTailENNReal
  apply tsum_congr
  intro m
  exact fixedCard_partitionFunction_activitySplit_cancellation
    hd hepsilon f₀ m.1

end

end Boltzmann.Estimates
