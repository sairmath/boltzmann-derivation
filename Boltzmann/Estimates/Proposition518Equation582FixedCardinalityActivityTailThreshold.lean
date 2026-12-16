module

public import Boltzmann.Estimates.Proposition518Equation582FixedCardinalityActivityTail

/-!
# Nonempty threshold for the expanded equation-(5.82) activity tail

The fixed-cardinality activity-tail representation identifies the complete
expanded scalar series on the left side of the first equality in printed
equation (5.82) with `equation582FactorialTailENNReal`.  The corrected
nonempty estimate for that tail can therefore be transported without
changing its cutoff, exponent, or quantifier dependencies.

After fixing `d` and the algebraic premise `1 <= d`, this module supplies one
positive `epsilon₀`.  Every later positive `epsilon <= epsilon₀`, every later
natural `k >= 1`, and every still later normalized one-particle density `f₀`
satisfy the exact bound

`expanded series <=
  ENNReal.ofReal (epsilon^(initialLinkUpsilon d * k))`.

Thus the threshold is uniform over the later cutoff cardinality and density.
The paper's `2 <= d` assumption supplies the weaker dimension premise.  No
extra dimension factor is inserted in the exponent.

This is only the corrected nonempty scalar-tail consequence.  It does not
treat `k = 0`, where the literal factorial tail has the separately frozen
empty-carrier obstruction, and it does not absorb that remainder.  It does
not construct `H1`, prove `k = |H1|` or the cutoff, identify `f_A(0)` with
`f₀`, or derive the expanded series from equations (5.79)--(5.81).  It proves
no sum--integral interchange, local-mass estimate, forest, cumulant,
Proposition-5.18, zero-time estimate, or common paper smallness threshold.
Consequently it is not a proof of equation (5.82) as a whole.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- A positive scalar threshold bounds the expanded equation-(5.82) series
uniformly over every later nonempty cutoff cardinality and density. -/
theorem exists_pos_equation582FixedCardinalityActivityTail_le_of_nonempty
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
      ∀ {epsilon : ℝ}, 0 < epsilon → epsilon ≤ epsilon₀ →
        ∀ {k : ℕ}, 1 ≤ k →
          ∀ f₀ : OneParticleProbabilityDensity d,
            (∑' m : {m : ℕ //
                3 * Boltzmann.Molecule.initialLinkUpsilon d * (k : ℝ) ≤
                  (m : ℝ)},
              (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
                (∑' N : ℕ,
                  inverseFactorial (m.1 + N) *
                      ((m.1 + N).choose m.1 : ℝ≥0∞) *
                    (boltzmannGradActivity d epsilon ^ (m.1 + N) *
                      ENNReal.ofReal
                          (Real.rpow epsilon
                            ((d : ℝ) - (1 / 2 : ℝ))) ^ m.1 *
                      ∫⁻ z : Boltzmann.Configuration d N in
                          Boltzmann.nonoverlapSet d N epsilon,
                        productDensity f₀ z ∂volume))) ≤
              ENNReal.ofReal
                (epsilon ^
                  (Boltzmann.Molecule.initialLinkUpsilon d * (k : ℝ))) := by
  obtain ⟨epsilon₀, hepsilon₀, htail⟩ :=
    exists_pos_equation582FactorialTailENNReal_le_of_nonempty d
  refine ⟨epsilon₀, hepsilon₀, ?_⟩
  intro epsilon hepsilon hepsilonThreshold k hk f₀
  rw [equation582FixedCardinalityActivityTail_eq_factorialTailENNReal
    d k epsilon hd hepsilon f₀]
  exact htail hepsilon hepsilonThreshold hk

end

end Boltzmann.Estimates
