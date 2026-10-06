module

public import Boltzmann.Estimates.Proposition518Equation580Packing

/-!
# Nonzero-support boundaries for equation (5.80)

The notation fixed immediately before Proposition 5.18, in equation (5.73),
uses the two non-strict conditions

```text
1_{A not~ B}:  distance >= epsilon,
1_{p ~ B}:     there exists q in B with distance <= epsilon.
```

Equation (5.79) retains the external factor `1_{H1 not~ H1}` and places the
product `prod_{p in H1} 1_{p ~ [s+1:s+n]}` inside the tail integral.  The
packing argument preceding (5.80) is consumed on the simultaneous nonzero
support of those factors: the first factor separates the retained centers,
and the second covers every retained center by a tail neighbor.

This module gives representation-independent `0`/`1` boundaries for exactly
those two support propositions and passes them to the packing theorem.  The
finite types `P` and `Q` are intended to be connected by future explicit
equivalences to the subtype of `H1` and the interval `[s+1:s+n]`.  Those
page-level carriers and equivalences are not yet present in the library, so
the definitions below are candidate source boundaries, not asserted
equalities with an already tracked equation-(5.79) object.

The molecule `initialLinkFactor` is intentionally not used as the coverage
product.  Its far branch is the positive weight `epsilon^upsilon`, so for
positive `epsilon` its nonzero support cannot imply tail coverage.

The bare indicator inequality (5.80) is not asserted without the external
support condition: in (5.79), a zero external factor already makes the full
term vanish.  This module also does not assemble that pointwise zero/nonzero
case split, reindex the sum over `K`, or prove Proposition 5.18.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- Candidate `0`/`1` boundary for the restricted external factor
`1_{H1 not~ H1}` in (5.79).  It preserves the printed `distance >= epsilon`
boundary convention. -/
noncomputable def retainedPairwiseNonoverlapIndicator
    {d : ℕ} {P : Type*} [Fintype P]
    (retained : P → Boltzmann.Position d) (epsilon : ℝ) : ℝ≥0∞ := by
  classical
  exact if ∀ p q, p ≠ q →
    epsilon ≤ dist (retained p) (retained q) then 1 else 0

/-- Candidate finite product for
`prod_{p in H1} 1_{p ~ [s+1:s+n]}` in (5.79)--(5.80).  Each factor preserves
the printed `distance <= epsilon` boundary convention. -/
noncomputable def retainedTailCoverageIndicator
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) (epsilon : ℝ) : ℝ≥0∞ := by
  classical
  exact ∏ p, if ∃ q, dist (retained p) (tail q) ≤ epsilon then 1 else 0

/-- The restricted retained-particle boundary is nonzero exactly on the
pairwise-separated support consumed by the packing argument. -/
theorem retainedPairwiseNonoverlapIndicator_ne_zero_iff
    {d : ℕ} {P : Type*} [Fintype P]
    (retained : P → Boltzmann.Position d) (epsilon : ℝ) :
    retainedPairwiseNonoverlapIndicator retained epsilon ≠ 0 ↔
      ∀ p q, p ≠ q → epsilon ≤ dist (retained p) (retained q) := by
  classical
  simp [retainedPairwiseNonoverlapIndicator]

/-- Nonzero support of the candidate printed product is exactly tail coverage
of every retained label. -/
theorem retainedTailCoverageIndicator_ne_zero_iff
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) (epsilon : ℝ) :
    retainedTailCoverageIndicator retained tail epsilon ≠ 0 ↔
      ∀ p, ∃ q, dist (retained p) (tail q) ≤ epsilon := by
  classical
  simp [retainedTailCoverageIndicator, Finset.prod_ne_zero_iff]

/-- The two candidate nonzero-support boundaries discharge the explicit
separation and coverage hypotheses of the equation-(5.80) packing theorem. -/
theorem three_mul_initialLinkUpsilon_mul_retained_card_le_neighborSet_card_of_support
    {d : ℕ} (hd : 0 < d) {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) {epsilon : ℝ}
    (hepsilon : 0 < epsilon)
    (hnonoverlap : retainedPairwiseNonoverlapIndicator retained epsilon ≠ 0)
    (hcoverage : retainedTailCoverageIndicator retained tail epsilon ≠ 0) :
    3 * Boltzmann.Molecule.initialLinkUpsilon d * Fintype.card P ≤
      (retainedTailNeighborSet retained tail epsilon).card := by
  apply three_mul_initialLinkUpsilon_mul_retained_card_le_neighborSet_card
    hd retained tail hepsilon
  · exact (retainedPairwiseNonoverlapIndicator_ne_zero_iff
      retained epsilon).mp hnonoverlap
  · exact (retainedTailCoverageIndicator_ne_zero_iff
      retained tail epsilon).mp hcoverage

end

end Boltzmann.Estimates
