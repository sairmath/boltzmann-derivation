module

public import Boltzmann.Molecule.InitialLinkFactor

/-!
# Scalar lower bound for the printed initial-link relation

Equation (5.72), referring back to equation (3.9), assigns either `1` or
`epsilon ^ upsilon` to one initial link.  Its two non-strict cases overlap at
equality.  `InitialLinkFactor` preserves that source ambiguity as a relation;
the theorem below proves the lower bound used in the last line of equation
(5.82) uniformly for every value admitted by that relation.

This scalar fact neither chooses an equality-boundary convention nor supplies
a forest carrier.  It does not prove the forest majorant, the initial cumulant
expansion of Proposition 5.18, or a zero-time correlation estimate.
-/

@[expose] public section

namespace Boltzmann.Molecule

/-- Under the paper regime `0 <= epsilon <= 1`, every value admitted by the
two printed branches in equation (5.72) is at least
`epsilon ^ upsilon`. -/
theorem initialLinkFarFactor_le_of_printed_relation
    {d : ℕ} {epsilon separation value : ℝ}
    (hepsilon : 0 ≤ epsilon) (hepsilonOne : epsilon ≤ 1)
    (hrelation :
      InitialLinkDistanceFactorRelation d epsilon separation value) :
    initialLinkFarFactor d epsilon ≤ value := by
  rcases hrelation with hnear | hfar
  · rw [hnear.2]
    exact Real.rpow_le_one hepsilon hepsilonOne
      (initialLinkUpsilon_pos d).le
  · rw [hfar.2]

end Boltzmann.Molecule
