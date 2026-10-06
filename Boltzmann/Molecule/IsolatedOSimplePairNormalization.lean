module

public import Boltzmann.Molecule.IsolatedOSimplePairOrientation

/-!
# The printed normalization survives the simple-pair convention

Remark 7.7, Definition 7.3(4), and the conventions used in Proposition 8.14.
The actual star-carrier equivalence preserves its finite cardinality, while
the atom carrier is literally unchanged. Thus the original INTEGER exponent
and the real-diameter prefactor in (7.6) agree, with no positivity, dimension,
fullness or source-measure hypothesis. In particular the actual mixed-O
source correspondence does not lose a normalization factor.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IsolatedOSimplePairNormalization

open Classical IsolatedOSimplePairOrientation

noncomputable section

/-- The exact printed exponent, with its integer subtraction, is unchanged.
The two-end transposition is not assumed to be an incidence isomorphism. -/
theorem associatedEpsilonExponent_exchange (d : ℕ) (M : RawIncidence)
    (fixedEdge freeEdge : M.Edge) :
    definition73AssociatedEpsilonExponent d (exchange M fixedEdge freeEdge) =
      definition73AssociatedEpsilonExponent d M := by
  have stars : (exchange M fixedEdge freeEdge).starEdges.card = M.starEdges.card := by
    simpa only [fintypeCard_definition73StarEdge] using
      (Fintype.card_congr (starEdgeEquiv M fixedEdge freeEdge)).symm
  unfold definition73AssociatedEpsilonExponent
  rw [stars]
  rfl

/-- SAME real epsilon, including zero and negative values; no scalar is
silently dropped when the original mixed fixed parameters are exchanged. -/
theorem associatedEpsilonFactor_exchange (d : ℕ) (M : RawIncidence)
    (fixedEdge freeEdge : M.Edge) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d (exchange M fixedEdge freeEdge) epsilon =
      definition73AssociatedEpsilonFactor d M epsilon := by
  unfold definition73AssociatedEpsilonFactor
  rw [associatedEpsilonExponent_exchange]

end

end Boltzmann.Molecule.IsolatedOSimplePairNormalization
