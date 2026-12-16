module

public import Boltzmann.Estimates.ActualCrossLayerBondCount
public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope

/-!
# The original crossing-bond budget in Definition 7.1

Locked arXiv:2408.07818v3, printed62, equation (7.1), and printed94,
equation (9.105). The proved actual crossing-bond injection bounds the
literal original bond count by the sum of original linesCrossingAt counts.
That sum is one term of the existing Definition 7.1 rho. Its other terms
are the natural initial-link particle count and natural conversions of
the original nonnegative layer recollision numbers. Nothing is counted
by a new enumeration, and no rank or multiplicity bound is assumed.
The original labelled molecule, parallel bonds and empty lines are kept.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCrossingRhoBudget

open Classical
open scoped BigOperators

/-- The literal number of distinct original cross-layer bonds is at most
the same molecule's original Definition 7.1 parameter. -/
theorem card_crossLayerBond_le_definition71Rho (M : LabeledMolecule) :
    Fintype.card (ActualLayerBoundaryCopyCount.CrossLayerBond M.data) ≤
      M.definition71Rho := by
  calc
    _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
        (M.data.layers.linesCrossingAt layer).card :=
      ActualCrossLayerBondCount.card_crossLayerBond_le_sum_linesCrossingAt
        M.data M.wellFormed
    _ ≤ M.definition71Rho := by
      unfold LabeledMolecule.definition71Rho LabeledMolecule.layerCrossingNumber
      omega

end Boltzmann.Molecule.ActualCrossingRhoBudget
