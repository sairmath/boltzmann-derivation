module

public import Boltzmann.HardSphere.Proposition72ActualForestAddresses
public import Boltzmann.Combinatorics.RankedForestPlaneEncoding

/-!
# The exponential-size shape of the actual layer spanning forest

Source: Proposition 7.2, proof part 2. The original graph supplies its
forest, ranked orientation, injective original-port child slots, finite
prefix domains and complete slot trees. These produce a bounded plane
forest with exactly five nodes per original atom, including all absence
markers. Its complete ambient shape carrier has size at most 3125^m.

This is the actual shape factor. Full atom/port/serial/end decorations,
extra-bond recombination and a complete molecule isomorphism decoder are
still required before it can count complete molecule classes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- The actual layer forest produces an element of the counted shape
carrier; both the exact size and degree bounds are internally proved. -/
def proposition72ActualLayerForestShape (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    PlaneForest.BoundedSize 4 (5 * (M.data.layers.atomsAt layer).card) :=
  ⟨(proposition72LayerForestOrientation M layer).planeForest
      (proposition72LayerForestChildSlots M layer),
    ⟨by simpa only [Fintype.card_coe] using
        (proposition72LayerForestOrientation M layer).planeForest_numNodes
          (proposition72LayerForestChildSlots M layer),
      (proposition72LayerForestOrientation M layer).planeForest_bounded
        (proposition72LayerForestChildSlots M layer)⟩⟩

/-- A finite numerical code of the complete actual slot shape. -/
def proposition72ActualLayerForestShapeCode (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Fin (5 ^ (5 * (M.data.layers.atomsAt layer).card)) :=
  PlaneForest.boundedSizeCode _ _ (proposition72ActualLayerForestShape M layer)

/-- The complete ambient shape carrier has a uniform exponential bound,
not a power with an exponent depending on rho or the layer count. -/
theorem proposition72LayerForestShape_card_le (m : ℕ) :
    Nat.card (PlaneForest.BoundedSize 4 (5 * m)) ≤ 3125 ^ m := by
  have count := PlaneForest.boundedSize_card_le_pow 4 (5 * m)
  norm_num only [show (4 + 1 : ℕ) = 5 from rfl, pow_mul, show (5 ^ 5 : ℕ) = 3125 from rfl] at count
  exact count

end
end Boltzmann.HardSphere
