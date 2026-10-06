module

public import Boltzmann.HardSphere.Proposition72ActualExtraBondCoordinates
public import Boltzmann.Combinatorics.DecoratedForestExtraBondCounting

/-!
# Actual decorated layer forests together with every extra bond

Source: Proposition 7.2, proof part 2. Combine the original local decorated
forest producer with the indexed word of all original extra bonds in that
same shape's genuine-node/local-port coordinates. The complete ambient
carrier has the proved product bound. Reconstruction of all original
port-to-edge and line data is not inferred from this count alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- The complete actual decorated forest and every remaining original
bond, on the original atom and recollision counts. -/
def proposition72ActualDecoratedExtraBondCode (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    SlotForestShape.WithExtraBonds Proposition72AtomDecoration 4
      (Fintype.card (M.data.incidence.AtomIn (M.data.layers.atomsAt layer)))
      (M.layerRecollisionNumber layer).toNat :=
  ⟨proposition72ActualDecoratedLayerForest M layer, proposition72ActualExtraBondCoordinateWord M layer⟩

/-- Full ambient product count: a uniform exponential decorated-forest
factor and two genuine port coordinates for each original extra edge. -/
theorem proposition72DecoratedExtraBondCodes_card_le (m R : ℕ) :
    Nat.card (SlotForestShape.WithExtraBonds Proposition72AtomDecoration 4 m R) ≤
      (3125 * 2 ^ 33) ^ m * (4 * m) ^ (2 * R) := by
  letI : Fintype Proposition72AtomDecoration := Fintype.ofFinite _
  rw [SlotForestShape.withExtraBonds_card Proposition72AtomDecoration (by decide) R]
  exact Nat.mul_le_mul_right _ (proposition72DecoratedLayerForest_card_le m)

end
end Boltzmann.HardSphere
