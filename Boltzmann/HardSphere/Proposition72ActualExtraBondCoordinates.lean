module

public import Boltzmann.HardSphere.Proposition72ActualShapePortCoordinates

/-!
# Every actual extra bond in the counted shape's own port coordinates

Source: Proposition 7.2, proof part 2. Enumerate the exact complement of
the actual selected forest, of size the original layer recollision number.
Each entry records BOTH original side ports in genuine-node/local-slot
coordinates. Inverse coordinate readback returns the same original bond
from both endpoints, preserving parallel bonds and their distinct indices.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- Both actual endpoints of every actual extra bond, with all raw port
names replaced by the recovered genuine-node/local-slot coordinates. -/
def proposition72ActualExtraBondCoordinateWord (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Fin (M.layerRecollisionNumber layer).toNat →
      Proposition72ShapePort M layer × Proposition72ShapePort M layer :=
  fun index =>
    let bond := (proposition72ActualLayerExtraBondEquiv M layer index).1
    (proposition72LayerPortCoordinates M layer (proposition72LayerBondPort M layer bond .bottom),
      proposition72LayerPortCoordinates M layer (proposition72LayerBondPort M layer bond .top))

/-- Both inverse coordinate readers recover the exact original raw bond
identity at this entry, not only its unordered pair of endpoint atoms. -/
theorem proposition72ActualExtraBondCoordinateWord_decode (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (index : Fin (M.layerRecollisionNumber layer).toNat) :
    M.data.incidence.portEdge
        ((proposition72LayerPortCoordinates M layer).symm
          (proposition72ActualExtraBondCoordinateWord M layer index).1).2.1 =
        (proposition72ActualLayerExtraBondEquiv M layer index).1.1.1 ∧
      M.data.incidence.portEdge
        ((proposition72LayerPortCoordinates M layer).symm
          (proposition72ActualExtraBondCoordinateWord M layer index).2).2.1 =
        (proposition72ActualLayerExtraBondEquiv M layer index).1.1.1 := by
  simp only [proposition72ActualExtraBondCoordinateWord, proposition72LayerPortCoordinates_readback,
    proposition72LayerBondPort_edge, and_self]

/-- Distinct original extra bonds have distinct endpoint records, including
distinct bonds joining the same two original atoms. -/
theorem proposition72ActualExtraBondCoordinateWord_injective (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Function.Injective (proposition72ActualExtraBondCoordinateWord M layer) := by
  intro first second same
  have ports := congrArg (fun pair : Proposition72ShapePort M layer × Proposition72ShapePort M layer =>
    M.data.incidence.portEdge ((proposition72LayerPortCoordinates M layer).symm pair.1).2.1) same
  rw [(proposition72ActualExtraBondCoordinateWord_decode M layer first).1,
    (proposition72ActualExtraBondCoordinateWord_decode M layer second).1] at ports
  apply (proposition72ActualLayerExtraBondEquiv M layer).injective
  exact Subtype.ext (Subtype.ext (Subtype.ext ports))

/-- Exact size of the complete coordinate-word carrier, using two endpoint
coordinates per edge and four ports per original layer atom. -/
theorem proposition72ExtraBondCoordinateWords_card (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) (R : ℕ) :
    Nat.card (Fin R → Proposition72ShapePort M layer × Proposition72ShapePort M layer) =
      (4 * (M.data.layers.atomsAt layer).card) ^ (2 * R) := by
  rw [Nat.card_fun, Nat.card_prod, proposition72ShapePort_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_two, ← pow_mul]

end
end Boltzmann.HardSphere
