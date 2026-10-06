module

public import Boltzmann.HardSphere.Proposition72ActualAtomDecorations
public import Boltzmann.Combinatorics.RankedForestColoredDecoding

/-!
# The actual forest carries all original local decorations at exponential cost

Source: Proposition 7.2, proof part 2. Place each original atom's complete
finite local decoration on its actual shape node, using the constructed
vertex/node equivalence. Every field reads back to the same original atom
and ports. The entire ambient decorated-shape carrier has a uniform
exponential bound. Global bond/line/layer/root reconstruction is separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- The exact original atom carrier in one layer, with its proved shape-node
equivalence. No atom renaming or injective encoding is an input. -/
def proposition72ActualLayerShapeNodeEquiv (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    M.data.incidence.AtomIn (M.data.layers.atomsAt layer) ≃
      ((proposition72LayerForestOrientation M layer).slotForestShape
        (proposition72LayerForestChildSlots M layer)).Node :=
  (proposition72LayerForestOrientation M layer).shapeNodeEquiv
    (proposition72LayerForestChildSlots M layer)

/-- The actual original atom/port data placed on every genuine forest node. -/
def proposition72ActualDecoratedLayerForest (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    SlotForestShape.Colored Proposition72AtomDecoration 4
      (Fintype.card (M.data.incidence.AtomIn (M.data.layers.atomsAt layer))) :=
  (proposition72LayerForestOrientation M layer).coloredSlotForest
    (proposition72LayerForestChildSlots M layer) Proposition72AtomDecoration
    (proposition72ActualAtomDecoration M layer)

/-- The original layer size is bundled with its actual decorated shape,
allowing comparison of different original molecule carriers. -/
def proposition72ActualDecoratedLayerForestCode (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    SlotForestShape.SizedColored Proposition72AtomDecoration 4 :=
  ⟨Fintype.card (M.data.incidence.AtomIn (M.data.layers.atomsAt layer)),
    proposition72ActualDecoratedLayerForest M layer⟩

private abbrev graph (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
    (M.data.layers.atomsAt layer)

private abbrev forest (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  (graph M layer).edgeSubgraph (graph M layer).spanningForestEdges

/-- Equality of actual decorated codes recovers the original selected
forest isomorphism and preserves every complete original local decoration. -/
def proposition72ActualDecoratedLayerForestIsoOfCodeEq (M N : LabeledMolecule)
    (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
    (same : proposition72ActualDecoratedLayerForestCode M layerM =
      proposition72ActualDecoratedLayerForestCode N layerN) :
    {iso : FiniteUndirectedMultigraphIso (forest M layerM) (forest N layerN) //
      ∀ atom, proposition72ActualAtomDecoration N layerN (iso.vertexEquiv atom) =
        proposition72ActualAtomDecoration M layerM atom} :=
  (proposition72LayerForestOrientation M layerM).coloredIsoOfCodeEq
    (proposition72LayerForestChildSlots M layerM)
    (proposition72LayerForestOrientation N layerN)
    (proposition72LayerForestChildSlots N layerN) Proposition72AtomDecoration
    (proposition72ActualAtomDecoration M layerM) (proposition72ActualAtomDecoration N layerN) same

/-- The stored decoration at each genuine node is exactly that of its
original atom, including original port sides, end status and line pairings. -/
theorem proposition72ActualDecoratedLayerForest_readback (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) :
    (proposition72ActualDecoratedLayerForest M layer).2
        (proposition72ActualLayerShapeNodeEquiv M layer atom) =
      proposition72ActualAtomDecoration M layer atom :=
  (proposition72LayerForestOrientation M layer).coloredSlotForest_readback
    (proposition72LayerForestChildSlots M layer) Proposition72AtomDecoration
    (proposition72ActualAtomDecoration M layer) atom

/-- The complete decorated-shape carrier has an exponential base
independent of the layer count, rho and particle labels. -/
theorem proposition72DecoratedLayerForest_card_le (m : ℕ) :
    Nat.card (SlotForestShape.Colored Proposition72AtomDecoration 4 m) ≤
      (3125 * 2 ^ 33) ^ m := by
  letI : Fintype Proposition72AtomDecoration := Fintype.ofFinite _
  have decorationCount : Fintype.card Proposition72AtomDecoration = 2 ^ 33 := by
    simpa only [Nat.card_eq_fintype_card] using proposition72AtomDecoration_card
  simpa only [show (4 + 1 : ℕ) = 5 from rfl, show (5 ^ 5 : ℕ) = 3125 from rfl,
    decorationCount] using
    (SlotForestShape.colored_card_le Proposition72AtomDecoration (k := 4) (n := m) (by decide))

end
end Boltzmann.HardSphere
