module

public import Boltzmann.HardSphere.Proposition72ActualForestChildren
public import Boltzmann.Combinatorics.RankedForestAddresses

/-!
# Actual four-slot addresses for every original layer atom

Source: Proposition 7.2, proof part 2. Actual forest child edges embed into
their parent's four ORIGINAL ports. Enumerating that exact port fiber gives
four child slots. Rank recursion constructs a root and slot path for every
original atom, and injectivity is proved. Thus no actual vertex disappears,
including isolated atoms. Root names have not yet been removed, and this
address chart alone is not the exponential-size unlabelled forest code.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

/-- Four slots obtained from the complete original parent-port fiber.
The actual edge-to-port map is injective before this finite naming step. -/
def proposition72LayerForestChildSlots (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) :
    Proposition72LayerForestChildEdges M layer atom ↪ Fin 4 :=
  (proposition72LayerForestChildPortEmbedding M layer atom).trans
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, M.data.incidence.card_portsAtAtom
        M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts])).toEmbedding

/-- An actual root and reverse four-slot path for each original layer atom. -/
def proposition72ActualLayerForestAddress (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    M.data.incidence.AtomIn (M.data.layers.atomsAt layer) →
      M.data.incidence.AtomIn (M.data.layers.atomsAt layer) × List (Fin 4) :=
  (proposition72LayerForestOrientation M layer).address
    (proposition72LayerForestChildSlots M layer)

/-- The bounded-slot address recovers the original vertex; this is a
constructed actual graph chart, not an injective-code hypothesis. -/
theorem proposition72ActualLayerForestAddress_injective (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Function.Injective (proposition72ActualLayerForestAddress M layer) :=
  (proposition72LayerForestOrientation M layer).address_injective
    (proposition72LayerForestChildSlots M layer)

/-- The address set retains exactly every original layer atom, including
isolated atoms and the empty layer, with no multiplicities discarded. -/
theorem proposition72ActualLayerForestAddress_image_card (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (Finset.univ.image (proposition72ActualLayerForestAddress M layer)).card =
      (M.data.layers.atomsAt layer).card := by
  rw [Finset.card_image_of_injective _ (proposition72ActualLayerForestAddress_injective M layer),
    Finset.card_univ, Fintype.card_coe]

end
end Boltzmann.HardSphere
