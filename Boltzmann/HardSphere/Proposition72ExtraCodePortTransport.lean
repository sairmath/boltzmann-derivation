module

public import Boltzmann.HardSphere.Proposition72ActualDecoratedExtraBondCode
public import Boltzmann.HardSphere.Proposition72SelectedForestPortTransport
public import Boltzmann.Combinatorics.DecoratedExtraBondCodeTransport

/-!
# Full extra-bond code equality transports both original endpoint ports

Source: Proposition 7.2, proof part 2. Equality of the complete actual code
supplies both the decorated-forest equality and the exact index transport
of its extra-edge word. The already produced actual port equivalence
agrees with the code's genuine-node/local-slot transport. Consequently
both original side ports of every extra edge map to those of the original
target extra edge at the corresponding index.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- Bundle the original layer atom and recollision counts with its complete
actual decorated forest and indexed extra-bond word. -/
def proposition72ActualSizedExtraBondCode (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    SlotForestShape.SizedWithExtraBonds Proposition72AtomDecoration 4 :=
  ⟨Fintype.card (M.data.incidence.AtomIn (M.data.layers.atomsAt layer)),
    (M.layerRecollisionNumber layer).toNat, proposition72ActualDecoratedExtraBondCode M layer⟩

/-- Erasing the extra word leaves exactly the original actual decorated code. -/
theorem proposition72ActualSizedExtraBondCode_colored (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (proposition72ActualSizedExtraBondCode M layer).colored =
      proposition72ActualDecoratedLayerForestCode M layer := rfl

variable (M N : LabeledMolecule)
variable (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
variable (same : proposition72ActualSizedExtraBondCode M layerM =
  proposition72ActualSizedExtraBondCode N layerN)

include same in
/-- Full actual code equality supplies the actual decorated-forest equality. -/
theorem proposition72ExtraCode_colored_eq :
    proposition72ActualDecoratedLayerForestCode M layerM =
      proposition72ActualDecoratedLayerForestCode N layerN :=
  congrArg SlotForestShape.SizedWithExtraBonds.colored same

/-- The entire original extra-edge index carrier, including the empty case. -/
def proposition72ExtraCodeIndexEquiv :
    Fin (M.layerRecollisionNumber layerM).toNat ≃ Fin (N.layerRecollisionNumber layerN).toNat :=
  SlotForestShape.SizedWithExtraBonds.indexEquivOfEq same

/-- The actual decoded original port map agrees with the full code's
genuine-node/local-slot equality transport. -/
theorem proposition72ExtraCodePortCoordinate_map (port : Proposition72LayerPort M layerM) :
    proposition72LayerPortCoordinates N layerN
        (proposition72DecoratedLayerPortEquiv M N layerM layerN
          (proposition72ExtraCode_colored_eq M N layerM layerN same) port) =
      SlotForestShape.SizedWithExtraBonds.portEquivOfEq same
        (proposition72LayerPortCoordinates M layerM port) := by
  apply Prod.ext
  · exact (proposition72LayerForestOrientation M layerM).coloredIsoOfCodeEq_node
      (proposition72LayerForestOrientation N layerN)
      (proposition72LayerForestChildSlots M layerM) (proposition72LayerForestChildSlots N layerN)
      Proposition72AtomDecoration (proposition72ActualAtomDecoration M layerM)
      (proposition72ActualAtomDecoration N layerN)
      (proposition72ExtraCode_colored_eq M N layerM layerN same) port.1
  · exact proposition72DecoratedLayerPortEquiv_slot M N layerM layerN
      (proposition72ExtraCode_colored_eq M N layerM layerN same) port

/-- Both original side ports of every indexed extra edge map to the
corresponding original target ports, not just to matching endpoint atoms. -/
theorem proposition72ExtraCodeWordPorts_map
    (index : Fin (M.layerRecollisionNumber layerM).toNat) :
    proposition72DecoratedLayerPortEquiv M N layerM layerN
        (proposition72ExtraCode_colored_eq M N layerM layerN same)
        (proposition72LayerBondPort M layerM
          (proposition72ActualLayerExtraBondEquiv M layerM index).1 .bottom) =
      proposition72LayerBondPort N layerN
        (proposition72ActualLayerExtraBondEquiv N layerN
          (proposition72ExtraCodeIndexEquiv M N layerM layerN same index)).1 .bottom ∧
    proposition72DecoratedLayerPortEquiv M N layerM layerN
        (proposition72ExtraCode_colored_eq M N layerM layerN same)
        (proposition72LayerBondPort M layerM
          (proposition72ActualLayerExtraBondEquiv M layerM index).1 .top) =
      proposition72LayerBondPort N layerN
        (proposition72ActualLayerExtraBondEquiv N layerN
          (proposition72ExtraCodeIndexEquiv M N layerM layerN same index)).1 .top := by
  have entries := SlotForestShape.SizedWithExtraBonds.word_transport same index
  constructor
  · apply (proposition72LayerPortCoordinates N layerN).injective
    exact (proposition72ExtraCodePortCoordinate_map M N layerM layerN same _).trans
      (congrArg Prod.fst entries).symm
  · apply (proposition72LayerPortCoordinates N layerN).injective
    exact (proposition72ExtraCodePortCoordinate_map M N layerM layerN same _).trans
      (congrArg Prod.snd entries).symm

end
end Boltzmann.HardSphere
