module

public import Boltzmann.HardSphere.Proposition72ActualLayerForestShape
public import Boltzmann.Combinatorics.RankedForestPlaneDecoding

/-!
# The actual counted forest shape reconstructs its original graph

Source: Proposition 7.2, proof part 2. Equal actual layer forest shapes,
or equal numerical codes at the same original atom count, give an actual
equivalence of the original atom and selected bond identity carriers.
This includes empty layers and isolated atoms. No forest reconstruction
oracle, vertex correspondence or edge correspondence is assumed.

This decodes the selected forest, not the complete decorated molecule.
Original atom/port/end decorations, extra bonds, lines, layers and root
labels must still be assembled before counting molecule classes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

private abbrev graph (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
    (M.data.layers.atomsAt layer)

private abbrev forest (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  (graph M layer).edgeSubgraph (graph M layer).spanningForestEdges

/-- Equal actual plane shapes reconstruct all original forest vertices
and selected bond identities with exactly their original endpoints. -/
def proposition72ActualLayerForestIsoOfShapeEq (M N : LabeledMolecule)
    (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
    (same : (proposition72ActualLayerForestShape M layerM).1 =
      (proposition72ActualLayerForestShape N layerN).1) :
    FiniteUndirectedMultigraphIso (forest M layerM) (forest N layerN) :=
  (proposition72LayerForestOrientation M layerM).isoOfPlaneForestEq
    (proposition72LayerForestOrientation N layerN)
    (proposition72LayerForestChildSlots M layerM)
    (proposition72LayerForestChildSlots N layerN) (by decide) same

/-- The numerical code on the counted fixed-size shape carrier determines
the complete original selected forest up to a carrier-exact isomorphism. -/
def proposition72ActualLayerForestIsoOfCodeEq (M N : LabeledMolecule)
    (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
    (sameSize : (M.data.layers.atomsAt layerM).card = (N.data.layers.atomsAt layerN).card)
    (sameCode : (proposition72ActualLayerForestShapeCode M layerM).val =
      (proposition72ActualLayerForestShapeCode N layerN).val) :
    FiniteUndirectedMultigraphIso (forest M layerM) (forest N layerN) := by
  let target : PlaneForest.BoundedSize 4 (5 * (M.data.layers.atomsAt layerM).card) :=
    ⟨(proposition72ActualLayerForestShape N layerN).1,
      by simpa only [sameSize] using (proposition72ActualLayerForestShape N layerN).2⟩
  have sameShapes : proposition72ActualLayerForestShape M layerM = target := by
    apply PlaneForest.boundedSizeCode_injective 4 _
    apply Fin.ext
    exact sameCode
  exact proposition72ActualLayerForestIsoOfShapeEq M N layerM layerN
    (congrArg Subtype.val sameShapes)

end
end Boltzmann.HardSphere
