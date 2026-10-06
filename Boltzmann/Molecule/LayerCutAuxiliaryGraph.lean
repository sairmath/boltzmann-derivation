module

public import Boltzmann.Molecule.LayerCutOAtomPorts
public import Boltzmann.Molecule.LayerCutExactQuotients
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# Exact auxiliary multigraph of an actual temporal cut

The complete cluster equivalence supplies the vertices, while the actual
O-atom equivalence supplies every edge. Complete bottom-port transport
preserves the full unordered endpoint pair, including loops and parallel
edges. The resulting actual multigraph isomorphism reflects and preserves
forest status; neither forest status nor representative qualification is
assumed. No conclusion about the initial-link graph is made here.

Source: Definition 3.11, printed page 29; Definition 3.20(1c), pages
31--32; and the merge around (5.88), pages 57--58, of the locked
arXiv:2408.07818v3 paper. No full equation-(5.88) claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.Combinatorics

noncomputable section

/-- The owner of each actual bottom branch commutes with the complete
deleted-cluster equivalence of the original layer and its actual cut. -/
theorem layerCutExactClusterOfOBottomPort_map (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer) (port : data.ExactLayerOBottomPort layer atom) :
    (data.layerCutMoleculeData h layer).exactLayerClusterOfOBottomPort
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutOAtomEquiv h layer atom)
        (data.layerCutOBottomPortEquiv h layer atom port) =
      data.layerCutExactClusterEquiv h layer
        (data.exactLayerClusterOfOBottomPort h layer atom port) := by
  unfold exactLayerClusterOfOBottomPort
  rw [data.layerCutExactClusterEquiv_clusterOfLine]
  congr 1
  apply Subtype.ext
  exact data.layerCutOBottomPortEquiv_lineOfEdge h layer atom port

/-- The actual auxiliary edge retains its full unordered pair of cluster
owners, including coincident endpoints and distinct edges sharing endpoints. -/
theorem layerCutExactAuxiliaryClusterEndpoints_map (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (atom : data.LayerOAtom layer) :
    (data.layerCutMoleculeData h layer).exactLayerAuxiliaryClusterEndpoints
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutOAtomEquiv h layer atom) =
      Sym2.map (data.layerCutExactClusterEquiv h layer)
        (data.exactLayerAuxiliaryClusterEndpoints h layer atom) := by
  let pair := data.incidence.bottomPortPair h.atomsHaveTwoBottomPorts atom.1.1
  rw [exactLayerAuxiliaryClusterEndpoints_eq_pair _ _ _ _
      (data.layerCutBottomPortPairOfPair h layer atom pair),
    exactLayerAuxiliaryClusterEndpoints_eq_pair _ _ _ _ pair]
  change Sym2.mk
      ((data.layerCutMoleculeData h layer).exactLayerClusterOfOBottomPort
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutOAtomEquiv h layer atom)
        (data.layerCutOBottomPortEquiv h layer atom
          ⟨pair.first, pair.first_mem⟩))
      ((data.layerCutMoleculeData h layer).exactLayerClusterOfOBottomPort
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutOAtomEquiv h layer atom)
        (data.layerCutOBottomPortEquiv h layer atom
          ⟨pair.second, pair.second_mem⟩)) = _
  rw [data.layerCutExactClusterOfOBottomPort_map,
    data.layerCutExactClusterOfOBottomPort_map]
  rfl

/-- The actual auxiliary multigraph of the temporal cut is isomorphic to
the complete original layer graph through actual cluster and O-atom carriers. -/
def layerCutExactAuxiliaryClusterGraphIso (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    FiniteUndirectedMultigraphIso
      (data.exactLayerAuxiliaryClusterMultigraph h layer)
      ((data.layerCutMoleculeData h layer).exactLayerAuxiliaryClusterMultigraph
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)) where
  vertexEquiv := data.layerCutExactClusterEquiv h layer
  edgeEquiv := data.layerCutOAtomEquiv h layer
  endpoints_map := data.layerCutExactAuxiliaryClusterEndpoints_map h layer

/-- Auxiliary forest status is reflected and preserved without assuming
either forest certificate or any representative qualification. -/
theorem layerCutExactClusterGraphForest_iff (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds) :
    data.ExactLayerClusterGraphIsForest h layer ↔
      (data.layerCutMoleculeData h layer).ExactLayerClusterGraphIsForest
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer) :=
  (data.layerCutExactAuxiliaryClusterGraphIso h layer).isForest_iff

end

end Boltzmann.Molecule.MoleculeData
