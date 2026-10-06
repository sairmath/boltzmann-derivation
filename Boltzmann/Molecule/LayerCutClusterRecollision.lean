module

public import Boltzmann.Molecule.LayerCutCSkeletonEquiv
public import Boltzmann.Molecule.LayerCutExactCAtoms
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# Exact cluster bond fibers and recollision numbers of the actual cut

The complete layer skeleton-bond equivalence restricts to each literal
cluster through the actual lower endpoint and its exact C-atom owner.
Together with the complete C-atom fiber equivalence, this gives the
full induced cluster multigraph isomorphism, preserving both endpoint
slots, loops, parallel bonds and graph component counts. Recollision
equality follows only after these exact carrier and endpoint bridges.

Source: Definitions 3.11--3.13, printed pages 29--30; Definition 3.20(1a),
pages 31--32; Definition 5.7(3b), pages 40--42; and the correspondence
following (5.88), pages 57--58, of the locked arXiv:2408.07818v3 paper.
No recollision bound, forest, F qualification or reverse reassembly is
assumed or concluded by the structural equality itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.Combinatorics

noncomputable section

/-- Every corresponding exact cluster has equivalent complete literal
skeleton-bond fibers, not merely equal total edge counts. -/
def layerCutExactClusterBondEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer) :
    data.ExactLayerClusterBond h layer cluster ≃
      (data.layerCutMoleculeData h layer).ExactLayerClusterBond
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutExactClusterEquiv h layer cluster) :=
  (data.layerCutCSkeletonBondEquiv h layer).subtypeEquiv fun bond => by
    rw [layerCutCSkeletonBondEquiv_lowerEndpoint,
      layerCutExactClusterOfCAtom_map]
    exact (data.layerCutExactClusterEquiv h layer).injective.eq_iff.symm

/-- The restricted bond map is the same full actual skeleton-bond map. -/
@[simp] theorem layerCutExactClusterBondEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer)
    (bond : data.ExactLayerClusterBond h layer cluster) :
    (data.layerCutExactClusterBondEquiv h layer cluster bond).1 =
      data.layerCutCSkeletonBondEquiv h layer bond.1 := rfl

/-- The restricted inverse keeps the full skeleton-bond inverse. -/
@[simp] theorem layerCutExactClusterBondEquiv_symm_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer)
    (bond : (data.layerCutMoleculeData h layer).ExactLayerClusterBond
      (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
      (data.layerCutExactClusterEquiv h layer cluster)) :
    ((data.layerCutExactClusterBondEquiv h layer cluster).symm bond).1 =
      (data.layerCutCSkeletonBondEquiv h layer).symm bond.1 := rfl

/-- The entire induced cluster bond multigraph is carried exactly,
including empty vertex fibers and both ordered endpoint slots. -/
def layerCutExactClusterBondMultigraphIso (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer) :
    FiniteUndirectedMultigraphIso
      (data.exactLayerClusterBondMultigraph h layer cluster)
      ((data.layerCutMoleculeData h layer).exactLayerClusterBondMultigraph
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutExactClusterEquiv h layer cluster)) where
  vertexEquiv := data.layerCutExactClusterCAtomEquiv h layer cluster
  edgeEquiv := data.layerCutExactClusterBondEquiv h layer cluster
  endpoints_map bond := by
    apply Sym2.eq_iff.mpr
    left
    constructor
    · apply Subtype.ext
      exact data.layerCutCSkeletonBondEquiv_lowerEndpoint h layer bond.1
    · apply Subtype.ext
      exact data.layerCutCSkeletonBondEquiv_upperEndpoint h layer bond.1

/-- Each literal corresponding cluster has the same Definition 3.13
integer recollision number, via the complete multigraph isomorphism. -/
theorem layerCutExactClusterRecollisionNumber_map (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer) :
    data.exactLayerClusterRecollisionNumber h layer cluster =
      (data.layerCutMoleculeData h layer).exactLayerClusterRecollisionNumber
        (data.layerCutMoleculeData_wellFormed h layer) (data.layerCutSoleLayer layer)
        (data.layerCutExactClusterEquiv h layer cluster) :=
  (data.layerCutExactClusterBondMultigraphIso h layer cluster).circuitRank_eq

end

end Boltzmann.Molecule.MoleculeData
