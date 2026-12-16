module

public import Boltzmann.Estimates.ActualAuxiliaryRankDecomposition
public import Boltzmann.Molecule.ComponentRestrictionBondGraph
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.HardSphere.ExactClusterRestrictionRecollisionBridge
public import Boltzmann.HardSphere.LayerCutRootConditions
public import Boltzmann.Molecule.LayerCutClusterRecollision
public import Boltzmann.Molecule.LayerCutAuxiliaryGraph

/-!
# The actual rank of each complete component

Proposition 12.9, proof Part 2, printed page 138: joining the exact
C-clusters along the actual auxiliary forest adds no recollision rank.
Apply the proved whole-graph identity to the canonical restriction to
ONE actual complete component. Its atom/bond rank is the original
Definition-3.13 component rho. Reindex every restricted deleted cluster
through the existing exact restriction and Definition-5.7/3.20 maps.
No individual identity is inferred from an aggregate equality.

The second endpoint applies this to the actual temporal cut and returns
the sum over the SAME ORIGINAL physical-layer owner fiber. The singleton
physical bounds are constructed by the actual cut, not assumed of its
original multi-layer source. Empty-line and C-empty carriers are retained.
The original Gamma cap and terminal uniqueness are separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators

noncomputable section

private theorem c2614_sum_deletedCluster_rank_eq_atomBond
    {ell : ℕ} (M : LabeledMolecule) (singleLayer : Definition57IsSingleLayerAt ell M)
    (forest : Definition57ExactClusterGraphIsForest M) :
    (∑ cluster : M.data.incidence.DeletedCluster,
      deletedClusterRecollisionNumber M.data.incidence
        M.wellFormed.linePathWellFormed cluster) =
      (M.data.incidence.atomBondMultigraph M.wellFormed.bondOrientation).circuitRank := by
  classical
  calc
    _ = ∑ cluster : M.data.incidence.DeletedCluster,
        M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top
          (definition57320ClusterEquiv singleLayer cluster) := by
      apply Finset.sum_congr rfl
      intro cluster _
      exact (definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber
        M cluster).symm.trans (definition57320ClusterRecollisionNumber_map singleLayer cluster)
    _ = ∑ cluster : M.data.ExactLayerCluster M.data.layers.bounds.top,
        M.data.exactLayerClusterRecollisionNumber M.wellFormed
          M.data.layers.bounds.top cluster :=
      (definition57320ClusterEquiv singleLayer).sum_comp _
    _ = _ := M.data.sum_exactCluster_rank_eq_atomBond_of_forest
      M.wellFormed M.data.layers.bounds.top
      (definition57320_atomLayer_eq_top singleLayer) forest

/-- For EACH actual complete component of a literal single-layer
molecule, its original rho is the sum of its exact cluster ranks.
The actual singleton restriction, its forest and all owner fibers are
constructed internally; no component-rank or restriction premise is supplied. -/
theorem moleculeComponentRecollisionNumber_eq_exactClusterSum_of_forest
    {ell : ℕ} (M : LabeledMolecule) (singleLayer : Definition57IsSingleLayerAt ell M)
    (forest : Definition57ExactClusterGraphIsForest M)
    (component : M.data.incidence.MoleculeComponent) :
    M.data.incidence.moleculeComponentRecollisionNumber M.wellFormed.bondOrientation
        component =
      ∑ cluster ∈ M.data.exactLayerClustersInComponent M.data.layers.bounds.top
          (definition57320ComponentEquiv singleLayer component),
        M.data.exactLayerClusterRecollisionNumber M.wellFormed
          M.data.layers.bounds.top cluster := by
  classical
  let restricted := ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
    M {component}
  let realization := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
    M.wellFormed {component}
  have restrictedSingle : Definition57IsSingleLayerAt ell restricted := singleLayer
  have restrictedForest : Definition57ExactClusterGraphIsForest restricted :=
    realization.deletedClusterGraph_isForest_of_source forest
  let exactFiber : ComponentRestrictionDeletedCluster M.data {component} ≃
      {cluster // cluster ∈ M.data.exactLayerClustersInComponent M.data.layers.bounds.top
        (definition57320ComponentEquiv singleLayer component)} :=
    (definition57320ClusterEquiv singleLayer).subtypeEquiv fun cluster => by
      rw [Finset.mem_singleton, M.data.mem_exactLayerClustersInComponent,
        ← definition57320_componentEquiv_clusterOwner]
      exact (definition57320ComponentEquiv singleLayer).injective.eq_iff.symm
  let clusterEquiv := realization.deletedClusterEquivSelectedSource.trans exactFiber
  calc
    _ = (restricted.data.incidence.atomBondMultigraph
        restricted.wellFormed.bondOrientation).circuitRank :=
      realization.atomBondMultigraph_circuitRank_eq_moleculeComponentRecollisionNumber.symm
    _ = ∑ cluster : restricted.data.incidence.DeletedCluster,
        deletedClusterRecollisionNumber restricted.data.incidence
          restricted.wellFormed.linePathWellFormed cluster :=
      (c2614_sum_deletedCluster_rank_eq_atomBond restricted restrictedSingle restrictedForest).symm
    _ = ∑ cluster : {cluster // cluster ∈
          M.data.exactLayerClustersInComponent M.data.layers.bounds.top
            (definition57320ComponentEquiv singleLayer component)},
        M.data.exactLayerClusterRecollisionNumber M.wellFormed
          M.data.layers.bounds.top cluster.1 := by
      apply Fintype.sum_equiv clusterEquiv
      intro cluster
      exact (realization.deletedClusterRecollisionNumber_eq_selectedSource cluster).trans
        ((definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber
          M (realization.deletedClusterEquivSelectedSource cluster).1).symm.trans
          (definition57320ClusterRecollisionNumber_map singleLayer
            (realization.deletedClusterEquivSelectedSource cluster).1))
    _ = _ := Finset.sum_coe_sort _ _

/-- Each complete component of the ACTUAL temporal cut has rho equal to
the exact rank sum in the SAME ORIGINAL physical-layer component fiber.
All component/cluster maps and forest transport are the existing actual
ones; no single-layer assumption is imposed on the original molecule. -/
theorem layerCut_componentRecollisionNumber_eq_originalClusterSum_of_forest
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (component : M.data.ExactLayerComponent layer) :
    (M.layerCut layer).data.incidence.moleculeComponentRecollisionNumber
        (M.layerCut layer).wellFormed.bondOrientation
        (layerCutDefinition57ComponentEquiv M layer component) =
      ∑ cluster ∈ M.data.exactLayerClustersInComponent layer component,
        M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster := by
  classical
  have cutForest : Definition57ExactClusterGraphIsForest (M.layerCut layer) :=
    (definition57320ClusterGraphForest_iff (layerCut_isSingleLayerAt M layer)).mpr
      ((M.data.layerCutExactClusterGraphForest_iff M.wellFormed layer).mp forest)
  rw [moleculeComponentRecollisionNumber_eq_exactClusterSum_of_forest
    (M.layerCut layer) (layerCut_isSingleLayerAt M layer) cutForest]
  change (∑ cluster ∈ (M.layerCut layer).data.exactLayerClustersInComponent
      (M.data.layerCutSoleLayer layer)
      ((definition57320ComponentEquiv (layerCut_isSingleLayerAt M layer))
        ((definition57320ComponentEquiv (layerCut_isSingleLayerAt M layer)).symm
          (M.data.layerCutExactComponentEquiv M.wellFormed layer component))),
    (M.layerCut layer).data.exactLayerClusterRecollisionNumber (M.layerCut layer).wellFormed
      (M.data.layerCutSoleLayer layer) cluster) = _
  rw [Equiv.apply_symm_apply]
  calc
    _ = ∑ cluster : {cluster // cluster ∈
          (M.data.layerCutMoleculeData M.wellFormed layer).exactLayerClustersInComponent
            (M.data.layerCutSoleLayer layer)
            (M.data.layerCutExactComponentEquiv M.wellFormed layer component)},
        (M.data.layerCutMoleculeData M.wellFormed layer).exactLayerClusterRecollisionNumber
          (M.data.layerCutMoleculeData_wellFormed M.wellFormed layer)
          (M.data.layerCutSoleLayer layer) cluster.1 :=
      (Finset.sum_coe_sort _ _).symm
    _ = ∑ cluster : {cluster // cluster ∈ M.data.exactLayerClustersInComponent layer component},
        M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster.1 := by
      symm
      apply Fintype.sum_equiv
        (M.data.layerCutExactClustersInComponentEquiv M.wellFormed layer component)
      intro cluster
      exact M.data.layerCutExactClusterRecollisionNumber_map M.wellFormed layer cluster.1
    _ = _ := Finset.sum_coe_sort _ _

end

end Boltzmann.HardSphere
