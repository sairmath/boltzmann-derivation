module

public import Boltzmann.Molecule.LayerCutExactQuotients

/-!
# Exact ownership fibers and counts for the actual temporal cut

The complete line and quotient equivalences restrict to each literal
cluster's full particle-line fiber and each complete component's full
cluster fiber.  Both maps retain the underlying actual line or cluster
equivalence in both directions.  Particle and cluster counts are transported
only after these explicit fiber equivalences, with no aggregate-to-termwise
inference and no omission of empty-line components or C-empty clusters.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- All lines owned by one original layer cluster correspond exactly to
all lines owned by its actual cut cluster. -/
def layerCutExactClusterLineEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer) :
    {line // line ∈ data.exactLayerClusterLines layer cluster} ≃
      {line // line ∈ (data.layerCutMoleculeData h layer).exactLayerClusterLines
        (data.layerCutSoleLayer layer)
        (data.layerCutExactClusterEquiv h layer cluster)} :=
  (data.layerCutExactLineEquiv h layer).subtypeEquiv
    fun line => by
      rw [mem_exactLayerClusterLines, mem_exactLayerClusterLines,
        ← layerCutExactClusterEquiv_clusterOfLine]
      exact (data.layerCutExactClusterEquiv h layer).injective.eq_iff.symm

/-- Restricting to a cluster's line fiber preserves the exact line map. -/
@[simp] theorem layerCutExactClusterLineEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer)
    (line : {line // line ∈ data.exactLayerClusterLines layer cluster}) :
    (data.layerCutExactClusterLineEquiv h layer cluster line).1 =
      data.layerCutExactLineEquiv h layer line.1 := rfl

/-- The inverse fiber map is the same complete actual line decoder. -/
@[simp] theorem layerCutExactClusterLineEquiv_symm_val (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer)
    (line : {line // line ∈
      (data.layerCutMoleculeData h layer).exactLayerClusterLines
        (data.layerCutSoleLayer layer)
        (data.layerCutExactClusterEquiv h layer cluster)}) :
    ((data.layerCutExactClusterLineEquiv h layer cluster).symm line).1 =
      (data.layerCutExactLineEquiv h layer).symm line.1 := rfl

/-- Each corresponding cluster has the same particle number, by its
explicit complete line-fiber equivalence. -/
theorem layerCutExactClusterParticleNumber_map (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (cluster : data.ExactLayerCluster layer) :
    data.exactLayerClusterParticleNumber layer cluster =
      (data.layerCutMoleculeData h layer).exactLayerClusterParticleNumber
        (data.layerCutSoleLayer layer)
        (data.layerCutExactClusterEquiv h layer cluster) := by
  classical
  simpa only [Fintype.card_coe, exactLayerClusterParticleNumber] using
    Fintype.card_congr (data.layerCutExactClusterLineEquiv h layer cluster)

/-- All clusters in one original layer component correspond exactly to
all clusters in the matching actual cut component. -/
def layerCutExactClustersInComponentEquiv (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.ExactLayerComponent layer) :
    {cluster // cluster ∈ data.exactLayerClustersInComponent layer component} ≃
      {cluster // cluster ∈
        (data.layerCutMoleculeData h layer).exactLayerClustersInComponent
          (data.layerCutSoleLayer layer)
          (data.layerCutExactComponentEquiv h layer component)} :=
  (data.layerCutExactClusterEquiv h layer).subtypeEquiv
    fun cluster => by
      rw [mem_exactLayerClustersInComponent, mem_exactLayerClustersInComponent,
        ← layerCutExactComponentEquiv_clusterOwner]
      exact (data.layerCutExactComponentEquiv h layer).injective.eq_iff.symm

/-- Restricting to a component's cluster fiber preserves the exact cluster map. -/
@[simp] theorem layerCutExactClustersInComponentEquiv_val
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (component : data.ExactLayerComponent layer)
    (cluster : {cluster // cluster ∈
      data.exactLayerClustersInComponent layer component}) :
    (data.layerCutExactClustersInComponentEquiv h layer component cluster).1 =
      data.layerCutExactClusterEquiv h layer cluster.1 := rfl

/-- The inverse restricted cluster map is the same full quotient inverse. -/
@[simp] theorem layerCutExactClustersInComponentEquiv_symm_val
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (component : data.ExactLayerComponent layer)
    (cluster : {cluster // cluster ∈
      (data.layerCutMoleculeData h layer).exactLayerClustersInComponent
        (data.layerCutSoleLayer layer)
        (data.layerCutExactComponentEquiv h layer component)}) :
    ((data.layerCutExactClustersInComponentEquiv h layer component).symm cluster).1 =
      (data.layerCutExactClusterEquiv h layer).symm cluster.1 := rfl

/-- Each corresponding component has the same number of clusters, by its
explicit complete cluster-fiber equivalence. -/
theorem layerCutExactComponentClusterNumber_map (data : MoleculeData)
    (h : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (component : data.ExactLayerComponent layer) :
    data.exactLayerComponentClusterNumber layer component =
      (data.layerCutMoleculeData h layer).exactLayerComponentClusterNumber
        (data.layerCutSoleLayer layer)
        (data.layerCutExactComponentEquiv h layer component) := by
  classical
  simpa only [Fintype.card_coe, exactLayerComponentClusterNumber] using
    Fintype.card_congr
      (data.layerCutExactClustersInComponentEquiv h layer component)

end

end Boltzmann.Molecule.MoleculeData
