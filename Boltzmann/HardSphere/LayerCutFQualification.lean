module

public import Boltzmann.HardSphere.LayerCutRootConditions
public import Boltzmann.Molecule.LayerCutClusterRecollision
public import Boltzmann.Molecule.LayerCutAuxiliaryGraph
public import Boltzmann.HardSphere.ExactDefinition57Definition320RegularFBaseBridge

/-!
# Source-exact regular representatives have qualifying actual layer cuts

Each selected layer of a genuine source-exact Definition-3.20 regular
representative gives the actual labeled temporal cut in the arbitrary-root
Definition-5.7 F carrier. The literal original cluster cap and recollision
cap are retained. Every component and cluster is covered by explicit full
carrier equivalences, including empty-line and C-empty classes; recollision
bounds use a complete cluster multigraph isomorphism, not aggregate counts.

Source: Definition 3.20(1a)--(1c), printed pages 31--32; Definition 5.7,
pages 40--42; and the correspondence following (5.88), pages 57--58.
This proves forward qualification only. It supplies neither an
unconditional source representative nor progressing, reverse reassembly,
quotient descent, finite fibers or the full equation (5.88). It does not
identify the older and newer Definition-3.20 F predicates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The selected physical layer uses exactly its original cluster cap and
the unchanged original global recollision cap. -/
def layerCutDefinition57Parameters
    (parameters : MoleculeData.Definition320Parameters) (layer : ℕ) :
    Definition57Parameters where
  Lambda := parameters.clusterCap layer
  Gamma := parameters.recollisionCap

/-- The local particle and component cap is the literal original layer cap. -/
@[simp] theorem layerCutDefinition57Parameters_lambda
    (parameters : MoleculeData.Definition320Parameters) (layer : ℕ) :
    (layerCutDefinition57Parameters parameters layer).Lambda =
      parameters.clusterCap layer := rfl

/-- The local recollision cap is unchanged. -/
@[simp] theorem layerCutDefinition57Parameters_gamma
    (parameters : MoleculeData.Definition320Parameters) (layer : ℕ) :
    (layerCutDefinition57Parameters parameters layer).Gamma =
      parameters.recollisionCap := rfl

/-- Corresponding original layer and actual Definition-5.7 clusters have
equal integer recollision numbers, through both complete carrier bridges. -/
theorem layerCutDefinition57ClusterRecollisionNumber_map
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (cluster : M.data.ExactLayerCluster layer) :
    M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster =
      definition57ExactClusterRecollisionNumber (M.layerCut layer)
        (layerCutDefinition57ClusterEquiv M layer cluster) := by
  rw [definition57320ClusterRecollisionNumber_map (layerCut_isSingleLayerAt M layer)]
  change _ = (M.layerCut layer).data.exactLayerClusterRecollisionNumber
    (M.layerCut layer).wellFormed (M.layerCut layer).data.layers.bounds.top
    ((definition57320ClusterEquiv (layerCut_isSingleLayerAt M layer))
      ((definition57320ClusterEquiv (layerCut_isSingleLayerAt M layer)).symm
        (M.data.layerCutExactClusterEquiv M.wellFormed layer cluster)))
  rw [Equiv.apply_symm_apply]
  exact M.data.layerCutExactClusterRecollisionNumber_map M.wellFormed layer cluster

/-- The complete per-cluster bounds of original Clause (1a) hold for EVERY
cluster of the actual one-layer cut, with the original numerical caps. -/
theorem layerCut_clusterBounds_of_clauseA
    (parameters : MoleculeData.Definition320Parameters) (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (clause : MoleculeData.ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer) :
    Definition57ExactEveryClusterWithinBounds
      (layerCutDefinition57Parameters parameters layer.1) (M.layerCut layer) := by
  intro cluster
  obtain ⟨original, rfl⟩ := (layerCutDefinition57ClusterEquiv M layer).surjective cluster
  change definition57ExactClusterParticleNumber (M.layerCut layer)
      (layerCutDefinition57ClusterEquiv M layer original) ≤
        parameters.clusterCap layer.1 ∧
    definition57ExactClusterRecollisionNumber (M.layerCut layer)
      (layerCutDefinition57ClusterEquiv M layer original) ≤
        (parameters.recollisionCap : ℤ)
  rw [← layerCutDefinition57ClusterParticleNumber_map,
    ← layerCutDefinition57ClusterRecollisionNumber_map]
  exact clause.2.2 original

/-- The actual one-layer Definition-5.7 auxiliary graph is a forest exactly
when the original selected-layer auxiliary multigraph is a forest. -/
theorem layerCut_definition57ClusterGraphForest_iff
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :
    Definition57ExactClusterGraphIsForest (M.layerCut layer) ↔
      M.data.ExactLayerClusterGraphIsForest M.wellFormed layer := by
  rw [definition57320ClusterGraphForest_iff (layerCut_isSingleLayerAt M layer)]
  exact (M.data.layerCutExactClusterGraphForest_iff M.wellFormed layer).symm

/-- Every actual cut of a genuine source-exact regular representative is
qualified in the ORIGINAL arbitrary-root Definition-5.7 F predicate.
The root set is the literal image of original selected crossing lines;
there is no initial-segment relabeling and no target qualification premise. -/
theorem layerCut_isDefinition57ExactFAtRoot_of_exactF
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    Definition57ExactIsFRepresentativeAtRoot
      (layerCutDefinition57Parameters parameters layer.1) layer.1
      ((M.data.layers.linesCrossingAt layer).image M.labels)
      (M.layerCut layer) := by
  refine ⟨⟨?_, layerCut_isSingleLayerAt M layer, M.layerCut_rootLabelSet layer,
    layerCut_componentsContainRoot_of_exactF M representative layer,
    layerCut_clusterBounds_of_clauseA parameters M layer
      (representative.2.2.2.1 layer), ?_⟩, ?_⟩
  · rw [← representative.1]
    exact layer.lower_le
  · exact (layerCut_definition57ClusterGraphForest_iff M layer).mpr
      (representative.2.2.2.2.2.1.1 layer)
  · exact (layerCut_numericBounds_of_clauseA parameters M layer
      (representative.2.2.2.1 layer)).1

/-- The actual labeled temporal cut, now in its fully qualified
arbitrary-root regular carrier. Existence remains conditional on the
displayed genuine original source-exact representative. -/
def layerCutDefinition57ExactFAtRoot
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    Definition57ExactFAtRoot
      (layerCutDefinition57Parameters parameters layer.1) layer.1
      ((M.data.layers.linesCrossingAt layer).image M.labels) :=
  ⟨M.layerCut layer, layerCut_isDefinition57ExactFAtRoot_of_exactF
    M representative layer⟩

/-- Qualification does not change the actual cut molecule or its labels. -/
@[simp] theorem layerCutDefinition57ExactFAtRoot_val
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative parameters M)
    (layer : AtomLayer M.data.layers.bounds) :
    (layerCutDefinition57ExactFAtRoot M representative layer).1 =
      M.layerCut layer := rfl

end

end Boltzmann.HardSphere
