module

public import Boltzmann.Estimates.Prop1213ActualIntrinsicThinCount
public import Boltzmann.Molecule.Cutting.LayerSelection

/-!
# Physical layer rank equality through the actual deletion prefix

Under the original auxiliary forest, a physical layer's rank is exactly
the sum of its exact cluster ranks. Prove this via its actual temporal
cut, then use the SAME prefix's cluster equivalence and pointwise rank
transport. Complete components may split while the total rank stays fixed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped BigOperators

/-- With the genuine auxiliary forest, the complete exact-cluster sum
is the original raw physical layer's integer recollision number. -/
theorem q1213_physical_recollision_eq_cluster_sum
    (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) =
      ∑ cluster : M.data.ExactLayerCluster layer,
        M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster := by
  classical
  let cut := M.layerCut layer
  let sole := M.data.layerCutSoleLayer layer
  have cutForest : Definition57ExactClusterGraphIsForest cut :=
    (definition57320ClusterGraphForest_iff (layerCut_isSingleLayerAt M layer)).mpr
      ((M.data.layerCutExactClusterGraphForest_iff M.wellFormed layer).mp forest)
  have cutSum : (∑ cluster : cut.data.ExactLayerCluster sole,
      cut.data.exactLayerClusterRecollisionNumber cut.wellFormed sole cluster) =
        (cut.data.incidence.atomBondMultigraph cut.wellFormed.bondOrientation).circuitRank :=
    cut.data.sum_exactCluster_rank_eq_atomBond_of_forest cut.wellFormed sole (fun _ => rfl) cutForest
  have layerSum : (∑ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster) =
        ∑ cluster : cut.data.ExactLayerCluster sole,
          cut.data.exactLayerClusterRecollisionNumber cut.wellFormed sole cluster := by
    apply Fintype.sum_equiv (M.data.layerCutExactClusterEquiv M.wellFormed layer)
    intro cluster
    exact M.data.layerCutExactClusterRecollisionNumber_map M.wellFormed layer cluster
  exact (ActualLayerRawRecollisionTransport.layerCut_atomBond_circuitRank_eq_original_recollisionNumber
    M.data M.wellFormed layer).symm.trans (cutSum.symm.trans layerSum.symm)

/-- Any actual prefix preserves the queried physical layer's rank when
its ORIGINAL auxiliary graph is a forest. Target forest is derived. -/
theorem q1213_actual_prefix_physical_recollision_eq
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer M.data.layers.bounds)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    N.data.incidence.recollisionNumber N.wellFormed.bondOrientation
        (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) =
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) := by
  rw [q1213_physical_recollision_eq_cluster_sum N _
    (trace.exactLayerClusterGraphIsForest_target layer forest),
    q1213_physical_recollision_eq_cluster_sum M layer forest]
  symm
  apply Fintype.sum_equiv (trace.exactLayerClusterEquiv layer)
  intro cluster
  exact (trace.exactLayerClusterRecollisionNumber_map_any layer cluster).symm

/-- The same exact physical equality gives Definition 7.1's natural
layer recollision count, with no new integer/nonnegativity assumption. -/
theorem q1213_actual_prefix_layer_recollisions_eq
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer M.data.layers.bounds)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    RawIncidence.layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation
        (AtomLayer.cast trace.bounds_eq layer) =
      RawIncidence.layerSelectionLayerRecollisions M.data.layers M.wellFormed.bondOrientation layer := by
  unfold RawIncidence.layerSelectionLayerRecollisions
  rw [q1213_actual_prefix_physical_recollision_eq M N trace layer forest]

end Boltzmann.HardSphere
