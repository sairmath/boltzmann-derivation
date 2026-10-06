module

public import Boltzmann.Molecule.ActualPrefixClusterCap
public import Boltzmann.Estimates.ActualCutTotalRankBudget
public import Boltzmann.Estimates.ActualLayerPrefixPreservation

/-!
# ORIGINAL queried-layer total rank budget after ANY actual deletion prefix

Definition 12.8 / Proposition 12.9, full statement and proof Parts 1--3,
printed137--139 of the locked arXiv:2408.07818v3 paper. The positive thin
component count needs the ORIGINAL physical-layer rho, even after the
entire actual multi-layer prefix. Such a prefix is not assumed to refine
only the queried layer.

Reuse the existing actual cut-cluster sum and original cluster-sum budget.
The original queried auxiliary forest survives ANY actual prefix; each
original exact cluster keeps its own rank by the proved arbitrary-prefix
map. Reindex those pointwise equalities before summing. All empty-line
clusters, fixed ends, actual bonds and original integer ranks remain.

No final-rho bound, target forest, component cap, thin-index assignment,
fullness, source-family or IsExactLayerRefining premise is introduced.
Global selected-fiber transport and zero/error/root conclusions are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped BigOperators

noncomputable section

private theorem c2656_whole_atomBond_rank
    (data : MoleculeData) (wf : data.WellFormed) :
    (data.incidence.atomBondMultigraph wf.bondOrientation).circuitRank =
      data.incidence.recollisionNumber wf.bondOrientation Finset.univ := by
  classical
  let h := wf.bondOrientation
  let comparison : FiniteUndirectedMultigraphIso (data.incidence.atomBondMultigraph h)
      (data.incidence.inducedBondMultigraph h Finset.univ) :=
    { vertexEquiv :=
        { toFun := fun atom => ⟨atom, Finset.mem_univ atom⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      edgeEquiv :=
        { toFun := fun bond => ⟨bond, (data.incidence.mem_bondsWithin h Finset.univ bond).mpr
            ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      endpoints_map := fun _ => rfl }
  exact comparison.circuitRank_eq.trans
    (data.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber h Finset.univ)

/-- For ANY supplied actual deletion prefix, the SAME final temporal cut
has total integer rho at most the ORIGINAL queried physical layer's rho.
Only the original auxiliary forest is supplied; the target forest and
complete cluster-rank identifications are proved internally. In particular
the entire multi-layer concatenation needs no single-layer refining proof. -/
theorem layerCut_recollisionNumber_univ_le_original_of_actualPrefix
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer M.data.layers.bounds)
    (forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.recollisionNumber
        (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.bondOrientation
        Finset.univ ≤
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer) := by
  classical
  let finalLayer := AtomLayer.cast trace.bounds_eq layer
  let cut := N.layerCut finalLayer
  let sole := N.data.layerCutSoleLayer finalLayer
  have targetForest : N.data.ExactLayerClusterGraphIsForest N.wellFormed finalLayer :=
    trace.exactLayerClusterGraphIsForest_target layer forest
  have cutForest : Definition57ExactClusterGraphIsForest cut :=
    (definition57320ClusterGraphForest_iff (layerCut_isSingleLayerAt N finalLayer)).mpr
      ((N.data.layerCutExactClusterGraphForest_iff N.wellFormed finalLayer).mp targetForest)
  have cutSum : (∑ cluster : cut.data.ExactLayerCluster sole,
      cut.data.exactLayerClusterRecollisionNumber cut.wellFormed sole cluster) =
        (cut.data.incidence.atomBondMultigraph cut.wellFormed.bondOrientation).circuitRank :=
    cut.data.sum_exactCluster_rank_eq_atomBond_of_forest
      cut.wellFormed sole (fun _ => rfl) cutForest
  have layerSum : (∑ cluster : N.data.ExactLayerCluster finalLayer,
      N.data.exactLayerClusterRecollisionNumber N.wellFormed finalLayer cluster) =
        ∑ cluster : cut.data.ExactLayerCluster sole,
          cut.data.exactLayerClusterRecollisionNumber cut.wellFormed sole cluster := by
    apply Fintype.sum_equiv (N.data.layerCutExactClusterEquiv N.wellFormed finalLayer)
    intro cluster
    exact N.data.layerCutExactClusterRecollisionNumber_map N.wellFormed finalLayer cluster
  have prefixSum : (∑ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster) =
        ∑ cluster : N.data.ExactLayerCluster finalLayer,
          N.data.exactLayerClusterRecollisionNumber N.wellFormed finalLayer cluster := by
    apply Fintype.sum_equiv (trace.exactLayerClusterEquiv layer)
    intro cluster
    exact (trace.exactLayerClusterRecollisionNumber_map_any layer cluster).symm
  calc
    _ = (cut.data.incidence.atomBondMultigraph cut.wellFormed.bondOrientation).circuitRank :=
      (c2656_whole_atomBond_rank cut.data cut.wellFormed).symm
    _ = ∑ cluster : cut.data.ExactLayerCluster sole,
        cut.data.exactLayerClusterRecollisionNumber cut.wellFormed sole cluster := cutSum.symm
    _ = ∑ cluster : N.data.ExactLayerCluster finalLayer,
        N.data.exactLayerClusterRecollisionNumber N.wellFormed finalLayer cluster := layerSum.symm
    _ = ∑ cluster : M.data.ExactLayerCluster layer,
        M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster := prefixSum.symm
    _ ≤ _ := ActualLayerRecollisionBudget.sum_exact_cluster_rank_le_original_layer_recollision
      M.data M.wellFormed layer

end
end Boltzmann.HardSphere
