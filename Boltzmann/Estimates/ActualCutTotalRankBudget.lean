module

public import Boltzmann.Estimates.ActualAuxiliaryRankDecomposition
public import Boltzmann.Estimates.ActualLayerRecollisionBudget
public import Boltzmann.Molecule.ActualPrefixClusterRank
public import Boltzmann.Molecule.LayerCutAuxiliaryGraph
public import Boltzmann.HardSphere.LayerCutRootConditions
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# The actual post-refinement layer's original recollision budget

Locked source: arXiv:2408.07818v3, Definition 12.8 and Proposition 12.9,
proof Part 2, printed pages 137--138. The total rank of the actual temporal
cut after the same-layer O-deletion prefix is bounded by the SAME original
physical layer's recollision number. This is the total-rank input for the
positive thin-layer component-count estimate.

Derive the target auxiliary forest from the original forest and every
literal site-in-layer fact carried by the actual refining prefix. Its cut's
whole atom/bond rank is then the complete exact-cluster sum. Reindex by the
actual cut equivalence and the prefix's proved pointwise original-cluster
rank preservation, before applying the original layer-cluster sum budget.
All empty-line clusters, fixed ends, loop slots and parallel bonds remain.

No target-rank budget, successful thin-layer assignment, component-owner
correspondence, all-C target, fullness or original cluster cap is assumed.
This aggregate theorem does not infer any termwise identity from a sum and
does not assert the zero-thin-layer count or a global thin-layer assembly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics
open scoped BigOperators

noncomputable section

private theorem whole_atomBond_rank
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

private theorem prefix_exactLayer_forest
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ (layer : AtomLayer source.layers.bounds),
      trace.IsExactLayerRefining layer →
      source.ExactLayerClusterGraphIsForest trace.source_wellFormed layer →
      target.ExactLayerClusterGraphIsForest trace.target_wellFormed
        (AtomLayer.cast trace.bounds_eq layer) := by
  induction trace with
  | done _ _ =>
      intro layer _ forest
      exact forest
  | @step source middle target first rest ih =>
      intro layer refines forest
      have next := first.exactLayerClusterGraphIsForest_target layer refines.1 forest
      have final := ih (AtomLayer.cast first.bounds_eq layer) refines.2.2 next
      have sameLayer :
          AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq layer) =
            AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq layer := by
        apply Subtype.ext
        simp only [AtomLayer.val_cast]
      simpa only [sameLayer] using final

/-- The SAME actual refining prefix's final temporal cut has whole
recollision number at most the ORIGINAL physical layer's `R`. Target
forest and both complete cluster-sum identifications are proved internally;
there is no target rank/budget or all-C premise. -/
theorem layerCut_recollisionNumber_univ_le_original_of_actualRefiningPrefix
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer M.data.layers.bounds)
    (refines : trace.IsExactLayerRefining layer)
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
    prefix_exactLayer_forest trace layer refines forest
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
    exact (trace.exactLayerClusterRecollisionNumber_map layer refines cluster).symm
  calc
    _ = (cut.data.incidence.atomBondMultigraph cut.wellFormed.bondOrientation).circuitRank :=
      (whole_atomBond_rank cut.data cut.wellFormed).symm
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
