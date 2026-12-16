module

public import Boltzmann.Molecule.Cutting.ToyLayerChainExactF
public import Boltzmann.Molecule.Cutting.ToyLayerEntryCycleOutside
public import Boltzmann.Molecule.CMoleculeCSkeleton

/-!
# Uniform exact-cluster recollision bounds for the chain diagnostic

Each actual exact layer-cluster graph embeds into the original layer bond
forest using the existing C-skeleton/raw-bond equivalence. This proves its
recollision number is zero directly, including C-empty clusters, without
inferring an individual rank from a sum. Consequently the diagnostic's
recollision cap can be fixed at zero for all sizes. The remaining finite
caps still depend on the diagnostic; no physical parameter or support
realization is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.Combinatorics

noncomputable section

/-- Every exact cluster of a C-molecule's forest layer is itself a forest,
via the actual C-atom inclusion and the existing raw bond identity map. -/
theorem toy_exactLayerCluster_forest_of_layer_forest
    (data : MoleculeData) (h : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (layer : AtomLayer data.layers.bounds)
    (hforest : (data.incidence.inducedBondMultigraph orientation (data.layers.atomsAt layer)).IsForest)
    (cluster : data.ExactLayerCluster layer) :
    (data.exactLayerClusterBondMultigraph h layer cluster).IsForest := by
  classical
  let M := data.incidence
  let toBond := hC.cSkeletonBondEquivBondEdge h.linePathWellFormed
  have endpoints (bond : data.LayerCSkeletonBond h layer) :
      orientation.parentAtom (toBond bond.1) =
          (data.layerCSkeletonBondUpperEndpoint h layer bond).1.1 ∧
      orientation.childAtom (toBond bond.1) =
          (data.layerCSkeletonBondLowerEndpoint h layer bond).1.1 := by
    have hlower := (M.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondLowerCAtom_mem h layer bond)
    have hupper := (M.mem_cAtomsAtEdgeSide _ _ _).mp
      (data.layerCSkeletonBondUpperCAtom_mem h layer bond)
    rw [hC.orientedCSkeletonEdge_firstEdge h.linePathWellFormed] at hlower
    rw [hC.orientedCSkeletonEdge_lastEdge h.linePathWellFormed] at hupper
    have hends := orientation.parentVia_endpoints (toBond bond.1)
    exact ⟨h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide hends.2.1 hupper,
      h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide hends.2.2 hlower⟩
  let vertices : data.ExactLayerClusterCAtom h layer cluster ↪ M.AtomIn (data.layers.atomsAt layer) :=
    ⟨fun atom => ⟨atom.1.1.1, (data.layers.mem_atomsAt layer _).mpr atom.1.2⟩,
      fun _ _ heq => Subtype.ext (Subtype.ext (Subtype.ext
        (congrArg (fun atom : M.AtomIn (data.layers.atomsAt layer) => atom.1) heq)))⟩
  let edges : data.ExactLayerClusterBond h layer cluster ↪ M.BondIn orientation (data.layers.atomsAt layer) :=
    ⟨fun bond => ⟨toBond bond.1.1, (M.mem_bondsWithin orientation _ _).mpr ⟨by
        rw [(endpoints bond.1).1]
        exact (data.layers.mem_atomsAt layer _).mpr (data.layerCSkeletonBondUpperEndpoint h layer bond.1).2,
      by
        rw [(endpoints bond.1).2]
        exact (data.layers.mem_atomsAt layer _).mpr (data.layerCSkeletonBondLowerEndpoint h layer bond.1).2⟩⟩,
      fun _ _ heq => Subtype.ext (Subtype.ext (toBond.injective (congrArg Subtype.val heq)))⟩
  apply FiniteUndirectedMultigraph.toy_isForest_of_embeddings
    (data.exactLayerClusterBondMultigraph h layer cluster)
    (M.inducedBondMultigraph orientation (data.layers.atomsAt layer)) vertices edges
  · intro bond
    change Sym2.mk _ _ = Sym2.map vertices (Sym2.mk _ _)
    rw [Sym2.map_mk]
    apply Sym2.eq_iff.mpr
    right
    constructor
    · exact Subtype.ext (endpoints bond.1).1
    · exact Subtype.ext (endpoints bond.1).2
  · exact hforest

/-- Every individual exact cluster has zero recollision number in a
C-molecule's forest layer. The statement includes C-empty line clusters. -/
theorem toy_exactLayerCluster_recollision_zero_of_layer_forest
    (data : MoleculeData) (h : data.WellFormed) (hC : data.incidence.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (layer : AtomLayer data.layers.bounds)
    (hforest : (data.incidence.inducedBondMultigraph orientation (data.layers.atomsAt layer)).IsForest)
    (cluster : data.ExactLayerCluster layer) :
    data.exactLayerClusterRecollisionNumber h layer cluster = 0 :=
  (data.exactLayerClusterBondMultigraph h layer cluster).circuitRank_eq_zero_iff_isForest.mpr
    (data.toy_exactLayerCluster_forest_of_layer_forest h hC orientation layer hforest cluster)

end
end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

/-- Every exact cluster in every diagnostic layer has recollision number
zero, uniformly in the size of the chain. -/
theorem exact_cluster_recollision_zero (n : ℕ) (hn : 0 < n)
    (layer : AtomLayer bounds) (cluster : (moleculeData n).ExactLayerCluster layer) :
    (moleculeData n).exactLayerClusterRecollisionNumber (wellFormed n hn) layer cluster = 0 :=
  (moleculeData n).toy_exactLayerCluster_recollision_zero_of_layer_forest
    (wellFormed n hn) (cmolecule n) (orientation n) layer (layer_forest n layer) cluster

/-- The exact finite F parameter record may use any prescribed natural
recollision cap, including zero, uniformly in n. Its other finite caps
remain chosen separately for each chain. -/
theorem exactF_parameters_exist_with_recollisionCap
    (n : ℕ) (hn : 0 < n) (gamma : ℕ) :
    ∃ parameters : MoleculeData.Definition320Parameters,
      parameters.recollisionCap = gamma ∧
      MoleculeData.ExactIsFRepresentative parameters (labeled n hn) := by
  obtain ⟨parameters, hF⟩ := exactF_parameters_exist n hn
  let chosen := { parameters with recollisionCap := gamma }
  refine ⟨chosen, rfl, hF.1, hF.2.1, hF.2.2.1, ?_, hF.2.2.2.2.1,
    hF.2.2.2.2.2.1, hF.2.2.2.2.2.2⟩
  intro layer
  have hA := hF.2.2.2.1 layer
  refine ⟨hA.1, hA.2.1, ?_⟩
  intro cluster
  refine ⟨(hA.2.2 cluster).1, ?_⟩
  change (moleculeData n).exactLayerClusterRecollisionNumber (wellFormed n hn) layer cluster ≤ (gamma : ℤ)
  rw [exact_cluster_recollision_zero n hn layer cluster]
  exact Nat.cast_nonneg gamma

end
end Boltzmann.Molecule.ToyLayerChainFixture
