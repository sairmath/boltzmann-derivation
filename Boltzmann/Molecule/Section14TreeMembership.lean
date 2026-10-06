module

public import Boltzmann.Molecule.Section14TreeAuxiliaryForest

/-!
# Section 14.1: a small original single-layer tree belongs to T

Produce every exact Definition 3.20 T clause from the original single layer,
no initial links, one labeled root, complete connectivity, rho=0 and the
printed strict total-particle cutoff. Cluster particle and cluster counts
are bounded using their actual finite line fibers. Cluster recollision and
auxiliary forests use the preceding original-tree producers. Clause (1b)
uses the existing canonical single-layer component bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Boltzmann.Combinatorics

noncomputable section

private theorem exact_layer_line_card_le (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    Fintype.card (data.ExactLayerLine layer) ≤ data.incidence.lineCount := by
  have bound := Fintype.card_le_of_injective
    (fun line : data.ExactLayerLine layer => line.1) Subtype.val_injective
  simpa only [Identity.card] using bound

private theorem exact_layer_cluster_card_le (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) :
    Fintype.card (data.ExactLayerCluster layer) ≤ data.incidence.lineCount := by
  have onto : Function.Surjective (data.exactLayerClusterOfLine layer) := by
    intro cluster
    refine Quotient.inductionOn cluster ?_
    intro line
    exact ⟨line, rfl⟩
  exact (Fintype.card_le_of_surjective _ onto).trans (exact_layer_line_card_le data layer)

private theorem bottom_link_forest_of_no_links (M : LabeledMolecule)
    (noLinks : M.data.incidence.linkCount = 0) :
    M.data.BottomInitialLinkGraphIsForest M.wellFormed := by
  letI : IsEmpty M.data.incidence.Link := Fintype.card_eq_zero_iff.mp (by
    simpa only [Identity.card] using noLinks)
  let graph := M.data.bottomInitialLinkMultigraph M.wellFormed
  change Function.Bijective graph.rootedForestMap
  refine ⟨graph.rootedForestMap_injective, ?_⟩
  intro entry
  rcases entry with link | component
  · exact isEmptyElim link
  · have owner : graph.componentOf (graph.componentRepresentative component) = component :=
      Quotient.out_eq component
    have representative : graph.componentRepresentative component =
        graph.vertexComponentRepresentative (graph.componentRepresentative component) := by
      simp only [FiniteUndirectedMultigraph.vertexComponentRepresentative, owner]
    refine ⟨graph.componentRepresentative component, ?_⟩
    rw [graph.rootedForestMap_of_representative _ representative, owner]

/-- Every original single-layer rooted tree below the printed particle
cutoff satisfies the full exact T predicate. No target cluster bound,
forest, T membership or particle-count identity is supplied. -/
theorem section14_tree_is_exact_T (parameters : MoleculeData.Definition320TParameters)
    (M : LabeledMolecule)
    (lower : M.data.layers.bounds.ellLo = parameters.ell)
    (upper : M.data.layers.bounds.ellHi = parameters.ell)
    (noLinks : M.data.incidence.linkCount = 0)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.data.incidence.lineCount < parameters.clusterCap) :
    MoleculeData.ExactIsTRepresentative parameters M := by
  have singleLayer := lower.trans upper.symm
  refine ⟨lower, upper, noLinks, uniqueRoot, ?_, ?_,
    section14_single_layer_tree_exact_auxiliary_forest M singleLayer
      (M.section14RootLine uniqueRoot) connected rhoZero,
    bottom_link_forest_of_no_links M noLinks⟩
  · refine ⟨uniqueRoot.topLayerCrossingCard_le_particleCap parameters, ?_, ?_⟩
    · intro component
      exact ((Finset.card_le_univ _).trans
        (exact_layer_cluster_card_le M.data M.data.layers.bounds.top)).trans_lt particleCap
    · intro cluster
      refine ⟨((Finset.card_le_univ _).trans
        (exact_layer_line_card_le M.data M.data.layers.bounds.top)).trans particleCap.le, ?_⟩
      rw [section14_single_layer_tree_cluster_rank_zero M.data M.wellFormed singleLayer rhoZero]
      exact_mod_cast Nat.zero_le parameters.recollisionCap
  · apply (HardSphere.definition57320ComponentsContainRoot_iff_clauseB
      (show HardSphere.Definition57IsSingleLayerAt parameters.ell M from ⟨lower, upper⟩)).mp
    intro component
    refine ⟨M.section14RootLine uniqueRoot, M.section14RootLine_isRoot uniqueRoot, ?_⟩
    have edgeOwner := M.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
      M.wellFormed.linePathWellFormed _ component.out rfl
    exact (connected _).trans (edgeOwner.symm.trans (Quotient.out_eq component))

end

end Boltzmann.Molecule
