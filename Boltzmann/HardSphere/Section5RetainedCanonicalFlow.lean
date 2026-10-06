module

public import Boltzmann.HardSphere.Section5RetainedCanonicalBody

/-!
# The retained actual partial product on the original geometric components

The full restricted-cluster isomorphism identifies the actual particle sets.
The existing component history comparison is applied only to retained BODY
events. Discarded component events are never assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- Every actual retained cluster has one original retained component index. -/
def retainedCanonicalClusterIndexEquiv :
    Definition57ExactCluster (retainedCanonicalOneLayer split).molecule ≃
      {index // index ∈ sourceRetainedComponentIndices split.source} :=
  (canonicalComponentRestrictionRealization (sourceOriginalOneLayer split).molecule.wellFormed
    (split.trace.targetRetainedComponents s_le_N)).deletedClusterEquivSelectedSource.trans
      (sourceOriginalSelectedClusterIndexEquiv split)

/-- The retained cluster has exactly the original component's physical particles. -/
theorem retainedCanonical_clusterParticleSet
    (cluster : Definition57ExactCluster (retainedCanonicalOneLayer split).molecule) :
    ((retainedCanonicalBoundary split).clusters.molecule cluster).particleSet =
      ((definition55CanonicalIndexedComponentFamily
        (definition510Equation525PhysicalUnderlyingBase split.source.1)).componentAtFin
          (retainedCanonicalClusterIndexEquiv split cluster).1).particleSet := by
  have same := section5ParticleSet_eq_of_labelMap
    (first := (retainedCanonicalBoundary split).clusters.molecule cluster)
    (second := definition57ExactClusterReconstructionMolecule (sourceOriginalOneLayer split)
      split.trace.allODeletedCMolecule
      (restrictedActualCluster (sourceOriginalOneLayer split) (split.trace.targetRetainedComponents s_le_N) cluster)
      (definition510CreationTrace_labelBounds (sourceOriginalOneLayer split) split.trace)
      (sourceOriginalOneLayer split).molecule.labels.injective)
    (restrictedActualClusterDataIso (sourceOriginalOneLayer split) (split.trace.targetRetainedComponents s_le_N)
      split.trace.allODeletedCMolecule (retainedCanonicalDeletion split) cluster)
    (restrictedActualClusterDataIso_particleLabel (sourceOriginalOneLayer split)
      (split.trace.targetRetainedComponents s_le_N) split.trace.allODeletedCMolecule
      (retainedCanonicalDeletion split) cluster
      (definition510CreationTrace_labelBounds (sourceOriginalOneLayer split) split.trace))
  rw [sourceOriginal_reconstruction_eq_component split] at same
  exact same.symm

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- On the retained BODY support alone, its actual ambient partial product
equals the original retained geometric subproduct, on the whole closed interval. -/
theorem ae_retainedCanonical_partialProduct_eq_sourceGeometric :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      clusterSupportIndicator (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
        hd positive parameters.Lambda parameters.Gamma tau.1 initial ≠ 0 →
      ∀ query ≤ tau.1,
        ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma
            (definition57PhysicalClusterSubsets (retainedCanonicalOneLayer split)
              (retainedCanonicalBoundary split)) query initial =
          sourceRetainedGeometricFlow hd positive tau split.source query initial := by
  let family := definition55CanonicalIndexedComponentFamily
    (definition510Equation525PhysicalUnderlyingBase split.source.1)
  let subsets := definition57PhysicalClusterSubsets (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
  have comparisons := ae_all_iff.mpr (fun index =>
    ae_componentPartialTrajectory_eq_geometricTrajectory hd positive tau
      (family.componentAtFin index) parameters.Lambda parameters.Gamma (by have := split.two_le_Lambda; omega))
  filter_upwards [comparisons] with initial factors
  intro active query bounded
  have retainedBody := retainedCanonical_body_eq_original split hd positive tau initial
  rw [retainedBody] at active
  funext label
  have covered : label ∈ Finset.univ.biUnion family.particleSubsets.subset := by
    rw [family.particleSubsets_cover]
    exact Finset.mem_univ _
  obtain ⟨index, _, member⟩ := Finset.mem_biUnion.mp covered
  by_cases selected : index ∈ sourceRetainedComponentIndices split.source
  · let cluster := (retainedCanonicalClusterIndexEquiv split).symm ⟨index, selected⟩
    let localIndex := (Fintype.equivFin (Definition57ExactCluster (retainedCanonicalOneLayer split).molecule)) cluster
    have sets : subsets.subset localIndex = (family.componentAtFin index).particleSet := by
      change ((retainedCanonicalBoundary split).clusters.molecule
        ((Fintype.equivFin _).symm ((Fintype.equivFin _) cluster))).particleSet = _
      rw [Equiv.symm_apply_apply, retainedCanonical_clusterParticleSet split]
      have sameIndex := congrArg Subtype.val
        ((retainedCanonicalClusterIndexEquiv split).apply_symm_apply ⟨index, selected⟩)
      exact congrArg (fun i => (family.componentAtFin i).particleSet) sameIndex
    have localMember : label ∈ subsets.subset localIndex := sets.symm ▸ member
    have event : actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
        (family.componentAtFin index) initial := by
      have nonzero := (Finset.prod_ne_zero_iff.mp active) index selected
      unfold sourceComponentBodyFactor at nonzero
      split_ifs at nonzero with event
      · exact event
      · exact False.elim (nonzero rfl)
    change ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma subsets query initial label = _
    rw [ambientComposedPartialFlowMap_apply_mem hd positive parameters.Lambda parameters.Gamma subsets
      query initial localIndex label localMember]
    change _ = foldProduct hd positive tau family query
      (sourceRetainedComponentIndices split.source).toList initial label
    rw [fold_on hd positive tau family query _ (Finset.nodup_toList _) initial index
      (Finset.mem_toList.mpr selected) label member]
    obtain ⟨line, lineEq⟩ := (family.componentAtFin index).lineLabelEquiv.surjective ⟨label, member⟩
    have labelEq := congrArg Subtype.val lineEq
    change (family.componentAtFin index).particleLabel line = label at labelEq
    subst label
    rw [componentGeometricUpdate_line, factors index event query bounded]
    refine (partial_value_congr hd positive parameters.Lambda parameters.Gamma _ _ sets query initial
      ((family.componentAtFin index).particleLabel line) localMember
      ((family.componentAtFin index).particleLabel_mem line)).trans ?_
    change _ = subsetRawTrajectory hd positive parameters.Lambda parameters.Gamma
      (family.componentAtFin index).particleSet
      (definition51RestrictConfiguration (family.componentAtFin index).particleSet initial)
      query ((Fintype.equivFin _) ((family.componentAtFin index).lineLabelEquiv
        (Identity.equivFin.symm (Identity.equivFin line))))
    rw [Equiv.symm_apply_apply]
    rfl
  · have inactive : ¬ ∃ localIndex, label ∈ subsets.subset localIndex := by
      rintro ⟨localIndex, localMember⟩
      let cluster := (Fintype.equivFin (Definition57ExactCluster (retainedCanonicalOneLayer split).molecule)).symm localIndex
      have sets := retainedCanonical_clusterParticleSet split cluster
      have originalMember : label ∈ family.particleSubsets.subset
          (retainedCanonicalClusterIndexEquiv split cluster).1 := by
        change label ∈ (family.componentAtFin (retainedCanonicalClusterIndexEquiv split cluster).1).particleSet
        rw [← sets]
        exact localMember
      have same := family.particleSubsets.index_unique originalMember member
      exact selected (same ▸ (retainedCanonicalClusterIndexEquiv split cluster).2)
    change ambientComposedPartialFlowMap hd positive parameters.Lambda parameters.Gamma subsets query initial label =
      foldProduct hd positive tau family query (sourceRetainedComponentIndices split.source).toList initial label
    rw [ambientComposedPartialFlowMap, dite_eq_right inactive]
    exact (fold_outside hd positive tau family query _ initial index
      (by simpa only [Finset.mem_toList] using selected) label member).symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
