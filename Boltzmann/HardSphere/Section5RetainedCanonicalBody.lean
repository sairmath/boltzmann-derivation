module

public import Boltzmann.HardSphere.Section5RetainedCanonicalContacts

/-!
# The retained molecule's BODY factor on the original component indices

The exact retained-cluster equivalence restricts the original creation-trace
component enumeration. All BODY events use the already proved actual
restricted-cluster comparison, including atom-free and empty cases.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)

/-- The reconstruction and creation-chain cluster readers name the same
original C component, using the published actual line transport. -/
theorem sourceOriginal_clusterComponent_read
    (cluster : Definition57ExactCluster (sourceOriginalOneLayer split).molecule) :
    definition510CreationTrace_clusterComponentEquiv (sourceOriginalOneLayer split) split.trace cluster =
      split.trace.baseClusterEquivTargetDeletedCluster.symm cluster := by
  obtain ⟨line, rfl⟩ := (sourceOriginalOneLayer split).molecule.exists_line_deletedClusterOfLine cluster
  have read := split.trace.allODeletion.terminalComponentEquiv_deletedClusterOfLine line
  change definition510CreationTrace_clusterComponentEquiv (sourceOriginalOneLayer split) split.trace
    ((sourceOriginalOneLayer split).molecule.data.incidence.deletedClusterOfLine
      (sourceOriginalOneLayer split).molecule.wellFormed.lineEndWellFormed line) = _ at read
  have lines := split.trace.chain.toAllODeletion_lineEquiv
    (definition510Equation525PhysicalUnderlyingBase split.source.1).1.isCMolecule
  change split.trace.allODeletion.lineEquiv = split.trace.chain.lineToStartEquiv at lines
  rw [lines] at read
  exact read.trans (split.trace.baseClusterEquivTargetDeletedCluster_symm_clusterOfLine line).symm

/-- The original cluster carrier read at the actual finite component index. -/
def sourceOriginalClusterIndexEquiv :
    Definition57ExactCluster (sourceOriginalOneLayer split).molecule ≃
      Fin (definition55AmbientComponentCount (definition510Equation525PhysicalUnderlyingBase split.source.1)) :=
  (definition510CreationTrace_clusterComponentEquiv (sourceOriginalOneLayer split) split.trace).trans
    ((definition55AmbientComponentEnumeration (definition510Equation525PhysicalUnderlyingBase split.source.1)).symm.trans
      (definition46ParticleLabelEquivFin _))

/-- The printed retained component selection is exactly the original
selected cluster condition through the SAME component enumeration. -/
theorem sourceOriginalClusterIndex_mem_retained_iff
    (cluster : Definition57ExactCluster (sourceOriginalOneLayer split).molecule) :
    sourceOriginalClusterIndexEquiv split cluster ∈ sourceRetainedComponentIndices split.source ↔
      (sourceOriginalOneLayer split).molecule.data.incidence.deletedClusterToMoleculeComponent cluster ∈
        split.trace.targetRetainedComponents s_le_N := by
  let base := definition510Equation525PhysicalUnderlyingBase split.source.1
  let index := (definition55AmbientComponentEnumeration base).symm
    (definition510CreationTrace_clusterComponentEquiv (sourceOriginalOneLayer split) split.trace cluster)
  have indexMember : sourceOriginalClusterIndexEquiv split cluster ∈ sourceRetainedComponentIndices split.source ↔
      index ∈ definition510RetainedComponentLabelSet base s_le_N
        (definition55CanonicalIndexedComponentFamily base) split.source.2.1 := by
    change (definition46ParticleLabelEquivFin _) index ∈
      Finset.map (definition46ParticleLabelEquivFin _).toEmbedding _ ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨other, member, equal⟩
      have same : other = index := (definition46ParticleLabelEquivFin _).injective equal
      exact same ▸ member
    · intro member
      exact ⟨index, member, rfl⟩
  rw [indexMember, definition510_memRetainedComponentLabelSet_iff]
  change definition55AmbientComponentEnumeration base index ∈
      (definition510RootedTruncatedPenroseData base s_le_N).rootedComponentUnion split.source.2.1.1 ↔ _
  dsimp only [index]
  rw [Equiv.apply_symm_apply, sourceOriginal_clusterComponent_read split]
  exact (split.trace.mem_targetRetainedDeletedClusters_iff_base_mem_rootedComponentUnion s_le_N cluster).symm.trans
    (split.trace.mem_targetRetainedDeletedClusters_iff s_le_N cluster)

/-- Original selected clusters and actual retained component indices are
equivalent, rather than counted with an additional multiplicity. -/
def sourceOriginalSelectedClusterIndexEquiv :
    ComponentRestrictionDeletedCluster (sourceOriginalOneLayer split).molecule.data
        (split.trace.targetRetainedComponents s_le_N) ≃
      {index // index ∈ sourceRetainedComponentIndices split.source} :=
  Equiv.subtypeEquiv (sourceOriginalClusterIndexEquiv split)
    (fun cluster => (sourceOriginalClusterIndex_mem_retained_iff split cluster).symm)

/-- Original reconstructed clusters are the SAME canonical original
component molecules under the retained index reader. -/
theorem sourceOriginal_reconstruction_eq_component
    (cluster : Definition57ExactCluster (sourceOriginalOneLayer split).molecule) :
    definition57ExactClusterReconstructionMolecule (sourceOriginalOneLayer split) split.trace.allODeletedCMolecule
        cluster (definition510CreationTrace_labelBounds (sourceOriginalOneLayer split) split.trace)
        (sourceOriginalOneLayer split).molecule.labels.injective =
      (definition55CanonicalIndexedComponentFamily (definition510Equation525PhysicalUnderlyingBase split.source.1)).componentAtFin
        (sourceOriginalClusterIndexEquiv split cluster) := by
  erw [definition510CreationTrace_reconstructionMolecule_eq (sourceOriginalOneLayer split) split.trace cluster]
  change definition55CanonicalComponentMolecule _ _ =
    definition55CanonicalComponentMolecule _ (definition55AmbientComponentEnumeration _
      ((definition46ParticleLabelEquivFin _).symm
        ((definition46ParticleLabelEquivFin _) ((definition55AmbientComponentEnumeration _).symm _))))
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d N)

/-- The retained molecule's own complete BODY product is precisely the
original retained component product, pointwise on every physical input. -/
theorem retainedCanonical_body_eq_original :
    clusterSupportIndicator (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
        hd positive parameters.Lambda parameters.Gamma tau.1 initial =
      ∏ index ∈ sourceRetainedComponentIndices split.source,
        sourceComponentBodyFactor hd positive tau split.source index initial := by
  rw [restrictedActualClusterSupport_eq (sourceOriginalOneLayer split)
    (split.trace.targetRetainedComponents s_le_N) split.trace.allODeletedCMolecule
    (retainedCanonicalDeletion split) (definition510CreationTrace_labelBounds (sourceOriginalOneLayer split) split.trace)]
  rw [← Finset.prod_coe_sort (sourceRetainedComponentIndices split.source)]
  apply Fintype.prod_equiv (sourceOriginalSelectedClusterIndexEquiv split)
  intro cluster
  rw [sourceOriginal_reconstruction_eq_component split cluster.1]
  rfl

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
