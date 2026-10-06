module

public import Boltzmann.HardSphere.Section5RestrictedActualClusters
public import Boltzmann.HardSphere.ComponentRestrictionClusterDeletedEdges
public import Boltzmann.HardSphere.Definition57DisjointUnionDeletedEdge

/-!
# Original owned-edge readers for actual restricted clusters

The published restricted-deletion comparison supplies raw ancestry. The
existing source-to-target reconstruction law then identifies the entire
owned maximal segment, including independently chosen representatives.
This is the same argument used by the Definition-5.14 reconstruction reader,
applied directly to actual canonical carriers without total-dynamics data.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

variable {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (selected : Finset M.molecule.data.incidence.MoleculeComponent)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (localDeletion : AllODeletedCMolecule (restrictedActualOneLayer M selected).molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)

/-- The original canonical carrier used for actual event comparison. -/
abbrev restrictedActualGlobalBoundary :=
  definition57ExactCanonicalCarrierBoundary_of_labels M globalDeletion bounds M.molecule.labels.injective

/-- The independently deleted local canonical carrier, with inherited labels. -/
abbrev restrictedActualLocalBoundary :=
  definition57ExactCanonicalCarrierBoundary_of_labels (restrictedActualOneLayer M selected)
    localDeletion (restrictedActual_labelBounds M selected bounds)
    (restrictedActualOneLayer M selected).molecule.labels.injective

variable (cluster : Definition57ExactCluster (restrictedActualOneLayer M selected).molecule)

/-- The same full comparison preserves the complete original owned edge. -/
theorem restrictedActualClusterDataIso_deletedEdge_source
    (edge : (definition57ExactClusterReconstructionData (restrictedActualOneLayer M selected)
      localDeletion cluster).incidence.Edge) :
    ((restrictedActualGlobalBoundary M globalDeletion bounds).clusters.realizes
        (restrictedActualCluster M selected cluster)).deletedEdgeEquiv
      ((definition57ExactClusterReconstructionData M globalDeletion
          (restrictedActualCluster M selected cluster)).incidence.maximalOvSegmentOf
        ((restrictedActualClusterDataIso M selected globalDeletion localDeletion cluster).incidenceIso.edgeEquiv edge)) =
      definition57ExactClusterDeletedEdgeEquivSelectedSource
        (source := M) (target := restrictedActualOneLayer M selected)
        (canonicalComponentRestrictionRealization M.molecule.wellFormed selected) cluster
        (((restrictedActualLocalBoundary M selected localDeletion bounds).clusters.realizes cluster).deletedEdgeEquiv
          ((definition57ExactClusterReconstructionData (restrictedActualOneLayer M selected)
            localDeletion cluster).incidence.maximalOvSegmentOf edge)) := by
  let localR := (restrictedActualLocalBoundary M selected localDeletion bounds).clusters.realizes cluster
  let originalR := (restrictedActualGlobalBoundary M globalDeletion bounds).clusters.realizes
    (restrictedActualCluster M selected cluster)
  let restriction := canonicalComponentRestrictionRealization M.molecule.wellFormed selected
  let localSegment := localR.deletedEdgeEquiv
    ((definition57ExactClusterReconstructionData (restrictedActualOneLayer M selected)
      localDeletion cluster).incidence.maximalOvSegmentOf edge)
  let sourceSegment := definition57ExactClusterDeletedEdgeEquivSelectedSource
    (source := M) (target := restrictedActualOneLayer M selected) restriction cluster localSegment
  have decoded_mem :
      (restriction.edgeEquiv.symm (Classical.choose localSegment.1.nonempty)).1 ∈ sourceSegment.1.1 := by
    have segment : sourceSegment.1 = M.molecule.data.incidence.maximalOvSegmentOf
        (restriction.edgeEquiv.symm (Classical.choose localSegment.1.nonempty)).1 :=
      restriction.cSkeletonEdgeMapSelectedSource_eq_maximalOvSegmentOf_of_mem
        localSegment.1 (Classical.choose_spec localSegment.1.nonempty)
    rw [segment]
    exact M.molecule.data.incidence.mem_maximalOvSegmentOf _
  have ancestry : (localR.targetEdgeEquiv edge).1 =
      definition57AllODeletionEdgeMap localDeletion.deletion (Classical.choose localSegment.1.nonempty) :=
    (congrArg Subtype.val (localR.targetEdgeEquiv_source edge)).trans
      (localR.sourceDeletedEdgeTargetEquiv_map localSegment)
  apply originalR.sourceDeletedEdgeTargetEquiv.injective
  apply Subtype.ext
  change (originalR.sourceDeletedEdgeTargetEquiv
    (originalR.deletedEdgeEquiv
      ((definition57ExactClusterReconstructionData M globalDeletion
        (restrictedActualCluster M selected cluster)).incidence.maximalOvSegmentOf
        ((restrictedActualClusterDataIso M selected globalDeletion localDeletion cluster).incidenceIso.edgeEquiv edge)))).1 =
    (originalR.sourceDeletedEdgeTargetEquiv sourceSegment).1
  exact (congrArg Subtype.val (originalR.targetEdgeEquiv_source _)).symm.trans
    ((restrictedActualClusterDataIso_edge_source M selected globalDeletion localDeletion cluster
      (Classical.choose localSegment.1.nonempty) edge ancestry).trans
      ((definition57AllODeletionEdgeMap_eq_of_mem_maximalOvSegment globalDeletion sourceSegment.1
        decoded_mem (Classical.choose_spec sourceSegment.1.nonempty)).trans
        (originalR.sourceDeletedEdgeTargetEquiv_map sourceSegment).symm))

/-- Matching owned segments identify the actual reconstructed raw edge;
the conclusion uses the full edge map, not just its particle-line label. -/
theorem restrictedActualClusterDataIso_rawEdge_eq
    (localEdge : (definition57ExactClusterReconstructionData (restrictedActualOneLayer M selected)
      localDeletion cluster).incidence.Edge)
    (originalEdge : (definition57ExactClusterReconstructionData M globalDeletion
      (restrictedActualCluster M selected cluster)).incidence.Edge)
    (presentation :
      ((restrictedActualGlobalBoundary M globalDeletion bounds).clusters.realizes
          (restrictedActualCluster M selected cluster)).deletedEdgeEquiv
        ((definition57ExactClusterReconstructionData M globalDeletion
          (restrictedActualCluster M selected cluster)).incidence.maximalOvSegmentOf originalEdge) =
        definition57ExactClusterDeletedEdgeEquivSelectedSource
          (source := M) (target := restrictedActualOneLayer M selected)
          (canonicalComponentRestrictionRealization M.molecule.wellFormed selected) cluster
          (((restrictedActualLocalBoundary M selected localDeletion bounds).clusters.realizes cluster).deletedEdgeEquiv
            ((definition57ExactClusterReconstructionData (restrictedActualOneLayer M selected)
              localDeletion cluster).incidence.maximalOvSegmentOf localEdge))) :
    originalEdge =
      (restrictedActualClusterDataIso M selected globalDeletion localDeletion cluster).incidenceIso.edgeEquiv localEdge := by
  let originalR := (restrictedActualGlobalBoundary M globalDeletion bounds).clusters.realizes
    (restrictedActualCluster M selected cluster)
  apply originalR.targetEdgeEquiv.injective
  rw [originalR.targetEdgeEquiv_source, originalR.targetEdgeEquiv_source]
  apply congrArg originalR.sourceDeletedEdgeTargetEquiv
  exact presentation.trans
    (restrictedActualClusterDataIso_deletedEdge_source M selected globalDeletion localDeletion bounds cluster localEdge).symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
