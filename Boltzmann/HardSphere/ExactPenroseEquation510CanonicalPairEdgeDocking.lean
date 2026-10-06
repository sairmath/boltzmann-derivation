module

public import Boltzmann.HardSphere.ExactPenroseEquation510CanonicalReconstructionEdgeNaturality
public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterDocking

/-!
# Canonical pair-edge docking preparation

Canonical reconstructed deleted-edge naturality determines the transport of
the corresponding raw reconstructed edges: equality of the transported
maximal ov-segments reduces to equality of edges because the reconstructed
carriers are C-molecules.

This module also provides generic target-cluster casts for cluster-molecule
docking data.  These casts allow later joined-pair constructions to use either
branch of a presentation dichotomy without changing the underlying canonical
cluster docking isomorphism or its particle-set and label laws.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {N ell : ℕ}

/-- If source and target raw reconstructed edges represent corresponding
deleted edges, then the canonical reconstruction isomorphism carries the
source raw edge to the target raw edge. -/
theorem Definition57ExactCanonicalDockingWitness.reconstructionRawEdge_eq
    {globalDeletion : ∀ M : Definition57OneLayerMolecule ell,
      AllODeletedCMolecule M.molecule.data}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (witness : Definition57ExactCanonicalDockingWitness globalDeletion
      relabeling)
    (cluster : Definition57ExactCluster source.molecule)
    (sourceDeletedEdge : Definition57ExactClusterDeletedEdge source cluster)
    (sourceEdge : (definition57ExactClusterReconstructionData source
      (globalDeletion source) cluster).incidence.Edge)
    (targetEdge : (definition57ExactClusterReconstructionData target
      (globalDeletion target)
      (definition57ExactEquation510UniformClusterEquiv relabeling
        cluster)).incidence.Edge)
    (hsource :
      definition57ExactClusterReconstructionDeletedEdgeEquiv source
          (globalDeletion source) cluster
          ((definition57ExactClusterReconstructionData source
            (globalDeletion source) cluster).incidence.maximalOvSegmentOf
              sourceEdge) = sourceDeletedEdge)
    (htarget :
      definition57ExactClusterReconstructionDeletedEdgeEquiv target
          (globalDeletion target)
          (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
          ((definition57ExactClusterReconstructionData target
            (globalDeletion target)
            (definition57ExactEquation510UniformClusterEquiv relabeling
              cluster)).incidence.maximalOvSegmentOf targetEdge) =
        definition57ExactClusterDeletedEdgeEquiv
          relabeling.dataIso.incidenceIso cluster sourceDeletedEdge) :
    targetEdge =
      (witness.reconstructionDataIso cluster).incidenceIso.edgeEquiv
        sourceEdge := by
  have hdeleted :
      definition57ExactClusterReconstructionDeletedEdgeEquiv target
          (globalDeletion target)
          (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
          ((definition57ExactClusterReconstructionData target
            (globalDeletion target)
            (definition57ExactEquation510UniformClusterEquiv relabeling
              cluster)).incidence.maximalOvSegmentOf targetEdge) =
        definition57ExactClusterReconstructionDeletedEdgeEquiv target
          (globalDeletion target)
          (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
          ((witness.reconstructionDataIso cluster).incidenceIso.cSkeletonEdgeEquiv
            ((definition57ExactClusterReconstructionData source
              (globalDeletion source) cluster).incidence.maximalOvSegmentOf
                sourceEdge)) := by
    rw [htarget, witness.reconstructionDeletedEdge_map cluster]
    rw [hsource]
  have hsegment :
      (definition57ExactClusterReconstructionData target
        (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).incidence.maximalOvSegmentOf targetEdge =
        (witness.reconstructionDataIso cluster).incidenceIso.cSkeletonEdgeEquiv
          ((definition57ExactClusterReconstructionData source
            (globalDeletion source) cluster).incidence.maximalOvSegmentOf
              sourceEdge) :=
    (definition57ExactClusterReconstructionDeletedEdgeEquiv target
      (globalDeletion target)
      (definition57ExactEquation510UniformClusterEquiv relabeling
        cluster)).injective hdeleted
  have hmax :
      (definition57ExactClusterReconstructionData target
        (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).incidence.maximalOvSegmentOf targetEdge =
      (definition57ExactClusterReconstructionData target
        (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).incidence.maximalOvSegmentOf
        ((witness.reconstructionDataIso cluster).incidenceIso.edgeEquiv
          sourceEdge) := by
    rw [hsegment]
    exact RawIncidenceIso.cSkeletonEdgeEquiv_maximalOvSegmentOf
      (witness.reconstructionDataIso cluster).incidenceIso sourceEdge
  have hsame :
      (definition57ExactClusterReconstructionData target
        (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).incidence.SameMaximalOvSegment targetEdge
        ((witness.reconstructionDataIso cluster).incidenceIso.edgeEquiv
          sourceEdge) :=
    (definition57ExactClusterReconstructionData target
      (globalDeletion target)
      (definition57ExactEquation510UniformClusterEquiv relabeling
        cluster)).incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
      ((definition57ExactClusterReconstructionData target
        (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).incidence.maximalOvSegmentOf targetEdge)
      ((definition57ExactClusterReconstructionData target
        (globalDeletion target)
        (definition57ExactEquation510UniformClusterEquiv relabeling
          cluster)).incidence.mem_maximalOvSegmentOf targetEdge)
      (by
        rw [hmax]
        exact (definition57ExactClusterReconstructionData target
          (globalDeletion target)
          (definition57ExactEquation510UniformClusterEquiv relabeling
            cluster)).incidence.mem_maximalOvSegmentOf _)
  exact (definition57ExactClusterReconstructionData_isCMolecule target
    (globalDeletion target)
    (definition57ExactEquation510UniformClusterEquiv relabeling cluster)
    |>.sameMaximalOvSegment_iff_eq _ _).mp hsame

/-- Cast a cluster-molecule docking isomorphism to an explicitly equal target
cluster. -/
def Definition57ExactEquation510ClusterMoleculeDocking.isoToTarget
    {family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {cluster : Definition57ExactCluster source.molecule}
    (docking : Definition57ExactEquation510ClusterMoleculeDocking family
      relabeling cluster)
    (targetCluster : Definition57ExactCluster target.molecule)
    (hcluster :
      definition57ExactEquation510UniformClusterEquiv relabeling cluster =
        targetCluster) :
    MoleculeDataIso
      ((family source).clusters.molecule cluster).data
      ((family target).clusters.molecule targetCluster).data :=
  moleculeDataIsoCastTarget
    (congrArg (fun current => ((family target).clusters.molecule current).data)
      hcluster)
    docking.iso

/-- The particle-set law of cluster-molecule docking is preserved when its
target cluster is cast along an equality. -/
theorem Definition57ExactEquation510ClusterMoleculeDocking.isoToTarget_particleSet_eq
    {family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {cluster : Definition57ExactCluster source.molecule}
    (docking : Definition57ExactEquation510ClusterMoleculeDocking family
      relabeling cluster)
    (targetCluster : Definition57ExactCluster target.molecule)
    (hcluster :
      definition57ExactEquation510UniformClusterEquiv relabeling cluster =
        targetCluster) :
    ((family target).clusters.molecule targetCluster).particleSet =
      Finset.image
        (definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient)
        ((family source).clusters.molecule cluster).particleSet := by
  subst targetCluster
  exact docking.particleSet_eq

/-- The label law of cluster-molecule docking is preserved when its target
cluster and isomorphism are cast along an equality. -/
theorem Definition57ExactEquation510ClusterMoleculeDocking.isoToTarget_label_eq
    {family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    {cluster : Definition57ExactCluster source.molecule}
    (docking : Definition57ExactEquation510ClusterMoleculeDocking family
      relabeling cluster)
    (targetCluster : Definition57ExactCluster target.molecule)
    (hcluster :
      definition57ExactEquation510UniformClusterEquiv relabeling cluster =
        targetCluster) :
    ∀ line,
      (((family target).clusters.molecule targetCluster).lineLabelEquiv
        ((docking.isoToTarget targetCluster hcluster).incidenceIso.lineEquiv
          line)).1 =
        definition57ExactEquation510InducedAmbientPermutation relabeling
          (family source).ambient (family target).ambient
          ((((family source).clusters.molecule cluster).lineLabelEquiv
            line)).1 := by
  subst targetCluster
  exact docking.label_eq

end

end Boltzmann.HardSphere
