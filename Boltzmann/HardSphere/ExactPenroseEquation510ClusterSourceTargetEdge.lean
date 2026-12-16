module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterDeletedEdgeBridge

/-!
# Source-to-target deleted-edge transport of the canonical reconstruction

The interface's source-to-target deleted-edge equivalence composes the
chain segment transport with the singleton-segment collapse of the
C-molecule target, and its representative clause holds because the target
segments are singletons: any two members of a transported segment — the
canonically chosen representative and the chain image of the source
representative — coincide.

Everything here is proved; no boundary is consumed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (cluster : Definition57ExactCluster M.molecule)

/-- The interface's source-to-target deleted-edge equivalence. -/
def definition57ExactClusterSourceDeletedEdgeTargetEquiv :
    Definition57ExactClusterDeletedEdge M cluster ≃
      Definition57DeletedTargetClusterEdge globalDeletion.target
        (definition57AllODeletionCluster globalDeletion.deletion cluster) :=
  (Equiv.subtypeEquiv
    (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion)
    (fun segment =>
      (definition57AllODeletion_belongs_map_iff
        M globalDeletion cluster segment).symm)).trans
    (definition57ExactClusterTargetEdgeSegmentEquiv
      M globalDeletion cluster).symm

/-- The interface's representative clause: the underlying raw edge of the
transported cluster-owned edge is the chain image of the source
representative, because target segments are singletons. -/
theorem definition57ExactClusterSourceDeletedEdgeTargetEquiv_map
    (edge : Definition57ExactClusterDeletedEdge M cluster) :
    (definition57ExactClusterSourceDeletedEdgeTargetEquiv
        M globalDeletion cluster edge).1 =
      definition57AllODeletionEdgeMap globalDeletion.deletion
        (Classical.choose edge.1.nonempty) := by
  have hmemChosen :
      (definition57ExactClusterSourceDeletedEdgeTargetEquiv
          M globalDeletion cluster edge).1 ∈
        (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion
          edge.1).1 :=
    globalDeletion.isCMolecule.cSkeletonEdgeRepresentative_mem
      (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion edge.1)
  have hmemImage :
      definition57AllODeletionEdgeMap globalDeletion.deletion
          (Classical.choose edge.1.nonempty) ∈
        (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion
          edge.1).1 :=
    definition57AllODeletion_mem_cSkeletonEdgeEquiv globalDeletion.deletion
      edge.1 (Classical.choose_spec edge.1.nonempty)
  have hsame : globalDeletion.target.incidence.SameMaximalOvSegment
      (definition57ExactClusterSourceDeletedEdgeTargetEquiv
        M globalDeletion cluster edge).1
      (definition57AllODeletionEdgeMap globalDeletion.deletion
        (Classical.choose edge.1.nonempty)) :=
    globalDeletion.target.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
      (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion edge.1)
      hmemChosen hmemImage
  exact (globalDeletion.isCMolecule.sameMaximalOvSegment_iff_eq _ _).mp hsame

end

end Boltzmann.HardSphere
