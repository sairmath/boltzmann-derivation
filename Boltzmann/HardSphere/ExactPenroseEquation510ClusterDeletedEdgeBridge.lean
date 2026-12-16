module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterCAtomBridge

/-!
# The source-quotient deleted-edge equivalence of the canonical reconstruction

Cluster ownership is constant on every maximal ov-segment, so segment
membership in a cluster transports along the complete deletion through any
representative: images of members stay members, and ownership commutes by
the proved chain naturality.  On the C-molecule ends of the chain,
segments are singletons, so the reconstructed carrier's C-skeleton edges
convert to raw target-cluster edges and back.  Composing these with the
target-side edge equivalence yields the interface's deleted-edge
equivalence: the reconstructed carrier's C-skeleton edges are exactly the
molecule's cluster-owned post-deletion edges.

Everything here is proved; no boundary is consumed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Images of segment members along the complete deletion edge map are
members of the transported segment. -/
theorem definition57AllODeletion_mem_cSkeletonEdgeEquiv
    {s t : MoleculeData} (deletion : AllODeletion s t) :
    ∀ (segment : s.incidence.CSkeletonEdge) {e : s.incidence.Edge},
      e ∈ segment.1 →
        definition57AllODeletionEdgeMap deletion e ∈
          (AllODeletion.cSkeletonEdgeEquiv deletion segment).1 := by
  induction deletion with
  | done _ _ _ =>
      intro segment e he
      exact he
  | @step src mid tgt first rest ih =>
      intro segment e he
      have hmid : first.edgeMap e ∈ (first.cSkeletonEdgeEquiv segment).1 := by
        change first.edgeMap e ∈ (first.cSkeletonEdgeMap segment).1
        rw [first.cSkeletonEdgeMap_eq_maximalOvSegmentOf_of_mem segment he]
        exact mid.incidence.mem_maximalOvSegmentOf _
      exact ih _ hmid

variable {ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)
  (cluster : Definition57ExactCluster M.molecule)

/-- Cluster membership of a C-skeleton edge transports along the complete
deletion. -/
theorem definition57AllODeletion_belongs_map_iff
    (segment : M.molecule.data.incidence.CSkeletonEdge) :
    (∃ representative ∈
        (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion
          segment).1,
      globalDeletion.target.incidence.deletedClusterOfEdge representative =
        definition57AllODeletionCluster globalDeletion.deletion cluster) ↔
      Definition57ExactDeletedEdgeBelongsToCluster M cluster segment := by
  constructor
  · rintro ⟨representative, hmem, howner⟩
    rcases segment.nonempty with ⟨sourceRep, hsourceRep⟩
    refine ⟨sourceRep, hsourceRep, ?_⟩
    apply (definition57AllODeletionClusterEquiv
      globalDeletion.deletion).injective
    unfold definition57ExactClusterOfEdge
    rw [← definition57AllODeletion_deletedClusterOfEdge_map
      globalDeletion.deletion sourceRep]
    have hsame : globalDeletion.target.incidence.SameMaximalOvSegment
        (definition57AllODeletionEdgeMap globalDeletion.deletion sourceRep)
        representative :=
      globalDeletion.target.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
        (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion segment)
        (definition57AllODeletion_mem_cSkeletonEdgeEquiv
          globalDeletion.deletion segment hsourceRep)
        hmem
    rw [(globalDeletion.target.incidence.deletedClusterOfEdge_eq_iff _ _).mpr
      (definition57SameDeletedCluster_of_sameMaximalOvSegment hsame)]
    exact howner
  · rintro ⟨sourceRep, hsourceRep, howner⟩
    refine ⟨definition57AllODeletionEdgeMap globalDeletion.deletion
      sourceRep,
      definition57AllODeletion_mem_cSkeletonEdgeEquiv
        globalDeletion.deletion segment hsourceRep, ?_⟩
    rw [definition57AllODeletion_deletedClusterOfEdge_map
      globalDeletion.deletion sourceRep]
    unfold definition57ExactClusterOfEdge at howner
    exact congrArg
      (definition57AllODeletionClusterEquiv globalDeletion.deletion) howner

/-- Target-cluster raw edges are the cluster-owned C-skeleton edges of the
O-deleted target. -/
def definition57ExactClusterTargetEdgeSegmentEquiv :
    Definition57DeletedTargetClusterEdge globalDeletion.target
        (definition57AllODeletionCluster globalDeletion.deletion cluster) ≃
      {segment : globalDeletion.target.incidence.CSkeletonEdge //
        ∃ representative ∈ segment.1,
          globalDeletion.target.incidence.deletedClusterOfEdge
              representative =
            definition57AllODeletionCluster globalDeletion.deletion
              cluster} :=
  Equiv.subtypeEquiv
    (globalDeletion.isCMolecule.cSkeletonEdgeEquivEdge).symm (by
      intro edge
      constructor
      · intro howner
        refine ⟨edge, ?_, howner⟩
        exact globalDeletion.target.incidence.mem_maximalOvSegmentOf edge
      · rintro ⟨representative, hmem, howner⟩
        have hsame : globalDeletion.target.incidence.SameMaximalOvSegment
            edge representative :=
          globalDeletion.target.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
            (globalDeletion.target.incidence.maximalOvSegmentOf edge)
            (globalDeletion.target.incidence.mem_maximalOvSegmentOf edge)
            hmem
        rw [(globalDeletion.target.incidence.deletedClusterOfEdge_eq_iff
          _ _).mpr
          (definition57SameDeletedCluster_of_sameMaximalOvSegment hsame)]
        exact howner)

/-- The interface's deleted-edge equivalence: the reconstructed carrier's
C-skeleton edges are the molecule's cluster-owned post-deletion edges. -/
def definition57ExactClusterReconstructionDeletedEdgeEquiv :
    (definition57ExactClusterReconstructionData
        M globalDeletion cluster).incidence.CSkeletonEdge ≃
      Definition57ExactClusterDeletedEdge M cluster :=
  ((definition57ExactClusterReconstructionData_isCMolecule
      M globalDeletion cluster).cSkeletonEdgeEquivEdge).trans
    ((definition57ExactClusterTargetEdgeEquiv M globalDeletion
      cluster).trans
      ((definition57ExactClusterTargetEdgeSegmentEquiv M globalDeletion
        cluster).trans
        (Equiv.subtypeEquiv
          (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion)
          (fun segment =>
            (definition57AllODeletion_belongs_map_iff
              M globalDeletion cluster segment).symm)).symm))

end

end Boltzmann.HardSphere
