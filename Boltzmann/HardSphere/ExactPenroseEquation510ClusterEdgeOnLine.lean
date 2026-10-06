module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterSourceTargetEdge

/-!
# Line ownership transport for post-deletion edges

Line ownership is constant on every maximal ov-segment because serial
passages stay on one particle line, and it commutes with the complete
deletion edge map by the one-step law.  Consequently the
edge-on-line relation of post-deletion edges transports along the complete
deletion through any representative, mirroring the cluster-membership
transport.

Everything here is proved.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Line ownership commutes with the complete deletion edge map. -/
theorem definition57AllODeletion_lineOfEdge_map
    {s t : MoleculeData} (deletion : AllODeletion s t) :
    ∀ e : s.incidence.Edge,
      t.incidence.lineOfEdge (definition57AllODeletionEdgeMap deletion e) =
        AllODeletion.lineEquiv deletion (s.incidence.lineOfEdge e) := by
  induction deletion with
  | done _ _ _ =>
      intro e
      rfl
  | @step src mid tgt first rest ih =>
      intro e
      exact (ih (first.edgeMap e)).trans
        (congrArg (AllODeletion.lineEquiv rest) (first.lineOfEdge_map e))

variable {ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (globalDeletion : AllODeletedCMolecule M.molecule.data)

/-- The edge-on-line relation of post-deletion edges transports along the
complete deletion. -/
theorem definition57AllODeletion_deletedEdgeOnLine_map_iff
    (segment : M.molecule.data.incidence.CSkeletonEdge)
    (line : M.molecule.data.incidence.Line) :
    Definition57DeletedEdgeOnLine globalDeletion.target
        (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion segment)
        (AllODeletion.lineEquiv globalDeletion.deletion line) ↔
      Definition57DeletedEdgeOnLine M.molecule.data segment line := by
  constructor
  · rintro ⟨representative, hmem, howner⟩
    rcases segment.nonempty with ⟨sourceRep, hsourceRep⟩
    refine ⟨sourceRep, hsourceRep, ?_⟩
    apply (AllODeletion.lineEquiv globalDeletion.deletion).injective
    rw [← definition57AllODeletion_lineOfEdge_map
      globalDeletion.deletion sourceRep]
    have hsame : globalDeletion.target.incidence.SameMaximalOvSegment
        (definition57AllODeletionEdgeMap globalDeletion.deletion sourceRep)
        representative :=
      globalDeletion.target.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
        (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion segment)
        (definition57AllODeletion_mem_cSkeletonEdgeEquiv
          globalDeletion.deletion segment hsourceRep)
        hmem
    rw [globalDeletion.target.incidence.lineOfEdge_eq_of_sameMaximalOvSegment
      hsame]
    exact howner
  · rintro ⟨sourceRep, hsourceRep, howner⟩
    refine ⟨definition57AllODeletionEdgeMap globalDeletion.deletion
      sourceRep,
      definition57AllODeletion_mem_cSkeletonEdgeEquiv
        globalDeletion.deletion segment hsourceRep, ?_⟩
    rw [definition57AllODeletion_lineOfEdge_map
      globalDeletion.deletion sourceRep]
    exact congrArg (AllODeletion.lineEquiv globalDeletion.deletion) howner

end

end Boltzmann.HardSphere
