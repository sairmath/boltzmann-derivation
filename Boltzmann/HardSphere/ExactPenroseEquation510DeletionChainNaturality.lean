module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterTargetLaws
public import Boltzmann.Molecule.OCreationDeletedClusters

/-!
# Cluster naturality along the complete deletion chain

The one-step deleted-cluster transport commutes definitionally with the
one-step edge map; this file composes that law along a complete
all-O-deletion sequence.  The chain-level naturality is the first
ingredient of the source-quotient equivalences of the canonical cluster
reconstruction: it aligns cluster ownership on the source with cluster
ownership on the O-deleted target through the chain edge map.

Everything here is proved.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Cluster ownership commutes with the complete deletion edge map. -/
theorem definition57AllODeletion_deletedClusterOfEdge_map
    {source target : MoleculeData} (deletion : AllODeletion source target) :
    ∀ edge : source.incidence.Edge,
      target.incidence.deletedClusterOfEdge
          (definition57AllODeletionEdgeMap deletion edge) =
        definition57AllODeletionClusterEquiv deletion
          (source.incidence.deletedClusterOfEdge edge) := by
  induction deletion with
  | done _ _ _ =>
      intro edge
      rfl
  | step first rest ih =>
      intro edge
      show _ = definition57AllODeletionClusterEquiv rest
        (first.deletedClusterEquiv
          (_root_.Boltzmann.Molecule.MoleculeData.incidence _
            |>.deletedClusterOfEdge edge))
      rw [first.deletedClusterEquiv_deletedClusterOfEdge edge]
      exact ih (first.edgeMap edge)

end

end Boltzmann.HardSphere
