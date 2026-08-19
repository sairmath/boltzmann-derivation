import Boltzmann.Molecule.LineCollisionGraph
import Boltzmann.HardSphere.ExactPenroseClusters

/-!
# Comparing the two cluster bond graphs

Definition 3.13's recollision number is the circuit rank of a bond multigraph
attached to one exact cluster.  The molecule layer separately builds a global
`C`-skeleton bond multigraph whose components are the clusters, and bounds the
collisions by the circuit ranks of its component subgraphs.

To transfer a recollision bound across, the two graphs have to be identified.
This module carries the membership dictionary that identification rests on: a
collision belongs to an exact cluster exactly when its own deleted cluster is
that one.

The identification itself -- vertex and edge equivalences and the compatibility
of endpoints -- is not built here.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- **A collision belongs to an exact cluster exactly when that is its own
cluster.**

The forward direction is that any edge at a collision carries the collision's
cluster; the reverse supplies the collision's own bottom-port edge. -/
theorem definition57_mem_exactClusterCAtoms_iff_deletedClusterOfCAtom
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (atom : M.data.incidence.CAtom) :
    atom ∈ definition57ExactClusterCAtoms M cluster ↔
      M.data.incidence.deletedClusterOfCAtom
        M.wellFormed.atomsHaveTwoBottomPorts atom = cluster := by
  classical
  rw [definition57_mem_exactClusterCAtoms_iff]
  constructor
  · rintro ⟨edge, side, hcluster, hincidence⟩
    rw [← hcluster]
    exact (M.data.incidence.deletedClusterOfCAtom_eq
      M.wellFormed.atomsHaveTwoBottomPorts atom hincidence).symm
  · intro hcluster
    refine ⟨M.data.incidence.portEdge
        (M.data.incidence.bottomPortPair
          M.wellFormed.atomsHaveTwoBottomPorts atom.1).first, .bottom, ?_, ?_⟩
    · exact hcluster
    · exact ⟨(M.data.incidence.bottomPortPair
        M.wellFormed.atomsHaveTwoBottomPorts atom.1).first,
        RawIncidence.BottomPortPair.first_mem _, rfl⟩

/-- **The vertex equivalence.**

The collisions of an exact cluster are the collisions in the corresponding
component of the global bond multigraph.  The cluster is named by one of its
collisions. -/
noncomputable def clusterCAtomEquiv (M : LabeledMolecule)
    {cluster : Definition57ExactCluster M} {base : M.data.incidence.CAtom}
    (hbase : M.data.incidence.deletedClusterOfCAtom
      M.wellFormed.atomsHaveTwoBottomPorts base = cluster) :
    Definition57ExactClusterCAtom M cluster ≃
      {a : M.data.incidence.CAtom //
        (M.data.incidence.cSkeletonBondMultigraph
            M.wellFormed.linePathWellFormed).componentOf a =
          (M.data.incidence.cSkeletonBondMultigraph
            M.wellFormed.linePathWellFormed).componentOf base} :=
  Equiv.subtypeEquivRight fun a => by
    rw [definition57_mem_exactClusterCAtoms_iff_deletedClusterOfCAtom,
      M.data.incidence.cSkeletonBondMultigraph_componentOf_eq_iff
        M.wellFormed.linePathWellFormed a base,
      M.data.incidence.cSkeletonClusterOf_eq_iff_deletedClusterOfCAtom_eq
        M.wellFormed.linePathWellFormed
        M.wellFormed.atomsHaveTwoBottomPorts a base, hbase]

end Boltzmann.HardSphere
