module

public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.HardSphere.ExactClusterRestrictionRecollisionBridge

/-!
# Comparing the two cluster bond graphs

Definition 3.13's recollision number is the circuit rank of a bond multigraph
attached to one exact cluster.  The molecule layer separately builds a global
`C`-skeleton bond multigraph whose components are the clusters, and bounds the
collisions by the circuit ranks of its component subgraphs.

To transfer a recollision bound across, the two graphs have to be identified.
This module carries the membership dictionaries that identification rests on --
a collision belongs to an exact cluster exactly when its own deleted cluster is
that one, and a bond belongs to it exactly when it lies in the corresponding
component -- together with the resulting vertex and edge equivalences and the
compatibility of endpoints.

These assemble into a carrier-exact isomorphism, so the recollision number of
an exact cluster is exactly the circuit rank of the corresponding component
subgraph.  Definition 5.7's per-cluster recollision bound therefore discharges
the hypothesis of the molecule layer's collision bound.
-/

@[expose] public section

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

/-- **A bond belongs to an exact cluster exactly when it lies in the
corresponding component.**

The bond's owner is read off its first oriented edge; that edge's cluster is
the cluster of the bond's lower boundary collision, and membership of a
collision in a component is membership of its `C`-skeleton cluster. -/
theorem definition57_exactClusterBond_iff_edgeInComponent
    (M : LabeledMolecule) {cluster : Definition57ExactCluster M}
    {base : M.data.incidence.CAtom}
    (hbase : M.data.incidence.deletedClusterOfCAtom
      M.wellFormed.atomsHaveTwoBottomPorts base = cluster)
    (bond : M.data.incidence.CSkeletonBond
      M.wellFormed.linePathWellFormed) :
    definition57ExactClusterOfEdge M
        (M.data.incidence.orientedCSkeletonEdge
          M.wellFormed.linePathWellFormed bond.1).firstEdge = cluster ↔
      (M.data.incidence.cSkeletonBondMultigraph
          M.wellFormed.linePathWellFormed).EdgeInComponent
        ((M.data.incidence.cSkeletonBondMultigraph
          M.wellFormed.linePathWellFormed).componentOf base) bond := by
  rw [(M.data.incidence.cSkeletonBondMultigraph
      M.wellFormed.linePathWellFormed).edgeInComponent_iff,
    M.data.incidence.edgeComponent_cSkeletonBondMultigraph
      M.wellFormed.linePathWellFormed bond,
    M.data.incidence.cSkeletonBondMultigraph_componentOf_eq_iff
      M.wellFormed.linePathWellFormed _ base,
    M.data.incidence.cSkeletonClusterOf_eq_iff_deletedClusterOfCAtom_eq
      M.wellFormed.linePathWellFormed
      M.wellFormed.atomsHaveTwoBottomPorts _ base,
    M.data.incidence.deletedClusterOfCAtom_cSkeletonBondLowerCAtom
      M.wellFormed.linePathWellFormed
      M.wellFormed.atomsHaveTwoBottomPorts bond, hbase]
  exact Iff.rfl

/-- **The edge equivalence.**

The bonds of an exact cluster are the bonds of the corresponding component of
the global `C`-skeleton bond multigraph. -/
noncomputable def clusterBondEquiv (M : LabeledMolecule)
    {cluster : Definition57ExactCluster M} {base : M.data.incidence.CAtom}
    (hbase : M.data.incidence.deletedClusterOfCAtom
      M.wellFormed.atomsHaveTwoBottomPorts base = cluster) :
    Definition57ExactClusterBond M cluster ≃
      (M.data.incidence.cSkeletonBondMultigraph
          M.wellFormed.linePathWellFormed).ComponentEdge
        ((M.data.incidence.cSkeletonBondMultigraph
          M.wellFormed.linePathWellFormed).componentOf base) :=
  Equiv.subtypeEquivRight fun bond =>
    definition57_exactClusterBond_iff_edgeInComponent M hbase bond

/-- **The two equivalences carry endpoints to endpoints.**

Together with `clusterCAtomEquiv` and `clusterBondEquiv` this exhibits the
exact cluster's bond multigraph and the component subgraph of the global
`C`-skeleton bond multigraph as the same multigraph. -/
theorem clusterBondEquiv_endpoints (M : LabeledMolecule)
    {cluster : Definition57ExactCluster M} {base : M.data.incidence.CAtom}
    (hbase : M.data.incidence.deletedClusterOfCAtom
      M.wellFormed.atomsHaveTwoBottomPorts base = cluster)
    (bond : Definition57ExactClusterBond M cluster) :
    Sym2.map (clusterCAtomEquiv M hbase)
        ((definition57ExactClusterBondMultigraph M cluster).endpoints bond) =
      ((M.data.incidence.cSkeletonBondMultigraph
            M.wellFormed.linePathWellFormed).componentSubgraph
          ((M.data.incidence.cSkeletonBondMultigraph
            M.wellFormed.linePathWellFormed).componentOf base)).endpoints
        (clusterBondEquiv M hbase bond) := by
  classical
  have hedge : (M.data.incidence.cSkeletonBondMultigraph
      M.wellFormed.linePathWellFormed).EdgeInComponent
      ((M.data.incidence.cSkeletonBondMultigraph
        M.wellFormed.linePathWellFormed).componentOf base) bond.1 :=
    (clusterBondEquiv M hbase bond).2
  have hlow : (M.data.incidence.cSkeletonBondMultigraph
      M.wellFormed.linePathWellFormed).componentOf
      (M.data.incidence.cSkeletonBondLowerCAtom
        M.wellFormed.linePathWellFormed bond.1) =
      (M.data.incidence.cSkeletonBondMultigraph
        M.wellFormed.linePathWellFormed).componentOf base :=
    hedge _ (Sym2.mem_mk_left _ _)
  have hup : (M.data.incidence.cSkeletonBondMultigraph
      M.wellFormed.linePathWellFormed).componentOf
      (M.data.incidence.cSkeletonBondUpperCAtom
        M.wellFormed.linePathWellFormed bond.1) =
      (M.data.incidence.cSkeletonBondMultigraph
        M.wellFormed.linePathWellFormed).componentOf base :=
    hedge _ (Sym2.mem_mk_right _ _)
  have hL : (definition57ExactClusterBondMultigraph M cluster).endpoints bond =
      Sym2.mk (definition57ExactClusterBondLowerEndpoint M cluster bond)
        (definition57ExactClusterBondUpperEndpoint M cluster bond) := rfl
  have hR : ((M.data.incidence.cSkeletonBondMultigraph
        M.wellFormed.linePathWellFormed).componentSubgraph
      ((M.data.incidence.cSkeletonBondMultigraph
        M.wellFormed.linePathWellFormed).componentOf base)).endpoints
      (clusterBondEquiv M hbase bond) =
      Sym2.map ((M.data.incidence.cSkeletonBondMultigraph
          M.wellFormed.linePathWellFormed).toComponentVertex
        ((M.data.incidence.cSkeletonBondMultigraph
          M.wellFormed.linePathWellFormed).componentOf base))
        (Sym2.mk (M.data.incidence.cSkeletonBondLowerCAtom
            M.wellFormed.linePathWellFormed bond.1)
          (M.data.incidence.cSkeletonBondUpperCAtom
            M.wellFormed.linePathWellFormed bond.1)) := rfl
  have h1 : clusterCAtomEquiv M hbase
      (definition57ExactClusterBondLowerEndpoint M cluster bond) =
      (M.data.incidence.cSkeletonBondMultigraph
        M.wellFormed.linePathWellFormed).toComponentVertex _
        (M.data.incidence.cSkeletonBondLowerCAtom
          M.wellFormed.linePathWellFormed bond.1) := by
    apply Subtype.ext
    rw [(M.data.incidence.cSkeletonBondMultigraph
      M.wellFormed.linePathWellFormed).toComponentVertex_of_mem hlow]
    exact definition57ExactBondLowerCAtom_eq_cSkeletonBondLowerCAtom M bond.1
  have h2 : clusterCAtomEquiv M hbase
      (definition57ExactClusterBondUpperEndpoint M cluster bond) =
      (M.data.incidence.cSkeletonBondMultigraph
        M.wellFormed.linePathWellFormed).toComponentVertex _
        (M.data.incidence.cSkeletonBondUpperCAtom
          M.wellFormed.linePathWellFormed bond.1) := by
    apply Subtype.ext
    rw [(M.data.incidence.cSkeletonBondMultigraph
      M.wellFormed.linePathWellFormed).toComponentVertex_of_mem hup]
    exact definition57ExactBondUpperCAtom_eq_cSkeletonBondUpperCAtom M bond.1
  rw [hL, hR, Sym2.map_mk, Sym2.map_mk, h1, h2]

/-- **The two cluster bond graphs are the same multigraph.**

Carrier-exact: bond identities, loops and parallel bonds are all retained on
both sides. -/
noncomputable def clusterBondMultigraphIso (M : LabeledMolecule)
    {cluster : Definition57ExactCluster M} {base : M.data.incidence.CAtom}
    (hbase : M.data.incidence.deletedClusterOfCAtom
      M.wellFormed.atomsHaveTwoBottomPorts base = cluster) :
    Boltzmann.Combinatorics.FiniteUndirectedMultigraphIso
      (definition57ExactClusterBondMultigraph M cluster)
      ((M.data.incidence.cSkeletonBondMultigraph
          M.wellFormed.linePathWellFormed).componentSubgraph
        ((M.data.incidence.cSkeletonBondMultigraph
          M.wellFormed.linePathWellFormed).componentOf base)) where
  vertexEquiv := clusterCAtomEquiv M hbase
  edgeEquiv := clusterBondEquiv M hbase
  endpoints_map := fun bond => (clusterBondEquiv_endpoints M hbase bond).symm

/-- **The recollision number of an exact cluster is the circuit rank of the
corresponding component subgraph.** -/
theorem definition57ExactClusterRecollisionNumber_eq_componentSubgraph_circuitRank
    (M : LabeledMolecule) {cluster : Definition57ExactCluster M}
    {base : M.data.incidence.CAtom}
    (hbase : M.data.incidence.deletedClusterOfCAtom
      M.wellFormed.atomsHaveTwoBottomPorts base = cluster) :
    definition57ExactClusterRecollisionNumber M cluster =
      ((M.data.incidence.cSkeletonBondMultigraph
          M.wellFormed.linePathWellFormed).componentSubgraph
        ((M.data.incidence.cSkeletonBondMultigraph
          M.wellFormed.linePathWellFormed).componentOf base)).circuitRank :=
  (clusterBondMultigraphIso M hbase).circuitRank_eq

/-- **Every component subgraph of the global `C`-skeleton bond multigraph has
circuit rank at most `Gamma`, under Definition 5.7's cluster bounds.**

Each component is named by one of its collisions, and that collision's own
deleted cluster is an exact cluster whose recollision number is the
component's circuit rank. -/
theorem componentSubgraph_circuitRank_le_of_definition57ExactEveryClusterWithinBounds
    (parameters : Definition57Parameters) (M : LabeledMolecule)
    (hbounds : Definition57ExactEveryClusterWithinBounds parameters M)
    (component : (M.data.incidence.cSkeletonBondMultigraph
      M.wellFormed.linePathWellFormed).Component) :
    ((M.data.incidence.cSkeletonBondMultigraph
        M.wellFormed.linePathWellFormed).componentSubgraph
      component).circuitRank ≤ (parameters.Gamma : ℤ) := by
  have hout : (M.data.incidence.cSkeletonBondMultigraph
      M.wellFormed.linePathWellFormed).componentOf (Quotient.out component) =
      component := Quotient.out_eq component
  rw [← hout, ← definition57ExactClusterRecollisionNumber_eq_componentSubgraph_circuitRank
    M (cluster := M.data.incidence.deletedClusterOfCAtom
        M.wellFormed.atomsHaveTwoBottomPorts (Quotient.out component))
      (base := Quotient.out component) rfl]
  exact (hbounds _).2

/-- **The collision bound, under Definition 5.7's per-cluster recollision
bound.**

This is the molecule layer's collision bound with its hypothesis discharged:
what remains is the paper's own cluster bound, not a hypothesis invented here.
It bounds only collisions; nothing else is bounded by it. -/
theorem card_cAtom_le_of_definition57ExactEveryClusterWithinBounds
    (parameters : Definition57Parameters) (M : LabeledMolecule)
    (hbounds : Definition57ExactEveryClusterWithinBounds parameters M) :
    (Fintype.card M.data.incidence.CAtom : ℤ) ≤
      (Fintype.card M.data.incidence.Line : ℤ) * (1 + (parameters.Gamma : ℤ)) :=
  M.data.incidence.card_cAtom_le_of_componentSubgraph_circuitRank_le
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
    M.wellFormed.atomsHaveTwoBottomPorts (parameters.Gamma : ℤ)
    (Int.natCast_nonneg _)
    (componentSubgraph_circuitRank_le_of_definition57ExactEveryClusterWithinBounds
      parameters M hbounds)

end Boltzmann.HardSphere
