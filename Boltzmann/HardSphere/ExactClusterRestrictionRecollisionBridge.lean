module

public import Boltzmann.HardSphere.ExactPenroseClusters
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters

/-!
# Exact-cluster recollision bridge for component restriction

`ExactPenroseClusters` presents Definition 5.7 through public HardSphere
carriers, while `ComponentRestrictionDeletedClusters` uses generic raw
deleted-cluster fibers.  This file proves that their two bond-multigraph
constructions are carrier-exactly isomorphic for every labeled molecule and
every exact deleted cluster.

The edge equivalence retains each maximal ov-segment as its literal bond
identity.  The vertex equivalence retains each literal C-atom.  The endpoint
proof compares the lower and upper oriented boundary slots separately, so a
loop is not proved by collapsing its two slots and parallel bonds are never
quotiented.  Circuit-rank invariance then identifies the two recollision
numbers exactly.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

/-! ## Literal C-atom and bond carrier equivalences -/

/-- The HardSphere exact-cluster C-atom fiber and the generic raw
deleted-cluster C-atom fiber have the same literal atoms. -/
def definition57ExactClusterCAtomEquivDeletedClusterCAtom
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    Definition57ExactClusterCAtom M cluster ≃
      DeletedClusterCAtom M.data.incidence cluster where
  toFun atom := ⟨atom.1,
    (definition57_mem_exactClusterCAtoms_iff M cluster atom.1).mp atom.2⟩
  invFun atom := ⟨atom.1,
    (definition57_mem_exactClusterCAtoms_iff M cluster atom.1).mpr atom.2⟩
  left_inv atom := by
    apply Subtype.ext
    rfl
  right_inv atom := by
    apply Subtype.ext
    rfl

@[simp]
theorem definition57ExactClusterCAtomEquivDeletedClusterCAtom_val
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (atom : Definition57ExactClusterCAtom M cluster) :
    (definition57ExactClusterCAtomEquivDeletedClusterCAtom
      M cluster atom).1 = atom.1 :=
  rfl

/-- The oriented first edge and the generic representative of a maximal
ov-segment have the same deleted-cluster owner. -/
private theorem definition57_orientedFirst_owner_eq_generic_owner
    (M : LabeledMolecule)
    (bond : M.data.incidence.CSkeletonBond
      M.wellFormed.linePathWellFormed) :
    M.data.incidence.deletedClusterOfEdge
        (M.data.incidence.orientedCSkeletonEdge
          M.wellFormed.linePathWellFormed bond.1).firstEdge =
      M.data.incidence.deletedClusterOfCSkeletonEdge bond.1 := by
  let oriented := M.data.incidence.orientedCSkeletonEdge
    M.wellFormed.linePathWellFormed bond.1
  have hfirst : oriented.firstEdge ∈ bond.1.1 := by
    have hmem : oriented.firstEdge ∈ oriented.edges.toFinset := by
      simpa using oriented.firstEdge_mem
    simpa [oriented,
      M.data.incidence.orientedCSkeletonEdge_toFinset
        M.wellFormed.linePathWellFormed bond.1] using hmem
  exact M.data.incidence
    |>.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
      bond.1 hfirst

/-- The public Definition-5.7 bond fiber and the generic raw bond fiber have
the same literal maximal ov-segment identities. -/
def definition57ExactClusterBondEquivDeletedClusterCSkeletonBond
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    Definition57ExactClusterBond M cluster ≃
      DeletedClusterCSkeletonBond M.data.incidence
        M.wellFormed.linePathWellFormed cluster where
  toFun bond := ⟨bond.1,
    (definition57_orientedFirst_owner_eq_generic_owner M bond.1).symm.trans
      bond.2⟩
  invFun bond := ⟨bond.1,
    (definition57_orientedFirst_owner_eq_generic_owner M bond.1).trans
      bond.2⟩
  left_inv bond := by
    apply Subtype.ext
    rfl
  right_inv bond := by
    apply Subtype.ext
    rfl

@[simp]
theorem definition57ExactClusterBondEquivDeletedClusterCSkeletonBond_val
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (bond : Definition57ExactClusterBond M cluster) :
    (definition57ExactClusterBondEquivDeletedClusterCSkeletonBond
      M cluster bond).1 = bond.1 :=
  rfl

/-! ## Equality of the two oriented boundary choices -/

/-- The two constructions select the same C-atom in the lower oriented
boundary slot. -/
theorem definition57ExactBondLowerCAtom_eq_cSkeletonBondLowerCAtom
    (M : LabeledMolecule)
    (bond : M.data.incidence.CSkeletonBond
      M.wellFormed.linePathWellFormed) :
    definition57ExactBondLowerCAtom
        M.wellFormed.linePathWellFormed bond =
      M.data.incidence.cSkeletonBondLowerCAtom
        M.wellFormed.linePathWellFormed bond := by
  apply Subtype.ext
  apply M.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
  · exact (M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (definition57ExactBondLowerCAtom_mem
        M.wellFormed.linePathWellFormed bond)
  · exact (M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (M.data.incidence.cSkeletonBondLowerCAtom_mem
        M.wellFormed.linePathWellFormed bond)

/-- The two constructions select the same C-atom in the upper oriented
boundary slot. -/
theorem definition57ExactBondUpperCAtom_eq_cSkeletonBondUpperCAtom
    (M : LabeledMolecule)
    (bond : M.data.incidence.CSkeletonBond
      M.wellFormed.linePathWellFormed) :
    definition57ExactBondUpperCAtom
        M.wellFormed.linePathWellFormed bond =
      M.data.incidence.cSkeletonBondUpperCAtom
        M.wellFormed.linePathWellFormed bond := by
  apply Subtype.ext
  apply M.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
  · exact (M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (definition57ExactBondUpperCAtom_mem
        M.wellFormed.linePathWellFormed bond)
  · exact (M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (M.data.incidence.cSkeletonBondUpperCAtom_mem
        M.wellFormed.linePathWellFormed bond)

/-- The literal C-atom equivalence maps the HardSphere lower endpoint to the
generic lower endpoint of the same bond identity. -/
@[simp]
theorem definition57ExactClusterCAtomEquiv_lowerEndpoint
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (bond : Definition57ExactClusterBond M cluster) :
    definition57ExactClusterCAtomEquivDeletedClusterCAtom M cluster
        (definition57ExactClusterBondLowerEndpoint M cluster bond) =
      deletedClusterBondLowerEndpoint M.data.incidence
        M.wellFormed.linePathWellFormed cluster
        (definition57ExactClusterBondEquivDeletedClusterCSkeletonBond
          M cluster bond) := by
  apply Subtype.ext
  exact definition57ExactBondLowerCAtom_eq_cSkeletonBondLowerCAtom
    M bond.1

/-- The literal C-atom equivalence maps the HardSphere upper endpoint to the
generic upper endpoint of the same bond identity. -/
@[simp]
theorem definition57ExactClusterCAtomEquiv_upperEndpoint
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (bond : Definition57ExactClusterBond M cluster) :
    definition57ExactClusterCAtomEquivDeletedClusterCAtom M cluster
        (definition57ExactClusterBondUpperEndpoint M cluster bond) =
      deletedClusterBondUpperEndpoint M.data.incidence
        M.wellFormed.linePathWellFormed cluster
        (definition57ExactClusterBondEquivDeletedClusterCSkeletonBond
          M cluster bond) := by
  apply Subtype.ext
  exact definition57ExactBondUpperCAtom_eq_cSkeletonBondUpperCAtom
    M bond.1

/-! ## Carrier-exact multigraph and recollision identification -/

/-- Carrier-exact isomorphism between the public Definition-5.7 bond
multigraph and the generic raw deleted-cluster bond multigraph.

The endpoint equation uses the lower and upper mapping theorems separately;
this retains both endpoint slots even when their literal C-atoms coincide. -/
def definition57ExactClusterBondMultigraphIsoDeletedClusterBondMultigraph
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    FiniteUndirectedMultigraphIso
      (definition57ExactClusterBondMultigraph M cluster)
      (deletedClusterBondMultigraph M.data.incidence
        M.wellFormed.linePathWellFormed cluster) where
  vertexEquiv :=
    definition57ExactClusterCAtomEquivDeletedClusterCAtom M cluster
  edgeEquiv :=
    definition57ExactClusterBondEquivDeletedClusterCSkeletonBond M cluster
  endpoints_map := by
    intro bond
    change
      Sym2.mk
          (deletedClusterBondLowerEndpoint M.data.incidence
            M.wellFormed.linePathWellFormed cluster
            (definition57ExactClusterBondEquivDeletedClusterCSkeletonBond
              M cluster bond))
          (deletedClusterBondUpperEndpoint M.data.incidence
            M.wellFormed.linePathWellFormed cluster
            (definition57ExactClusterBondEquivDeletedClusterCSkeletonBond
              M cluster bond)) =
        Sym2.map
          (definition57ExactClusterCAtomEquivDeletedClusterCAtom M cluster)
          (Sym2.mk
            (definition57ExactClusterBondLowerEndpoint M cluster bond)
            (definition57ExactClusterBondUpperEndpoint M cluster bond))
    rw [Sym2.map_mk,
      definition57ExactClusterCAtomEquiv_lowerEndpoint,
      definition57ExactClusterCAtomEquiv_upperEndpoint]

/-- The public Definition-5.7 recollision number is exactly the circuit rank
of the generic raw deleted-cluster bond multigraph. -/
theorem definition57ExactClusterRecollisionNumber_eq_deletedClusterRecollisionNumber
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    definition57ExactClusterRecollisionNumber M cluster =
      deletedClusterRecollisionNumber M.data.incidence
        M.wellFormed.linePathWellFormed cluster :=
  (definition57ExactClusterBondMultigraphIsoDeletedClusterBondMultigraph
    M cluster).circuitRank_eq

end

end Boltzmann.HardSphere
