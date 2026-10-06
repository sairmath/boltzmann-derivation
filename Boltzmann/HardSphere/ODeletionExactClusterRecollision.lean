module

public import Boltzmann.HardSphere.ExactPenroseClusters
public import Boltzmann.Molecule.ODeletionCSkeleton
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# Exact cluster recollision transport under O-deletion

One certified Definition-3.10 O-deletion leaves the literal all-O-deleted
C-skeleton unchanged.  This file restricts the global C-atom and C-skeleton
bond equivalences to one exact deleted cluster and packages them as an
isomorphism of the cluster bond multigraphs.  Bond identities, loops,
parallel bonds, endpoint slots, and clusters without C-atoms are all retained.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics
open Boltzmann.HardSphere

noncomputable section

namespace ODeletion

variable {source target : LabeledMolecule}

/-- The owner of the first oriented edge of a mapped maximal segment is the
transport of the source owner.  No equality between the chosen oriented raw
edge representatives is required. -/
theorem deletedClusterOf_orientedCSkeletonEdge_first_map
    (deletion : ODeletion source.data target.data)
    (segment : source.data.incidence.CSkeletonEdge) :
    target.data.incidence.deletedClusterOfEdge
        (target.data.incidence.orientedCSkeletonEdge
          target.wellFormed.linePathWellFormed
          (deletion.cSkeletonEdgeEquiv segment)).firstEdge =
      deletion.deletedClusterEquiv
        (source.data.incidence.deletedClusterOfEdge
          (source.data.incidence.orientedCSkeletonEdge
            source.wellFormed.linePathWellFormed segment).firstEdge) := by
  let sourceOriented := source.data.incidence.orientedCSkeletonEdge
    source.wellFormed.linePathWellFormed segment
  let targetOriented := target.data.incidence.orientedCSkeletonEdge
    target.wellFormed.linePathWellFormed
      (deletion.cSkeletonEdgeEquiv segment)
  have hsourceFirst : sourceOriented.firstEdge ∈ segment.1 := by
    have : sourceOriented.firstEdge ∈ sourceOriented.edges.toFinset := by
      simpa using sourceOriented.firstEdge_mem
    simpa [sourceOriented,
      source.data.incidence.orientedCSkeletonEdge_toFinset
        source.wellFormed.linePathWellFormed segment] using this
  have hmappedSourceFirst : deletion.edgeMap sourceOriented.firstEdge ∈
      (deletion.cSkeletonEdgeEquiv segment).1 := by
    have hmap := deletion.cSkeletonEdgeMap_eq_maximalOvSegmentOf_of_mem
      segment hsourceFirst
    change deletion.edgeMap sourceOriented.firstEdge ∈
      (deletion.cSkeletonEdgeMap segment).1
    rw [hmap]
    exact target.data.incidence.mem_maximalOvSegmentOf _
  have htargetFirst : targetOriented.firstEdge ∈
      (deletion.cSkeletonEdgeEquiv segment).1 := by
    have : targetOriented.firstEdge ∈ targetOriented.edges.toFinset := by
      simpa using targetOriented.firstEdge_mem
    simpa [targetOriented,
      target.data.incidence.orientedCSkeletonEdge_toFinset
        target.wellFormed.linePathWellFormed
          (deletion.cSkeletonEdgeEquiv segment)] using this
  have hsame : target.data.incidence.SameMaximalOvSegment
      targetOriented.firstEdge
        (deletion.edgeMap sourceOriented.firstEdge) :=
    target.data.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
      (deletion.cSkeletonEdgeEquiv segment) htargetFirst hmappedSourceFirst
  have howners : target.data.incidence.deletedClusterOfEdge
      targetOriented.firstEdge =
        target.data.incidence.deletedClusterOfEdge
          (deletion.edgeMap sourceOriented.firstEdge) :=
    (target.data.incidence.deletedClusterOfEdge_eq_iff _ _).mpr
      (definition57SameDeletedCluster_of_sameMaximalOvSegment hsame)
  exact howners.trans
    (deletion.deletedClusterEquiv_deletedClusterOfEdge
      sourceOriented.firstEdge).symm

/-- Exact target-cluster C-atom membership is transported by the one-step
C-atom and deleted-cluster equivalences. -/
theorem mem_exactClusterCAtoms_map_iff
    (deletion : ODeletion source.data target.data)
    (cluster : Definition57ExactCluster source)
    (atom : source.data.incidence.CAtom) :
    deletion.cAtomEquiv atom ∈ definition57ExactClusterCAtoms target
        (deletion.deletedClusterEquiv cluster) ↔
      atom ∈ definition57ExactClusterCAtoms source cluster := by
  rw [definition57_mem_exactClusterCAtoms_iff,
    definition57_mem_exactClusterCAtoms_iff]
  constructor
  · rintro ⟨targetEdge, side, htargetOwner, htargetIncidence⟩
    obtain ⟨sourceEdge, hsourceIncidence, hedgeMap⟩ :=
      deletion.exists_edgeAtAtomOnSide_of_target
        (deletion.cAtomEquiv atom).1 side targetEdge htargetIncidence
    have hsourceAtom :
        (deletion.atomEquiv.symm (deletion.cAtomEquiv atom).1).1 = atom.1 := by
      change (deletion.atomEquiv.symm
        (deletion.atomEquiv
          ⟨atom.1, deletion.cAtom_ne_site atom⟩)).1 = atom.1
      rw [deletion.atomEquiv.symm_apply_apply]
    refine ⟨sourceEdge, side, ?_, ?_⟩
    · apply deletion.deletedClusterEquiv.injective
      change deletion.deletedClusterEquiv
        (source.data.incidence.deletedClusterOfEdge sourceEdge) =
          deletion.deletedClusterEquiv cluster
      change target.data.incidence.deletedClusterOfEdge targetEdge =
        deletion.deletedClusterEquiv cluster at htargetOwner
      rw [deletion.deletedClusterEquiv_deletedClusterOfEdge, hedgeMap]
      exact htargetOwner
    · simpa [hsourceAtom] using hsourceIncidence
  · rintro ⟨sourceEdge, side, hsourceOwner, hsourceIncidence⟩
    refine ⟨deletion.edgeMap sourceEdge, side, ?_, ?_⟩
    · change target.data.incidence.deletedClusterOfEdge
        (deletion.edgeMap sourceEdge) = deletion.deletedClusterEquiv cluster
      change source.data.incidence.deletedClusterOfEdge sourceEdge = cluster
        at hsourceOwner
      rw [← deletion.deletedClusterEquiv_deletedClusterOfEdge,
        hsourceOwner]
    · exact deletion.edgeAtAtomOnSide_map atom.1
        (deletion.cAtom_ne_site atom) hsourceIncidence

/-- The C-atom equivalence restricted to one exact deleted cluster. -/
def exactClusterCAtomEquiv
    (deletion : ODeletion source.data target.data)
    (cluster : Definition57ExactCluster source) :
    Definition57ExactClusterCAtom source cluster ≃
      Definition57ExactClusterCAtom target
        (deletion.deletedClusterEquiv cluster) where
  toFun atom := ⟨deletion.cAtomEquiv atom.1,
    (deletion.mem_exactClusterCAtoms_map_iff cluster atom.1).mpr atom.2⟩
  invFun atom := ⟨deletion.cAtomEquiv.symm atom.1, by
    apply (deletion.mem_exactClusterCAtoms_map_iff cluster
      (deletion.cAtomEquiv.symm atom.1)).mp
    simp⟩
  left_inv atom := by
    apply Subtype.ext
    exact deletion.cAtomEquiv.symm_apply_apply atom.1
  right_inv atom := by
    apply Subtype.ext
    exact deletion.cAtomEquiv.apply_symm_apply atom.1

/-- The C-skeleton bond equivalence restricts to the bond fiber of one exact
deleted cluster. -/
def exactClusterBondEquiv
    (deletion : ODeletion source.data target.data)
    (cluster : Definition57ExactCluster source) :
    Definition57ExactClusterBond source cluster ≃
      Definition57ExactClusterBond target
        (deletion.deletedClusterEquiv cluster) where
  toFun bond := ⟨deletion.cSkeletonBondEquiv bond.1, by
    change target.data.incidence.deletedClusterOfEdge
      (target.data.incidence.orientedCSkeletonEdge
        target.wellFormed.linePathWellFormed
          (deletion.cSkeletonEdgeEquiv bond.1.1)).firstEdge =
        deletion.deletedClusterEquiv cluster
    rw [deletion.deletedClusterOf_orientedCSkeletonEdge_first_map]
    exact congrArg deletion.deletedClusterEquiv bond.2⟩
  invFun bond := ⟨deletion.cSkeletonBondEquiv.symm bond.1, by
    let sourceBond := deletion.cSkeletonBondEquiv.symm bond.1
    have hmap := deletion.deletedClusterOf_orientedCSkeletonEdge_first_map
      sourceBond.1
    have hedge : deletion.cSkeletonEdgeEquiv sourceBond.1 = bond.1.1 := by
      exact congrArg Subtype.val
        (deletion.cSkeletonBondEquiv.apply_symm_apply bond.1)
    rw [hedge] at hmap
    apply deletion.deletedClusterEquiv.injective
    exact hmap.symm.trans bond.2⟩
  left_inv bond := by
    apply Subtype.ext
    exact deletion.cSkeletonBondEquiv.symm_apply_apply bond.1
  right_inv bond := by
    apply Subtype.ext
    exact deletion.cSkeletonBondEquiv.apply_symm_apply bond.1

@[simp]
theorem exactClusterBondEquiv_coe
    (deletion : ODeletion source.data target.data)
    (cluster : Definition57ExactCluster source)
    (bond : Definition57ExactClusterBond source cluster) :
    (deletion.exactClusterBondEquiv cluster bond).1 =
      deletion.cSkeletonBondEquiv bond.1 :=
  rfl

/-! ## Endpoint and multigraph transport -/

/-- The selected lower endpoint C-atom commutes with one O-deletion. -/
theorem exactBondLowerCAtom_map
    (deletion : ODeletion source.data target.data)
    (bond : source.data.incidence.CSkeletonBond
      source.wellFormed.linePathWellFormed) :
    deletion.cAtomEquiv
        (definition57ExactBondLowerCAtom
          source.wellFormed.linePathWellFormed bond) =
      definition57ExactBondLowerCAtom
        target.wellFormed.linePathWellFormed
          (deletion.cSkeletonBondEquiv bond) := by
  let sourceAtom := definition57ExactBondLowerCAtom
    source.wellFormed.linePathWellFormed bond
  let targetAtom := definition57ExactBondLowerCAtom
    target.wellFormed.linePathWellFormed
      (deletion.cSkeletonBondEquiv bond)
  have hsource : sourceAtom ∈ source.data.incidence.cAtomsAtEdgeSide
      (source.data.incidence.orientedCSkeletonEdge
        source.wellFormed.linePathWellFormed bond.1).firstEdge .top :=
    definition57ExactBondLowerCAtom_mem
      source.wellFormed.linePathWellFormed bond
  have hmapped : deletion.cAtomEquiv sourceAtom ∈
      target.data.incidence.cAtomsAtEdgeSide
        (target.data.incidence.orientedCSkeletonEdge
          target.wellFormed.linePathWellFormed
          (deletion.cSkeletonEdgeEquiv bond.1)).firstEdge .top :=
    (deletion.mem_lowerBoundary_map_iff bond.1 sourceAtom).mpr hsource
  have htarget : targetAtom ∈ target.data.incidence.cAtomsAtEdgeSide
      (target.data.incidence.orientedCSkeletonEdge
        target.wellFormed.linePathWellFormed
        (deletion.cSkeletonBondEquiv bond).1).firstEdge .top :=
    definition57ExactBondLowerCAtom_mem
      target.wellFormed.linePathWellFormed
        (deletion.cSkeletonBondEquiv bond)
  apply Subtype.ext
  apply target.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
    ((target.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp hmapped)
  exact (target.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp htarget

/-- The selected upper endpoint C-atom commutes with one O-deletion. -/
theorem exactBondUpperCAtom_map
    (deletion : ODeletion source.data target.data)
    (bond : source.data.incidence.CSkeletonBond
      source.wellFormed.linePathWellFormed) :
    deletion.cAtomEquiv
        (definition57ExactBondUpperCAtom
          source.wellFormed.linePathWellFormed bond) =
      definition57ExactBondUpperCAtom
        target.wellFormed.linePathWellFormed
          (deletion.cSkeletonBondEquiv bond) := by
  let sourceAtom := definition57ExactBondUpperCAtom
    source.wellFormed.linePathWellFormed bond
  let targetAtom := definition57ExactBondUpperCAtom
    target.wellFormed.linePathWellFormed
      (deletion.cSkeletonBondEquiv bond)
  have hsource : sourceAtom ∈ source.data.incidence.cAtomsAtEdgeSide
      (source.data.incidence.orientedCSkeletonEdge
        source.wellFormed.linePathWellFormed bond.1).lastEdge .bottom :=
    definition57ExactBondUpperCAtom_mem
      source.wellFormed.linePathWellFormed bond
  have hmapped : deletion.cAtomEquiv sourceAtom ∈
      target.data.incidence.cAtomsAtEdgeSide
        (target.data.incidence.orientedCSkeletonEdge
          target.wellFormed.linePathWellFormed
          (deletion.cSkeletonEdgeEquiv bond.1)).lastEdge .bottom :=
    (deletion.mem_upperBoundary_map_iff bond.1 sourceAtom).mpr hsource
  have htarget : targetAtom ∈ target.data.incidence.cAtomsAtEdgeSide
      (target.data.incidence.orientedCSkeletonEdge
        target.wellFormed.linePathWellFormed
        (deletion.cSkeletonBondEquiv bond).1).lastEdge .bottom :=
    definition57ExactBondUpperCAtom_mem
      target.wellFormed.linePathWellFormed
        (deletion.cSkeletonBondEquiv bond)
  apply Subtype.ext
  apply target.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
    ((target.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp hmapped)
  exact (target.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp htarget

/-- The lower endpoint in the cluster-restricted multigraph commutes with
the restricted vertex and bond equivalences. -/
theorem exactClusterBondLowerEndpoint_map
    (deletion : ODeletion source.data target.data)
    (cluster : Definition57ExactCluster source)
    (bond : Definition57ExactClusterBond source cluster) :
    deletion.exactClusterCAtomEquiv cluster
        (definition57ExactClusterBondLowerEndpoint source cluster bond) =
      definition57ExactClusterBondLowerEndpoint target
        (deletion.deletedClusterEquiv cluster)
        (deletion.exactClusterBondEquiv cluster bond) := by
  apply Subtype.ext
  exact deletion.exactBondLowerCAtom_map bond.1

/-- The upper endpoint in the cluster-restricted multigraph commutes with
the restricted vertex and bond equivalences. -/
theorem exactClusterBondUpperEndpoint_map
    (deletion : ODeletion source.data target.data)
    (cluster : Definition57ExactCluster source)
    (bond : Definition57ExactClusterBond source cluster) :
    deletion.exactClusterCAtomEquiv cluster
        (definition57ExactClusterBondUpperEndpoint source cluster bond) =
      definition57ExactClusterBondUpperEndpoint target
        (deletion.deletedClusterEquiv cluster)
        (deletion.exactClusterBondEquiv cluster bond) := by
  apply Subtype.ext
  exact deletion.exactBondUpperCAtom_map bond.1

/-- Carrier-exact isomorphism of the literal post-deletion bond multigraphs
for one exact cluster. -/
def exactClusterBondMultigraphIso
    (deletion : ODeletion source.data target.data)
    (cluster : Definition57ExactCluster source) :
    FiniteUndirectedMultigraphIso
      (definition57ExactClusterBondMultigraph source cluster)
      (definition57ExactClusterBondMultigraph target
        (deletion.deletedClusterEquiv cluster)) where
  vertexEquiv := deletion.exactClusterCAtomEquiv cluster
  edgeEquiv := deletion.exactClusterBondEquiv cluster
  endpoints_map := by
    intro bond
    change Sym2.mk
        (definition57ExactClusterBondLowerEndpoint target
          (deletion.deletedClusterEquiv cluster)
          (deletion.exactClusterBondEquiv cluster bond))
        (definition57ExactClusterBondUpperEndpoint target
          (deletion.deletedClusterEquiv cluster)
          (deletion.exactClusterBondEquiv cluster bond)) =
      Sym2.map (deletion.exactClusterCAtomEquiv cluster)
        (Sym2.mk
          (definition57ExactClusterBondLowerEndpoint source cluster bond)
          (definition57ExactClusterBondUpperEndpoint source cluster bond))
    rw [Sym2.map_mk, deletion.exactClusterBondLowerEndpoint_map,
      deletion.exactClusterBondUpperEndpoint_map]

/-- Exact cluster recollision number is invariant under one certified
O-deletion.  The empty C-atom case is included because the multigraph
isomorphism is total on the empty vertex and bond carriers. -/
theorem exactClusterRecollisionNumber_eq
    (deletion : ODeletion source.data target.data)
    (cluster : Definition57ExactCluster source) :
    definition57ExactClusterRecollisionNumber source cluster =
      definition57ExactClusterRecollisionNumber target
        (deletion.deletedClusterEquiv cluster) := by
  exact (deletion.exactClusterBondMultigraphIso cluster).circuitRank_eq

end ODeletion

end

end Boltzmann.Molecule
