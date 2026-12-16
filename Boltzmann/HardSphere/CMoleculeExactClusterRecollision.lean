module

public import Boltzmann.HardSphere.ExactPenroseClusters
public import Boltzmann.Molecule.CMoleculeCSkeleton
public import Boltzmann.Molecule.RecollisionMultigraph

/-!
# Exact deleted clusters inside a C-molecule

For a C-molecule, deleting all O-atoms changes nothing.  This file identifies
the exact cluster bond multigraph with the literal raw bond multigraph induced
on the corresponding complete molecule component.  The resulting theorem
equates the exact cluster recollision number with
`moleculeComponentRecollisionNumber`, including atom-free components.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

/-- The finite raw atom set in the complete component containing an exact
cluster. -/
abbrev Definition57ExactClusterComponentAtomSet
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :=
  M.data.incidence.moleculeComponentAtoms
    (definition57ExactComponentOfCluster M cluster)

/-- In a C-molecule, exact-cluster C-atom membership is the same as raw atom
membership in the corresponding complete component. -/
theorem definition57_mem_exactClusterCAtoms_iff_mem_componentAtoms_of_isCMolecule
    (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    (cluster : Definition57ExactCluster M) (atom : M.data.incidence.CAtom) :
    atom ∈ definition57ExactClusterCAtoms M cluster ↔
      atom.1 ∈ Definition57ExactClusterComponentAtomSet M cluster := by
  rw [definition57_mem_exactClusterCAtoms_iff,
    M.data.incidence.mem_moleculeComponentAtoms]
  constructor
  · rintro ⟨edge, side, hedgeOwner, hincidence⟩
    refine ⟨edge, side, ?_, hincidence⟩
    change M.data.incidence.moleculeComponentOfEdge edge =
      M.data.incidence.deletedClusterToMoleculeComponent cluster
    exact congrArg M.data.incidence.deletedClusterToMoleculeComponent
      hedgeOwner
  · rintro ⟨edge, side, hedgeComponent, hincidence⟩
    refine ⟨edge, side, ?_, hincidence⟩
    apply hC.deletedClusterEquivMoleculeComponent.injective
    change M.data.incidence.moleculeComponentOfEdge edge =
      M.data.incidence.deletedClusterToMoleculeComponent cluster
    exact hedgeComponent

/-- Exact equivalence between the retained cluster C-atoms and the raw atom
fiber of the corresponding complete component. -/
def definition57ExactClusterCAtomEquivComponentAtom
    (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    (cluster : Definition57ExactCluster M) :
    Definition57ExactClusterCAtom M cluster ≃
      M.data.incidence.AtomIn
        (Definition57ExactClusterComponentAtomSet M cluster) where
  toFun atom := ⟨atom.1.1,
    (definition57_mem_exactClusterCAtoms_iff_mem_componentAtoms_of_isCMolecule
      M hC cluster atom.1).mp atom.2⟩
  invFun atom := ⟨⟨atom.1, hC atom.1⟩,
    (definition57_mem_exactClusterCAtoms_iff_mem_componentAtoms_of_isCMolecule
      M hC cluster ⟨atom.1, hC atom.1⟩).mpr atom.2⟩
  left_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv atom := by
    apply Subtype.ext
    rfl

/-- The unique raw bond represented by an exact C-skeleton bond has the same
deleted-cluster owner. -/
theorem definition57ExactClusterBond_raw_owner_of_isCMolecule
    (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    (cluster : Definition57ExactCluster M)
    (bond : Definition57ExactClusterBond M cluster) :
    M.data.incidence.deletedClusterOfEdge
        (hC.cSkeletonBondEquivBondEdge
          M.wellFormed.linePathWellFormed bond.1).1 = cluster := by
  change M.data.incidence.deletedClusterOfEdge
      (hC.cSkeletonEdgeRepresentative bond.1.1) = cluster
  have hfirst := hC.orientedCSkeletonEdge_firstEdge
    M.wellFormed.linePathWellFormed bond.1.1
  rw [← hfirst]
  exact bond.2

/-- An atom incident to a raw edge has the same complete component owner as
that edge. -/
theorem moleculeComponentOfEdge_eq_of_atom_mem_componentAtoms
    (M : LabeledMolecule)
    (component : M.data.incidence.MoleculeComponent)
    (edge : M.data.incidence.Edge) (atom : M.data.incidence.Atom)
    (side : Side)
    (hincidence : M.data.incidence.EdgeAtAtomOnSide atom side edge)
    (hatom : atom ∈ M.data.incidence.moleculeComponentAtoms component) :
    M.data.incidence.moleculeComponentOfEdge edge = component := by
  rw [M.data.incidence.mem_moleculeComponentAtoms] at hatom
  rcases hatom with ⟨anchor, anchorSide, hanchor, hanchorIncidence⟩
  have hsame : M.data.incidence.SameMoleculeComponent anchor edge :=
    Relation.EqvGen.rel _ _
      ⟨atom, anchorSide, side, hanchorIncidence, hincidence⟩
  exact ((M.data.incidence.moleculeComponentOfEdge_eq_iff anchor edge).mpr
    hsame).symm.trans hanchor

/-- The global C-skeleton bond/raw-bond equivalence restricts exactly to one
cluster/component fiber. -/
def definition57ExactClusterBondEquivComponentBond
    (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    (cluster : Definition57ExactCluster M) :
    Definition57ExactClusterBond M cluster ≃
      M.data.incidence.BondIn M.wellFormed.bondOrientation
        (Definition57ExactClusterComponentAtomSet M cluster) where
  toFun bond := by
    let rawBond := hC.cSkeletonBondEquivBondEdge
      M.wellFormed.linePathWellFormed bond.1
    have howner : M.data.incidence.moleculeComponentOfEdge rawBond.1 =
        definition57ExactComponentOfCluster M cluster := by
      change M.data.incidence.deletedClusterToMoleculeComponent
          (M.data.incidence.deletedClusterOfEdge rawBond.1) =
        M.data.incidence.deletedClusterToMoleculeComponent cluster
      rw [definition57ExactClusterBond_raw_owner_of_isCMolecule
        M hC cluster bond]
    refine ⟨rawBond, (M.data.incidence.mem_bondsWithin
      M.wellFormed.bondOrientation _ rawBond).mpr ⟨?_, ?_⟩⟩
    · rw [M.data.incidence.mem_moleculeComponentAtoms]
      refine ⟨rawBond.1, .bottom, howner, ?_⟩
      rw [M.data.incidence.edgeAtAtomOnSide_iff]
      exact ⟨M.wellFormed.bondOrientation.portOnSide rawBond .bottom,
        rfl, by simp, by simp⟩
    · rw [M.data.incidence.mem_moleculeComponentAtoms]
      refine ⟨rawBond.1, .top, howner, ?_⟩
      rw [M.data.incidence.edgeAtAtomOnSide_iff]
      exact ⟨M.wellFormed.bondOrientation.portOnSide rawBond .top,
        rfl, by simp, by simp⟩
  invFun bond := by
    let skeletonBond :=
      (hC.cSkeletonBondEquivBondEdge
        M.wellFormed.linePathWellFormed).symm bond.1
    refine ⟨skeletonBond, ?_⟩
    have hmem := (M.data.incidence.mem_bondsWithin
      M.wellFormed.bondOrientation _ bond.1).mp bond.2
    have hparentIncidence : M.data.incidence.EdgeAtAtomOnSide
        (M.wellFormed.bondOrientation.parentAtom bond.1) .bottom bond.1.1 := by
      rw [M.data.incidence.edgeAtAtomOnSide_iff]
      exact ⟨M.wellFormed.bondOrientation.portOnSide bond.1 .bottom,
        rfl, by simp, by simp⟩
    have hcomponent : M.data.incidence.moleculeComponentOfEdge bond.1.1 =
        definition57ExactComponentOfCluster M cluster :=
      moleculeComponentOfEdge_eq_of_atom_mem_componentAtoms M _ bond.1.1
        (M.wellFormed.bondOrientation.parentAtom bond.1) .bottom
        hparentIncidence hmem.1
    have hcluster : M.data.incidence.deletedClusterOfEdge bond.1.1 =
        cluster := by
      apply hC.deletedClusterEquivMoleculeComponent.injective
      exact hcomponent
    have hskeletonRaw : hC.cSkeletonBondEquivBondEdge
        M.wellFormed.linePathWellFormed skeletonBond = bond.1 :=
      (hC.cSkeletonBondEquivBondEdge
        M.wellFormed.linePathWellFormed).apply_symm_apply bond.1
    have hrepresentative : hC.cSkeletonEdgeRepresentative skeletonBond.1 =
        bond.1.1 := congrArg Subtype.val hskeletonRaw
    have hfirst := hC.orientedCSkeletonEdge_firstEdge
      M.wellFormed.linePathWellFormed skeletonBond.1
    change M.data.incidence.deletedClusterOfEdge
      (M.data.incidence.orientedCSkeletonEdge
        M.wellFormed.linePathWellFormed skeletonBond.1).firstEdge = cluster
    rw [hfirst, hrepresentative]
    exact hcluster
  left_inv bond := by
    apply Subtype.ext
    exact (hC.cSkeletonBondEquivBondEdge
      M.wellFormed.linePathWellFormed).symm_apply_apply bond.1
  right_inv bond := by
    apply Subtype.ext
    exact (hC.cSkeletonBondEquivBondEdge
      M.wellFormed.linePathWellFormed).apply_symm_apply bond.1

/-- In a C-molecule, the exact lower C-skeleton endpoint is the child atom
of the corresponding oriented raw bond. -/
theorem definition57ExactBondLowerCAtom_eq_childAtom_of_isCMolecule
    (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    (bond : M.data.incidence.CSkeletonBond
      M.wellFormed.linePathWellFormed) :
    (definition57ExactBondLowerCAtom
      M.wellFormed.linePathWellFormed bond).1 =
      M.wellFormed.bondOrientation.childAtom
        (hC.cSkeletonBondEquivBondEdge
          M.wellFormed.linePathWellFormed bond) := by
  let rawBond := hC.cSkeletonBondEquivBondEdge
    M.wellFormed.linePathWellFormed bond
  have hfirst := hC.orientedCSkeletonEdge_firstEdge
    M.wellFormed.linePathWellFormed bond.1
  apply M.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
    ((M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (definition57ExactBondLowerCAtom_mem
        M.wellFormed.linePathWellFormed bond))
  rw [M.data.incidence.edgeAtAtomOnSide_iff]
  refine ⟨M.wellFormed.bondOrientation.portOnSide rawBond .top,
    rfl, by simp, ?_⟩
  rw [hfirst]
  rw [M.wellFormed.bondOrientation.portEdge_portOnSide]
  rfl

/-- In a C-molecule, the exact upper C-skeleton endpoint is the parent atom
of the corresponding oriented raw bond. -/
theorem definition57ExactBondUpperCAtom_eq_parentAtom_of_isCMolecule
    (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    (bond : M.data.incidence.CSkeletonBond
      M.wellFormed.linePathWellFormed) :
    (definition57ExactBondUpperCAtom
      M.wellFormed.linePathWellFormed bond).1 =
      M.wellFormed.bondOrientation.parentAtom
        (hC.cSkeletonBondEquivBondEdge
          M.wellFormed.linePathWellFormed bond) := by
  let rawBond := hC.cSkeletonBondEquivBondEdge
    M.wellFormed.linePathWellFormed bond
  have hlast := hC.orientedCSkeletonEdge_lastEdge
    M.wellFormed.linePathWellFormed bond.1
  apply M.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
    ((M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
      (definition57ExactBondUpperCAtom_mem
        M.wellFormed.linePathWellFormed bond))
  rw [M.data.incidence.edgeAtAtomOnSide_iff]
  refine ⟨M.wellFormed.bondOrientation.portOnSide rawBond .bottom,
    rfl, by simp, ?_⟩
  rw [hlast]
  rw [M.wellFormed.bondOrientation.portEdge_portOnSide]
  rfl

/-- Carrier-exact isomorphism between one exact cluster bond multigraph and
the raw induced bond multigraph of its complete C-component. -/
def definition57ExactClusterBondMultigraphIsoComponent
    (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    (cluster : Definition57ExactCluster M) :
    FiniteUndirectedMultigraphIso
      (definition57ExactClusterBondMultigraph M cluster)
      (M.data.incidence.inducedBondMultigraph
        M.wellFormed.bondOrientation
        (Definition57ExactClusterComponentAtomSet M cluster)) where
  vertexEquiv := definition57ExactClusterCAtomEquivComponentAtom M hC cluster
  edgeEquiv := definition57ExactClusterBondEquivComponentBond M hC cluster
  endpoints_map := by
    intro bond
    let rawBond := hC.cSkeletonBondEquivBondEdge
      M.wellFormed.linePathWellFormed bond.1
    change Sym2.mk
        ⟨M.wellFormed.bondOrientation.parentAtom rawBond, _⟩
        ⟨M.wellFormed.bondOrientation.childAtom rawBond, _⟩ =
      Sym2.map (definition57ExactClusterCAtomEquivComponentAtom M hC cluster)
        (Sym2.mk
          (definition57ExactClusterBondLowerEndpoint M cluster bond)
          (definition57ExactClusterBondUpperEndpoint M cluster bond))
    rw [Sym2.map_mk]
    apply Sym2.eq_iff.mpr
    right
    constructor <;> apply Subtype.ext
    · exact definition57ExactBondUpperCAtom_eq_parentAtom_of_isCMolecule
        M hC bond.1 |>.symm
    · exact definition57ExactBondLowerCAtom_eq_childAtom_of_isCMolecule
        M hC bond.1 |>.symm

/-- Exact cluster recollision number equals Definition 3.13's recollision
number of the corresponding complete component in a C-molecule. -/
theorem definition57ExactClusterRecollisionNumber_eq_component_of_isCMolecule
    (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    (cluster : Definition57ExactCluster M) :
    definition57ExactClusterRecollisionNumber M cluster =
      M.data.incidence.moleculeComponentRecollisionNumber
        M.wellFormed.bondOrientation
        (definition57ExactComponentOfCluster M cluster) := by
  rw [RawIncidence.moleculeComponentRecollisionNumber]
  exact (definition57ExactClusterBondMultigraphIsoComponent M hC cluster)
    |>.circuitRank_eq.trans
      (M.data.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber
        M.wellFormed.bondOrientation
        (Definition57ExactClusterComponentAtomSet M cluster))

end

end Boltzmann.HardSphere
