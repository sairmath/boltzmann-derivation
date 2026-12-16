module

public import Boltzmann.Molecule.ExactClusterIsomorphism

/-!
# Deleted-cluster graph transport under exact incidence isomorphism

The auxiliary graph of Definition 3.11 has exact deleted clusters as its
vertices and the original O-atom identities as its edges.  An exact
`RawIncidenceIso` therefore induces equivalences on both carriers.  This file
proves that the two equivalences commute with the literal endpoint map.

The edge equivalence is the subtype restriction of the atom equivalence, so
distinct parallel O-atoms remain distinct.  Endpoint commutation is proved
from the two serial branches through each O-atom, rather than from graph
cardinalities.  Consequently loops are preserved as loops as well.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

namespace RawIncidenceIso

noncomputable section

/-! ## Exact O-atom transport -/

/-- Restrict the exact atom renaming to the subtype of O-atoms. -/
def oAtomEquiv {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    source.OAtom ≃ target.OAtom where
  toFun atom :=
    ⟨iso.atomEquiv atom.1, (iso.atomKind_map atom.1).trans atom.2⟩
  invFun atom :=
    ⟨iso.atomEquiv.symm atom.1, by
      exact (iso.symm.atomKind_map atom.1).trans atom.2⟩
  left_inv atom := by
    apply Subtype.ext
    exact iso.atomEquiv.symm_apply_apply atom.1
  right_inv atom := by
    apply Subtype.ext
    exact iso.atomEquiv.apply_symm_apply atom.1

@[simp]
theorem oAtomEquiv_val {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (atom : source.OAtom) :
    (iso.oAtomEquiv atom).1 = iso.atomEquiv atom.1 :=
  rfl

/-! ## Serial-branch endpoint transport -/

/-- An O-atom joining two exact deleted clusters continues to join the
transported clusters after exact incidence renaming. -/
theorem oAtomJoinsDeletedClusters_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    {atom : source.OAtom} {first second : source.DeletedCluster}
    (hjoins : source.OAtomJoinsDeletedClusters atom first second) :
    target.OAtomJoinsDeletedClusters (iso.oAtomEquiv atom)
      (iso.deletedClusterEquiv first) (iso.deletedClusterEquiv second) := by
  rcases hjoins with
    ⟨firstLower, firstUpper, secondLower, secondUpper,
      hfirstSerial, hsecondSerial, hlines, hfirstOwner, hsecondOwner⟩
  refine ⟨iso.edgeEquiv firstLower, iso.edgeEquiv firstUpper,
    iso.edgeEquiv secondLower, iso.edgeEquiv secondUpper,
    iso.serialAt hfirstSerial, iso.serialAt hsecondSerial, ?_, ?_, ?_⟩
  · intro hline
    apply hlines
    apply iso.lineEquiv.injective
    simpa only [iso.lineOfEdge_map] using hline
  · rw [← iso.deletedClusterEquiv_clusterOfEdge, hfirstOwner]
  · rw [← iso.deletedClusterEquiv_clusterOfEdge, hsecondOwner]

/-- The exact two-cluster incidence relation of an O-atom is preserved and
reflected by exact incidence renaming. -/
theorem oAtomJoinsDeletedClusters_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (atom : source.OAtom)
    (first second : source.DeletedCluster) :
    target.OAtomJoinsDeletedClusters (iso.oAtomEquiv atom)
        (iso.deletedClusterEquiv first) (iso.deletedClusterEquiv second) ↔
      source.OAtomJoinsDeletedClusters atom first second := by
  constructor
  · rintro ⟨firstLower, firstUpper, secondLower, secondUpper,
      hfirstSerial, hsecondSerial, hlines, hfirstOwner, hsecondOwner⟩
    refine ⟨iso.edgeEquiv.symm firstLower, iso.edgeEquiv.symm firstUpper,
      iso.edgeEquiv.symm secondLower, iso.edgeEquiv.symm secondUpper,
      ?_, ?_, ?_, ?_, ?_⟩
    · simpa [RawIncidenceIso.symm, oAtomEquiv] using
        iso.symm.serialAt hfirstSerial
    · simpa [RawIncidenceIso.symm, oAtomEquiv] using
        iso.symm.serialAt hsecondSerial
    · intro hline
      apply hlines
      apply iso.lineEquiv.symm.injective
      simpa [RawIncidenceIso.symm] using
        (iso.symm.lineOfEdge_map firstLower).symm.trans
          (hline.trans (iso.symm.lineOfEdge_map secondLower))
    · apply iso.deletedClusterEquiv.injective
      rw [iso.deletedClusterEquiv_clusterOfEdge,
        iso.edgeEquiv.apply_symm_apply]
      exact hfirstOwner
    · apply iso.deletedClusterEquiv.injective
      rw [iso.deletedClusterEquiv_clusterOfEdge,
        iso.edgeEquiv.apply_symm_apply]
      exact hsecondOwner
  · exact iso.oAtomJoinsDeletedClusters_map

/-- The literal unordered deleted-cluster endpoint pair commutes with exact
incidence renaming. -/
theorem deletedClusterEndpoints_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (hpath : source.LinePathWellFormed)
    (hbottom : source.AtomsHaveTwoBottomPorts) (atom : source.OAtom) :
    target.deletedClusterEndpoints (iso.atomsHaveTwoBottomPorts hbottom)
        (iso.oAtomEquiv atom) =
      Sym2.map iso.deletedClusterEquiv
        (source.deletedClusterEndpoints hbottom atom) := by
  rcases Sym2.mk_surjective
      (source.deletedClusterEndpoints hbottom atom) with
    ⟨⟨first, second⟩, hpresentation⟩
  have hsourceEndpoints :
      source.deletedClusterEndpoints hbottom atom = Sym2.mk first second :=
    hpresentation.symm
  have hsourceJoins :
      source.OAtomJoinsDeletedClusters atom first second :=
    (source.deletedClusterEndpoints_eq_iff hpath hbottom atom first second).mp
      hsourceEndpoints
  have htargetEndpoints :
      target.deletedClusterEndpoints (iso.atomsHaveTwoBottomPorts hbottom)
          (iso.oAtomEquiv atom) =
        Sym2.mk (iso.deletedClusterEquiv first)
          (iso.deletedClusterEquiv second) :=
    (target.deletedClusterEndpoints_eq_iff
      (iso.linePathWellFormed hpath) (iso.atomsHaveTwoBottomPorts hbottom)
      (iso.oAtomEquiv atom) (iso.deletedClusterEquiv first)
      (iso.deletedClusterEquiv second)).mpr
        (iso.oAtomJoinsDeletedClusters_map hsourceJoins)
  rw [htargetEndpoints, hsourceEndpoints, Sym2.map_mk]

/-! ## Literal auxiliary multigraph isomorphism -/

/-- Exact incidence renaming induces a carrier-exact isomorphism of the
literal deleted-cluster auxiliary multigraphs. -/
def deletedClusterGraphIso {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (hpath : source.LinePathWellFormed)
    (hbottom : source.AtomsHaveTwoBottomPorts) :
    FiniteUndirectedMultigraphIso
      (source.deletedClusterGraph hbottom)
      (target.deletedClusterGraph (iso.atomsHaveTwoBottomPorts hbottom)) where
  vertexEquiv := iso.deletedClusterEquiv
  edgeEquiv := iso.oAtomEquiv
  endpoints_map := iso.deletedClusterEndpoints_map hpath hbottom

/-- Foresthood of the exact deleted-cluster auxiliary graph is invariant
under exact incidence renaming. -/
theorem deletedClusterGraph_isForest_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (hpath : source.LinePathWellFormed)
    (hbottom : source.AtomsHaveTwoBottomPorts) :
    (source.deletedClusterGraph hbottom).IsForest ↔
      (target.deletedClusterGraph
        (iso.atomsHaveTwoBottomPorts hbottom)).IsForest :=
  (iso.deletedClusterGraphIso hpath hbottom).isForest_iff

/-- Two exact renamings with the same line action induce the same
component correspondence: components are edge classes, and the edges of
one certified particle line lie in one class. -/
theorem moleculeComponentEquiv_eq_of_lineEquiv_eq
    {M M' : RawIncidence} (iso₁ iso₂ : RawIncidenceIso M M')
    (hpath : M'.LinePathWellFormed)
    (hline : ∀ line, iso₁.lineEquiv line = iso₂.lineEquiv line) :
    iso₁.moleculeComponentEquiv = iso₂.moleculeComponentEquiv := by
  apply Equiv.ext
  intro component
  refine Quotient.inductionOn component ?_
  intro edge
  change Quotient.mk _ (iso₁.edgeEquiv edge) =
    Quotient.mk _ (iso₂.edgeEquiv edge)
  apply Quotient.sound
  show M'.SameMoleculeComponent (iso₁.edgeEquiv edge)
    (iso₂.edgeEquiv edge)
  apply RawIncidence.sameMoleculeComponent_of_lineOfEdge_eq hpath
  rw [iso₁.lineOfEdge_map, iso₂.lineOfEdge_map, hline]

end

end RawIncidenceIso

end Boltzmann.Molecule
