module

public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.Molecule.DeletedClusterGraph
public import Boltzmann.Molecule.Isomorphism

/-!
# Exact component and deleted-cluster transport under molecule isomorphism

The exact carriers used in Definitions 3.11 and 5.7 are quotients of raw
edge identities.  A `RawIncidenceIso` preserves every generating incidence,
so it must preserve both complete-molecule connectivity and connectivity
after deletion of all O-atoms.  This file constructs the resulting quotient
equivalences explicitly.

These transports preserve raw identity only up to the supplied carrier
renaming.  They do not identify physically different labelings and do not
assert any equation-(5.25) or equation-(5.26) reindexing.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

namespace RawIncidenceIso

noncomputable section

/-! ## Complete-molecule components -/

/-- One complete-molecule adjacency step is preserved by exact incidence
renaming. -/
theorem moleculeEdgeAdjacent_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    {first second : source.Edge}
    (hadjacent : source.MoleculeEdgeAdjacent first second) :
    target.MoleculeEdgeAdjacent
      (iso.edgeEquiv first) (iso.edgeEquiv second) := by
  rcases hadjacent with
    ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
  exact ⟨iso.atomEquiv atom, firstSide, secondSide,
    iso.edgeAtAtomOnSide hfirst, iso.edgeAtAtomOnSide hsecond⟩

/-- Complete-molecule adjacency is preserved and reflected by exact
incidence renaming. -/
theorem moleculeEdgeAdjacent_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (first second : source.Edge) :
    target.MoleculeEdgeAdjacent
        (iso.edgeEquiv first) (iso.edgeEquiv second) ↔
      source.MoleculeEdgeAdjacent first second := by
  constructor
  · intro hadjacent
    have hpulled := iso.symm.moleculeEdgeAdjacent_map hadjacent
    simpa [RawIncidenceIso.symm] using hpulled
  · exact iso.moleculeEdgeAdjacent_map

/-- Complete-molecule connectivity is preserved by exact incidence
renaming. -/
theorem sameMoleculeComponent_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    {first second : source.Edge}
    (hsame : source.SameMoleculeComponent first second) :
    target.SameMoleculeComponent
      (iso.edgeEquiv first) (iso.edgeEquiv second) := by
  induction hsame with
  | rel first second hadjacent =>
      exact Relation.EqvGen.rel _ _
        (iso.moleculeEdgeAdjacent_map hadjacent)
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- Pulling target complete-molecule connectivity back through the inverse
renaming preserves connectivity. -/
theorem sameMoleculeComponent_symm_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    {first second : target.Edge}
    (hsame : target.SameMoleculeComponent first second) :
    source.SameMoleculeComponent
      (iso.edgeEquiv.symm first) (iso.edgeEquiv.symm second) := by
  simpa [RawIncidenceIso.symm] using
    iso.symm.sameMoleculeComponent_map hsame

/-- Complete-molecule connectivity is invariant under exact incidence
renaming. -/
theorem sameMoleculeComponent_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (first second : source.Edge) :
    target.SameMoleculeComponent
        (iso.edgeEquiv first) (iso.edgeEquiv second) ↔
      source.SameMoleculeComponent first second := by
  constructor
  · intro hsame
    simpa using iso.sameMoleculeComponent_symm_map hsame
  · exact iso.sameMoleculeComponent_map

/-- Exact equivalence of complete-molecule component carriers. -/
def moleculeComponentEquiv {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    source.MoleculeComponent ≃ target.MoleculeComponent where
  toFun := Quotient.map iso.edgeEquiv fun _ _ hsame =>
    iso.sameMoleculeComponent_map hsame
  invFun := Quotient.map iso.edgeEquiv.symm fun _ _ hsame =>
    iso.sameMoleculeComponent_symm_map hsame
  left_inv component := by
    refine Quotient.inductionOn component ?_
    intro edge
    change Quotient.mk _ (iso.edgeEquiv.symm (iso.edgeEquiv edge)) =
      Quotient.mk _ edge
    rw [iso.edgeEquiv.symm_apply_apply]
  right_inv component := by
    refine Quotient.inductionOn component ?_
    intro edge
    change Quotient.mk _ (iso.edgeEquiv (iso.edgeEquiv.symm edge)) =
      Quotient.mk _ edge
    rw [iso.edgeEquiv.apply_symm_apply]

@[simp]
theorem moleculeComponentEquiv_componentOfEdge
    {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (edge : source.Edge) :
    iso.moleculeComponentEquiv (source.moleculeComponentOfEdge edge) =
      target.moleculeComponentOfEdge (iso.edgeEquiv edge) :=
  rfl

/-- The component owner of a particle line commutes with exact carrier
renaming. -/
theorem moleculeComponentEquiv_componentOfLine
    {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (ends : source.LineEndWellFormed) (line : source.Line) :
    iso.moleculeComponentEquiv
        (source.moleculeComponentOfLine ends line) =
      target.moleculeComponentOfLine
        (iso.lineEndWellFormed ends) (iso.lineEquiv line) := by
  unfold RawIncidence.moleculeComponentOfLine
  rw [iso.bottomEndOf_map ends line]
  rfl

/-! ## Exact clusters after deleting all O-atoms -/

/-- Directed serial passage through an O-atom is preserved by exact
incidence renaming. -/
theorem oSerialNext_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    {lower upper : source.Edge}
    (hnext : source.OSerialNext lower upper) :
    target.OSerialNext (iso.edgeEquiv lower) (iso.edgeEquiv upper) := by
  rcases hnext with ⟨atom, hkind, hserial⟩
  exact ⟨iso.atomEquiv atom,
    (iso.atomKind_map atom).trans hkind,
    iso.serialAt hserial⟩

/-- Directed O-serial passage is preserved and reflected. -/
theorem oSerialNext_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (lower upper : source.Edge) :
    target.OSerialNext (iso.edgeEquiv lower) (iso.edgeEquiv upper) ↔
      source.OSerialNext lower upper := by
  constructor
  · intro hnext
    have hpulled := iso.symm.oSerialNext_map hnext
    simpa [RawIncidenceIso.symm] using hpulled
  · exact iso.oSerialNext_map

/-- Unoriented O-serial adjacency is preserved by exact incidence
renaming. -/
theorem oSerialAdjacent_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    {first second : source.Edge}
    (hadjacent : source.OSerialAdjacent first second) :
    target.OSerialAdjacent
      (iso.edgeEquiv first) (iso.edgeEquiv second) := by
  rcases hadjacent with hforward | hbackward
  · exact Or.inl (iso.oSerialNext_map hforward)
  · exact Or.inr (iso.oSerialNext_map hbackward)

/-- Unoriented O-serial adjacency is preserved and reflected. -/
theorem oSerialAdjacent_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (first second : source.Edge) :
    target.OSerialAdjacent
        (iso.edgeEquiv first) (iso.edgeEquiv second) ↔
      source.OSerialAdjacent first second := by
  constructor
  · intro hadjacent
    have hpulled := iso.symm.oSerialAdjacent_map hadjacent
    simpa [RawIncidenceIso.symm] using hpulled
  · exact iso.oSerialAdjacent_map

/-- One exact post-O-deletion adjacency step is preserved by exact
incidence renaming. -/
theorem deletedClusterAdjacent_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    {first second : source.Edge}
    (hadjacent : source.DeletedClusterAdjacent first second) :
    target.DeletedClusterAdjacent
      (iso.edgeEquiv first) (iso.edgeEquiv second) := by
  rcases hadjacent with hC | hO
  · rcases hC with
      ⟨atom, firstSide, secondSide, hkind, hfirst, hsecond⟩
    exact Or.inl ⟨iso.atomEquiv atom, firstSide, secondSide,
      (iso.atomKind_map atom).trans hkind,
      iso.edgeAtAtomOnSide hfirst, iso.edgeAtAtomOnSide hsecond⟩
  · exact Or.inr (iso.oSerialAdjacent_map hO)

/-- Exact post-O-deletion adjacency is preserved and reflected. -/
theorem deletedClusterAdjacent_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (first second : source.Edge) :
    target.DeletedClusterAdjacent
        (iso.edgeEquiv first) (iso.edgeEquiv second) ↔
      source.DeletedClusterAdjacent first second := by
  constructor
  · intro hadjacent
    have hpulled := iso.symm.deletedClusterAdjacent_map hadjacent
    simpa [RawIncidenceIso.symm] using hpulled
  · exact iso.deletedClusterAdjacent_map

/-- Exact deleted-cluster connectivity is preserved by exact incidence
renaming. -/
theorem sameDeletedCluster_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    {first second : source.Edge}
    (hsame : source.SameDeletedCluster first second) :
    target.SameDeletedCluster
      (iso.edgeEquiv first) (iso.edgeEquiv second) := by
  induction hsame with
  | rel first second hadjacent =>
      exact Relation.EqvGen.rel _ _
        (iso.deletedClusterAdjacent_map hadjacent)
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- Pulling target deleted-cluster connectivity back through the inverse
renaming preserves connectivity. -/
theorem sameDeletedCluster_symm_map {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    {first second : target.Edge}
    (hsame : target.SameDeletedCluster first second) :
    source.SameDeletedCluster
      (iso.edgeEquiv.symm first) (iso.edgeEquiv.symm second) := by
  simpa [RawIncidenceIso.symm] using iso.symm.sameDeletedCluster_map hsame

/-- Exact deleted-cluster connectivity is invariant under exact incidence
renaming. -/
theorem sameDeletedCluster_iff {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (first second : source.Edge) :
    target.SameDeletedCluster
        (iso.edgeEquiv first) (iso.edgeEquiv second) ↔
      source.SameDeletedCluster first second := by
  constructor
  · intro hsame
    simpa using iso.sameDeletedCluster_symm_map hsame
  · exact iso.sameDeletedCluster_map

/-- Exact equivalence of the all-O-deleted cluster carriers. -/
def deletedClusterEquiv {source target : RawIncidence}
    (iso : RawIncidenceIso source target) :
    source.DeletedCluster ≃ target.DeletedCluster where
  toFun := Quotient.map iso.edgeEquiv fun _ _ hsame =>
    iso.sameDeletedCluster_map hsame
  invFun := Quotient.map iso.edgeEquiv.symm fun _ _ hsame =>
    iso.sameDeletedCluster_symm_map hsame
  left_inv cluster := by
    refine Quotient.inductionOn cluster ?_
    intro edge
    change Quotient.mk _ (iso.edgeEquiv.symm (iso.edgeEquiv edge)) =
      Quotient.mk _ edge
    rw [iso.edgeEquiv.symm_apply_apply]
  right_inv cluster := by
    refine Quotient.inductionOn cluster ?_
    intro edge
    change Quotient.mk _ (iso.edgeEquiv (iso.edgeEquiv.symm edge)) =
      Quotient.mk _ edge
    rw [iso.edgeEquiv.apply_symm_apply]

@[simp]
theorem deletedClusterEquiv_clusterOfEdge
    {source target : RawIncidence}
    (iso : RawIncidenceIso source target) (edge : source.Edge) :
    iso.deletedClusterEquiv (source.deletedClusterOfEdge edge) =
      target.deletedClusterOfEdge (iso.edgeEquiv edge) :=
  rfl

/-- The canonical map from an exact deleted cluster to its complete
molecule component commutes with exact carrier renaming. -/
theorem deletedClusterToMoleculeComponent_map
    {source target : RawIncidence}
    (iso : RawIncidenceIso source target)
    (cluster : source.DeletedCluster) :
    target.deletedClusterToMoleculeComponent
        (iso.deletedClusterEquiv cluster) =
      iso.moleculeComponentEquiv
        (source.deletedClusterToMoleculeComponent cluster) := by
  refine Quotient.inductionOn cluster ?_
  intro edge
  rfl

end

end RawIncidenceIso

end Boltzmann.Molecule
