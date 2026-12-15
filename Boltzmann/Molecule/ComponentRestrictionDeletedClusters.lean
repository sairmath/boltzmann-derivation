module

public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.Molecule.ComponentRestriction
public import Boltzmann.Molecule.DeletedClusterGraph
public import Boltzmann.Molecule.ODeletionCSkeleton

/-!
# Deleted clusters under restriction to complete molecule components

This file derives the exact all-O-deleted cluster data carried by a supplied
`ComponentRestrictionRealization`.  The realization remains an explicit
hypothesis: no standalone restriction is constructed here.

The selected source graph below has the literal selected source deleted
clusters as vertices and the literal selected source O-atoms as edge
identities.  Its endpoints are inherited from the full source graph.  Thus
parallel O-atoms, loop O-atoms, and clusters represented only by an empty end
are retained.  A carrier-exact multigraph isomorphism identifies this graph
with the deleted-cluster graph of the standalone target.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

noncomputable section

namespace RawIncidence

/-- The all-O-deleted cluster containing a particle line, represented by its
certified bottom end.  This is total for atom-free one-edge lines. -/
def deletedClusterOfLine (M : RawIncidence) (ends : M.LineEndWellFormed)
    (line : M.Line) : M.DeletedCluster :=
  M.deletedClusterOfEdge (ends.bottomEndOf line).1

/-- The deleted-cluster owner of a line has the same complete-component
owner as the line. -/
@[simp]
theorem deletedClusterToMoleculeComponent_deletedClusterOfLine
    (M : RawIncidence) (ends : M.LineEndWellFormed) (line : M.Line) :
    M.deletedClusterToMoleculeComponent
        (M.deletedClusterOfLine ends line) =
      M.moleculeComponentOfLine ends line :=
  rfl

/-- Exact deleted-cluster owner of a represented maximal ov-segment. -/
def deletedClusterOfCSkeletonEdge (M : RawIncidence)
    (segment : M.CSkeletonEdge) : M.DeletedCluster :=
  M.deletedClusterOfEdge (Classical.choose segment.nonempty)

/-- Every raw edge in a represented maximal ov-segment has its exact
deleted-cluster owner. -/
theorem deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
    (M : RawIncidence) (segment : M.CSkeletonEdge) {edge : M.Edge}
    (hedge : edge ∈ segment.1) :
    M.deletedClusterOfEdge edge = M.deletedClusterOfCSkeletonEdge segment := by
  change M.deletedClusterOfEdge edge =
    M.deletedClusterOfEdge (Classical.choose segment.nonempty)
  rw [M.deletedClusterOfEdge_eq_iff]
  have hsame := M.sameMaximalOvSegment_of_mem_maximalOvSegment segment
    hedge (Classical.choose_spec segment.nonempty)
  exact hsame.sameDeletedCluster

/-- The arbitrary representative used by `deletedClusterOfCSkeletonEdge`
has the same exact owner as the first edge of the certified orientation. -/
theorem deletedClusterOfCSkeletonEdge_eq_oriented_firstEdge
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (segment : M.CSkeletonEdge) :
    M.deletedClusterOfCSkeletonEdge segment =
      M.deletedClusterOfEdge
        (M.orientedCSkeletonEdge hpath segment).firstEdge := by
  apply Eq.symm
  apply M.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem segment
  let horiented := M.orientedCSkeletonEdge hpath segment
  have hfirst : horiented.firstEdge ∈ horiented.edges.toFinset := by
    simpa using horiented.firstEdge_mem
  simpa [horiented, M.orientedCSkeletonEdge_toFinset hpath segment]
    using hfirst

/-- The arbitrary representative used by `deletedClusterOfCSkeletonEdge`
has the same exact owner as the last edge of the certified orientation. -/
theorem deletedClusterOfCSkeletonEdge_eq_oriented_lastEdge
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (segment : M.CSkeletonEdge) :
    M.deletedClusterOfCSkeletonEdge segment =
      M.deletedClusterOfEdge
        (M.orientedCSkeletonEdge hpath segment).lastEdge := by
  apply Eq.symm
  apply M.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem segment
  let horiented := M.orientedCSkeletonEdge hpath segment
  have hlast : horiented.lastEdge ∈ horiented.edges.toFinset := by
    simpa using horiented.lastEdge_mem
  simpa [horiented, M.orientedCSkeletonEdge_toFinset hpath segment]
    using hlast

end RawIncidence

/-- Literal line fiber of one all-O-deleted cluster. -/
abbrev DeletedClusterLine (M : RawIncidence) (ends : M.LineEndWellFormed)
    (cluster : M.DeletedCluster) :=
  {line : M.Line // M.deletedClusterOfLine ends line = cluster}

noncomputable instance deletedClusterLineFintype (M : RawIncidence)
    (ends : M.LineEndWellFormed) (cluster : M.DeletedCluster) :
    Fintype (DeletedClusterLine M ends cluster) :=
  Fintype.ofFinite _

/-- Literal deleted-cluster fiber of one complete molecule component. -/
abbrev DeletedClusterInComponent (M : RawIncidence)
    (component : M.MoleculeComponent) :=
  {cluster : M.DeletedCluster //
    M.deletedClusterToMoleculeComponent cluster = component}

noncomputable instance deletedClusterInComponentFintype (M : RawIncidence)
    (component : M.MoleculeComponent) :
    Fintype (DeletedClusterInComponent M component) :=
  Fintype.ofFinite _

/-- Literal retained C-atom fiber of one all-O-deleted cluster. -/
abbrev DeletedClusterCAtom (M : RawIncidence)
    (cluster : M.DeletedCluster) :=
  {atom : M.CAtom //
    ∃ (edge : M.Edge) (side : Side),
      M.deletedClusterOfEdge edge = cluster ∧
        M.EdgeAtAtomOnSide atom.1 side edge}

noncomputable instance deletedClusterCAtomFintype (M : RawIncidence)
    (cluster : M.DeletedCluster) :
    Fintype (DeletedClusterCAtom M cluster) :=
  Fintype.ofFinite _

/-- Literal post-deletion C-skeleton bond fiber of one exact deleted
cluster.  The bond identity is the maximal ov-segment itself, so parallel
bonds remain distinct. -/
abbrev DeletedClusterCSkeletonBond (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (cluster : M.DeletedCluster) :=
  {bond : M.CSkeletonBond hpath //
    M.deletedClusterOfCSkeletonEdge bond.1 = cluster}

noncomputable instance deletedClusterCSkeletonBondFintype
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (cluster : M.DeletedCluster) :
    Fintype (DeletedClusterCSkeletonBond M hpath cluster) :=
  Fintype.ofFinite _

/-- A source C-skeleton edge whose exact deleted-cluster owner lies in a
selected complete component. -/
abbrev ComponentRestrictionCSkeletonEdge (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :=
  {segment : source.incidence.CSkeletonEdge //
    source.incidence.deletedClusterToMoleculeComponent
      (source.incidence.deletedClusterOfCSkeletonEdge segment) ∈ components}

noncomputable instance componentRestrictionCSkeletonEdgeFintype
    (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :
    Fintype (ComponentRestrictionCSkeletonEdge source components) :=
  Fintype.ofFinite _

/-- A literal source post-deletion bond whose maximal ov-segment belongs to
a selected complete component. -/
abbrev ComponentRestrictionCSkeletonBond (source : MoleculeData)
    (hpath : source.incidence.LinePathWellFormed)
    (components : Finset source.incidence.MoleculeComponent) :=
  {bond : source.incidence.CSkeletonBond hpath //
    source.incidence.deletedClusterToMoleculeComponent
      (source.incidence.deletedClusterOfCSkeletonEdge bond.1) ∈ components}

noncomputable instance componentRestrictionCSkeletonBondFintype
    (source : MoleculeData)
    (hpath : source.incidence.LinePathWellFormed)
    (components : Finset source.incidence.MoleculeComponent) :
    Fintype (ComponentRestrictionCSkeletonBond source hpath components) :=
  Fintype.ofFinite _

/-- A source deleted cluster whose complete-component owner is selected. -/
abbrev ComponentRestrictionDeletedCluster (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :=
  {cluster : source.incidence.DeletedCluster //
    source.incidence.deletedClusterToMoleculeComponent cluster ∈ components}

noncomputable instance componentRestrictionDeletedClusterFintype
    (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :
    Fintype (ComponentRestrictionDeletedCluster source components) :=
  Fintype.ofFinite _

/-- A literal source O-atom retained by the component restriction. -/
abbrev ComponentRestrictionOAtom (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :=
  {atom : source.incidence.OAtom //
    atom.1 ∈ source.atomsInMoleculeComponents components}

noncomputable instance componentRestrictionOAtomFintype
    (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :
    Fintype (ComponentRestrictionOAtom source components) :=
  Fintype.ofFinite _

/-- A literal source C-atom retained by the component restriction. -/
abbrev ComponentRestrictionCAtom (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :=
  {atom : source.incidence.CAtom //
    atom.1 ∈ source.atomsInMoleculeComponents components}

noncomputable instance componentRestrictionCAtomFintype
    (source : MoleculeData)
    (components : Finset source.incidence.MoleculeComponent) :
    Fintype (ComponentRestrictionCAtom source components) :=
  Fintype.ofFinite _

namespace RawIncidence

/-- Each oriented boundary side of a post-deletion bond contains exactly
one retained C-atom.  The two sides are counted independently, including
when they contain the same atom in the loop case. -/
theorem cSkeletonBond_boundary_cards (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) :
    let oriented := M.orientedCSkeletonEdge hpath bond.1
    (M.cAtomsAtEdgeSide oriented.firstEdge .top).card = 1 ∧
      (M.cAtomsAtEdgeSide oriented.lastEdge .bottom).card = 1 := by
  let oriented := M.orientedCSkeletonEdge hpath bond.1
  have hslots : M.cSkeletonEndpointSlotNumber hpath bond.1 = 2 :=
    (M.cSkeletonEdgeForm_eq_bond_iff hpath bond.1).mp bond.2
  have hlower := M.card_cAtomsAtEdgeSide_le_one
    hpath oriented.firstEdge .top
  have hupper := M.card_cAtomsAtEdgeSide_le_one
    hpath oriented.lastEdge .bottom
  change
    (M.cAtomsAtEdgeSide oriented.firstEdge .top).card = 1 ∧
      (M.cAtomsAtEdgeSide oriented.lastEdge .bottom).card = 1
  change
    (M.cAtomsAtEdgeSide oriented.firstEdge .top).card +
      (M.cAtomsAtEdgeSide oriented.lastEdge .bottom).card = 2 at hslots
  omega

/-- The unique C-atom in the lower boundary slot of a post-deletion bond. -/
def cSkeletonBondLowerCAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) : M.CAtom :=
  let oriented := M.orientedCSkeletonEdge hpath bond.1
  Classical.choose
    ((Finset.card_pos (s := M.cAtomsAtEdgeSide oriented.firstEdge .top)).mp (by
    rw [(M.cSkeletonBond_boundary_cards hpath bond).1]
    omega))

/-- The unique C-atom in the upper boundary slot of a post-deletion bond. -/
def cSkeletonBondUpperCAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) : M.CAtom :=
  let oriented := M.orientedCSkeletonEdge hpath bond.1
  Classical.choose
    ((Finset.card_pos (s := M.cAtomsAtEdgeSide oriented.lastEdge .bottom)).mp (by
    rw [(M.cSkeletonBond_boundary_cards hpath bond).2]
    omega))

theorem cSkeletonBondLowerCAtom_mem (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) :
    let oriented := M.orientedCSkeletonEdge hpath bond.1
    M.cSkeletonBondLowerCAtom hpath bond ∈
      M.cAtomsAtEdgeSide oriented.firstEdge .top := by
  intro oriented
  exact Classical.choose_spec
    ((Finset.card_pos (s := M.cAtomsAtEdgeSide oriented.firstEdge .top)).mp (by
    rw [(M.cSkeletonBond_boundary_cards hpath bond).1]
    omega))

theorem cSkeletonBondUpperCAtom_mem (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) :
    let oriented := M.orientedCSkeletonEdge hpath bond.1
    M.cSkeletonBondUpperCAtom hpath bond ∈
      M.cAtomsAtEdgeSide oriented.lastEdge .bottom := by
  intro oriented
  exact Classical.choose_spec
    ((Finset.card_pos (s := M.cAtomsAtEdgeSide oriented.lastEdge .bottom)).mp (by
    rw [(M.cSkeletonBond_boundary_cards hpath bond).2]
    omega))

/-- Any C-atom in the lower boundary slot is the selected lower endpoint. -/
theorem eq_cSkeletonBondLowerCAtom_of_mem (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath)
    (atom : M.CAtom)
    (hmem : atom ∈ M.cAtomsAtEdgeSide
      (M.orientedCSkeletonEdge hpath bond.1).firstEdge .top) :
    atom = M.cSkeletonBondLowerCAtom hpath bond := by
  apply Subtype.ext
  exact hpath.eq_atom_of_edgeAtAtomOnSide
    ((M.mem_cAtomsAtEdgeSide _ _ _).mp hmem)
    ((M.mem_cAtomsAtEdgeSide _ _ _).mp
      (M.cSkeletonBondLowerCAtom_mem hpath bond))

/-- Any C-atom in the upper boundary slot is the selected upper endpoint. -/
theorem eq_cSkeletonBondUpperCAtom_of_mem (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath)
    (atom : M.CAtom)
    (hmem : atom ∈ M.cAtomsAtEdgeSide
      (M.orientedCSkeletonEdge hpath bond.1).lastEdge .bottom) :
    atom = M.cSkeletonBondUpperCAtom hpath bond := by
  apply Subtype.ext
  exact hpath.eq_atom_of_edgeAtAtomOnSide
    ((M.mem_cAtomsAtEdgeSide _ _ _).mp hmem)
    ((M.mem_cAtomsAtEdgeSide _ _ _).mp
      (M.cSkeletonBondUpperCAtom_mem hpath bond))

end RawIncidence

/-- Lower endpoint of one cluster-owned post-deletion bond, with exact
deleted-cluster ownership attached. -/
def deletedClusterBondLowerEndpoint (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (cluster : M.DeletedCluster)
    (bond : DeletedClusterCSkeletonBond M hpath cluster) :
    DeletedClusterCAtom M cluster := by
  let oriented := M.orientedCSkeletonEdge hpath bond.1.1
  let atom := M.cSkeletonBondLowerCAtom hpath bond.1
  have hfirst : oriented.firstEdge ∈ bond.1.1.1 := by
    have : oriented.firstEdge ∈ oriented.edges.toFinset := by
      simpa using oriented.firstEdge_mem
    simpa [oriented,
      M.orientedCSkeletonEdge_toFinset hpath bond.1.1] using this
  refine ⟨atom, ⟨oriented.firstEdge, .top, ?_, ?_⟩⟩
  · exact (M.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
      bond.1.1 hfirst).trans bond.2
  · exact (M.mem_cAtomsAtEdgeSide _ _ _).mp
      (M.cSkeletonBondLowerCAtom_mem hpath bond.1)

/-- Upper endpoint of one cluster-owned post-deletion bond, with exact
deleted-cluster ownership attached. -/
def deletedClusterBondUpperEndpoint (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (cluster : M.DeletedCluster)
    (bond : DeletedClusterCSkeletonBond M hpath cluster) :
    DeletedClusterCAtom M cluster := by
  let oriented := M.orientedCSkeletonEdge hpath bond.1.1
  let atom := M.cSkeletonBondUpperCAtom hpath bond.1
  have hlast : oriented.lastEdge ∈ bond.1.1.1 := by
    have : oriented.lastEdge ∈ oriented.edges.toFinset := by
      simpa using oriented.lastEdge_mem
    simpa [oriented,
      M.orientedCSkeletonEdge_toFinset hpath bond.1.1] using this
  refine ⟨atom, ⟨oriented.lastEdge, .bottom, ?_, ?_⟩⟩
  · exact (M.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
      bond.1.1 hlast).trans bond.2
  · exact (M.mem_cAtomsAtEdgeSide _ _ _).mp
      (M.cSkeletonBondUpperCAtom_mem hpath bond.1)

/-- Literal post-deletion bond multigraph of one exact deleted cluster.
Maximal-segment edge identities and the two oriented endpoint slots are
retained, so loops and parallel bonds remain literal. -/
def deletedClusterBondMultigraph (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (cluster : M.DeletedCluster) :
    FiniteUndirectedMultigraph
      (DeletedClusterCAtom M cluster)
      (DeletedClusterCSkeletonBond M hpath cluster) where
  endpoints := fun bond => Sym2.mk
    (deletedClusterBondLowerEndpoint M hpath cluster bond)
    (deletedClusterBondUpperEndpoint M hpath cluster bond)

/-- Circuit rank of the exact post-deletion bond multigraph of one deleted
cluster. -/
def deletedClusterRecollisionNumber (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (cluster : M.DeletedCluster) : ℤ :=
  (deletedClusterBondMultigraph M hpath cluster).circuitRank

/-- Exact cardinal-excess formula for one deleted cluster's recollision
number. -/
theorem deletedClusterRecollisionNumber_eq_card_excess (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (cluster : M.DeletedCluster) :
    deletedClusterRecollisionNumber M hpath cluster =
      (Fintype.card (DeletedClusterCSkeletonBond M hpath cluster) : ℤ) -
        (Fintype.card (DeletedClusterCAtom M cluster) : ℤ) +
          Fintype.card (deletedClusterBondMultigraph M hpath cluster).Component :=
  rfl

/-- Exact deleted-cluster recollision numbers are nonnegative. -/
theorem deletedClusterRecollisionNumber_nonneg (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (cluster : M.DeletedCluster) :
    0 ≤ deletedClusterRecollisionNumber M hpath cluster :=
  (deletedClusterBondMultigraph M hpath cluster).circuitRank_nonneg

namespace ComponentRestrictionRealization

variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}

/-! ## Deleted-cluster connectivity -/

/-- One O-serial step is preserved and reflected on retained source edges. -/
theorem oSerialAdjacent_iff
    (realization : ComponentRestrictionRealization source target components)
    (first second : ComponentRestrictionEdge source components) :
    target.incidence.OSerialAdjacent
        (realization.edgeEquiv first) (realization.edgeEquiv second) ↔
      source.incidence.OSerialAdjacent first.1 second.1 := by
  have mapNext : ∀ (lower upper : ComponentRestrictionEdge source components),
      source.incidence.OSerialNext lower.1 upper.1 →
        target.incidence.OSerialNext
          (realization.edgeEquiv lower) (realization.edgeEquiv upper) := by
    intro lower upper hnext
    rcases hnext with ⟨atom, hkind, hserial⟩
    let retainedAtom : ComponentRestrictionAtom source components :=
      ComponentRestrictionAtom.ofEdgeAt lower atom .bottom hserial.1
    refine ⟨realization.atomEquiv retainedAtom, ?_, ?_⟩
    · exact (realization.atomKind_map retainedAtom).trans hkind
    · exact (realization.serialAt_iff retainedAtom lower upper).mpr hserial
  have reflectNext : ∀ (lower upper : ComponentRestrictionEdge source components),
      target.incidence.OSerialNext
          (realization.edgeEquiv lower) (realization.edgeEquiv upper) →
        source.incidence.OSerialNext lower.1 upper.1 := by
    intro lower upper hnext
    rcases hnext with ⟨atom, hkind, hserial⟩
    let retainedAtom := realization.atomEquiv.symm atom
    have hatomMap : realization.atomEquiv retainedAtom = atom :=
      realization.atomEquiv.apply_symm_apply atom
    have hserialMap : target.incidence.SerialAt
        (realization.atomEquiv retainedAtom)
        (realization.edgeEquiv lower) (realization.edgeEquiv upper) := by
      simpa [hatomMap] using hserial
    refine ⟨retainedAtom.1, ?_, ?_⟩
    · have hmap := realization.atomKind_map retainedAtom
      rw [hatomMap] at hmap
      exact hmap.symm.trans hkind
    · exact (realization.serialAt_iff retainedAtom lower upper).mp hserialMap
  constructor
  · rintro (hnext | hnext)
    · exact Or.inl (reflectNext first second hnext)
    · exact Or.inr (reflectNext second first hnext)
  · rintro (hnext | hnext)
    · exact Or.inl (mapNext first second hnext)
    · exact Or.inr (mapNext second first hnext)

/-- One surviving all-O-deleted adjacency step is preserved and reflected on
retained source edges. -/
theorem deletedClusterAdjacent_iff
    (realization : ComponentRestrictionRealization source target components)
    (first second : ComponentRestrictionEdge source components) :
    target.incidence.DeletedClusterAdjacent
        (realization.edgeEquiv first) (realization.edgeEquiv second) ↔
      source.incidence.DeletedClusterAdjacent first.1 second.1 := by
  constructor
  · rintro (hC | hO)
    · rcases hC with
        ⟨atom, firstSide, secondSide, hkind, hfirst, hsecond⟩
      let retainedAtom := realization.atomEquiv.symm atom
      have hatomMap : realization.atomEquiv retainedAtom = atom :=
        realization.atomEquiv.apply_symm_apply atom
      have hfirstMap : target.incidence.EdgeAtAtomOnSide
          (realization.atomEquiv retainedAtom) firstSide
          (realization.edgeEquiv first) := by
        simpa [hatomMap] using hfirst
      have hsecondMap : target.incidence.EdgeAtAtomOnSide
          (realization.atomEquiv retainedAtom) secondSide
          (realization.edgeEquiv second) := by
        simpa [hatomMap] using hsecond
      refine Or.inl ⟨retainedAtom.1, firstSide, secondSide, ?_, ?_, ?_⟩
      · have hmap := realization.atomKind_map retainedAtom
        rw [hatomMap] at hmap
        exact hmap.symm.trans hkind
      · exact (realization.edgeAtAtomOnSide_iff retainedAtom firstSide
          first).mp hfirstMap
      · exact (realization.edgeAtAtomOnSide_iff retainedAtom secondSide
          second).mp hsecondMap
    · exact Or.inr ((realization.oSerialAdjacent_iff first second).mp hO)
  · rintro (hC | hO)
    · rcases hC with
        ⟨atom, firstSide, secondSide, hkind, hfirst, hsecond⟩
      let retainedAtom : ComponentRestrictionAtom source components :=
        ComponentRestrictionAtom.ofEdgeAt first atom firstSide hfirst
      refine Or.inl ⟨realization.atomEquiv retainedAtom,
        firstSide, secondSide, ?_, ?_, ?_⟩
      · exact (realization.atomKind_map retainedAtom).trans hkind
      · exact (realization.edgeAtAtomOnSide_iff retainedAtom firstSide
          first).mpr hfirst
      · exact (realization.edgeAtAtomOnSide_iff retainedAtom secondSide
          second).mpr hsecond
    · exact Or.inr ((realization.oSerialAdjacent_iff first second).mpr hO)

/-- Deleted-cluster connectivity of target edges reflects to their unique
retained source preimages. -/
theorem sameDeletedCluster_reflect
    (realization : ComponentRestrictionRealization source target components)
    {first second : target.incidence.Edge}
    (hsame : target.incidence.SameDeletedCluster first second) :
    source.incidence.SameDeletedCluster
      (realization.edgeEquiv.symm first).1
      (realization.edgeEquiv.symm second).1 := by
  induction hsame with
  | rel first second hadjacent =>
      apply Relation.EqvGen.rel _ _
      apply (realization.deletedClusterAdjacent_iff
        (realization.edgeEquiv.symm first)
        (realization.edgeEquiv.symm second)).mp
      simpa using hadjacent
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- Deleted-cluster connectivity between selected source edges maps to the
standalone target. -/
theorem sameDeletedCluster_map
    (realization : ComponentRestrictionRealization source target components)
    {first second : source.incidence.Edge}
    (hfirst : first ∈ source.edgesInMoleculeComponents components)
    (hsecond : second ∈ source.edgesInMoleculeComponents components)
    (hsame : source.incidence.SameDeletedCluster first second) :
    target.incidence.SameDeletedCluster
      (realization.edgeEquiv ⟨first, hfirst⟩)
      (realization.edgeEquiv ⟨second, hsecond⟩) := by
  induction hsame with
  | rel first second hadjacent =>
      exact Relation.EqvGen.rel _ _
        ((realization.deletedClusterAdjacent_iff
          ⟨first, hfirst⟩ ⟨second, hsecond⟩).mpr hadjacent)
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second hsame ih =>
      exact Relation.EqvGen.symm _ _ (ih hsecond hfirst)
  | trans first middle last hfirstMiddle hmiddleLast ihFirst ihSecond =>
      let retainedFirst : ComponentRestrictionEdge source components :=
        ⟨first, hfirst⟩
      let retainedMiddle := retainedFirst.ofSameMoleculeComponent middle
        (RawIncidence.SameDeletedCluster.sameMoleculeComponent hfirstMiddle)
      exact Relation.EqvGen.trans _ _ _
        (ihFirst hfirst retainedMiddle.2)
        (ihSecond retainedMiddle.2 hsecond)

/-- Maximal-ov-segment connectivity of target edges reflects to their
retained source preimages. -/
theorem sameMaximalOvSegment_reflect
    (realization : ComponentRestrictionRealization source target components)
    {first second : target.incidence.Edge}
    (hsame : target.incidence.SameMaximalOvSegment first second) :
    source.incidence.SameMaximalOvSegment
      (realization.edgeEquiv.symm first).1
      (realization.edgeEquiv.symm second).1 := by
  induction hsame with
  | refl => exact Relation.ReflTransGen.refl
  | tail hbefore hstep ih =>
      apply Relation.ReflTransGen.tail ih
      apply (realization.oSerialAdjacent_iff
        (realization.edgeEquiv.symm _)
        (realization.edgeEquiv.symm _)).mp
      simpa using hstep

/-- Maximal-ov-segment connectivity between selected source edges maps to
the standalone target. -/
theorem sameMaximalOvSegment_map
    (realization : ComponentRestrictionRealization source target components)
    {first second : source.incidence.Edge}
    (hfirst : first ∈ source.edgesInMoleculeComponents components)
    (hsecond : second ∈ source.edgesInMoleculeComponents components)
    (hsame : source.incidence.SameMaximalOvSegment first second) :
    target.incidence.SameMaximalOvSegment
      (realization.edgeEquiv ⟨first, hfirst⟩)
      (realization.edgeEquiv ⟨second, hsecond⟩) := by
  induction hsame with
  | refl => exact Relation.ReflTransGen.refl
  | @tail middle last hbefore hstep ih =>
      let retainedLast : ComponentRestrictionEdge source components :=
        ⟨last, hsecond⟩
      have hmiddleLastDeleted : source.incidence.SameDeletedCluster
          middle last :=
        Relation.EqvGen.rel _ _ (Or.inr hstep)
      let retainedMiddle := retainedLast.ofSameMoleculeComponent middle
        (Relation.EqvGen.symm _ _
          hmiddleLastDeleted.sameMoleculeComponent)
      apply Relation.ReflTransGen.tail
        (ih retainedMiddle.2)
      exact (realization.oSerialAdjacent_iff retainedMiddle
        retainedLast).mpr hstep

/-! ## Exact complete-component equivalence -/

/-- Complete-edge adjacency is preserved and reflected on retained source
edges. -/
theorem moleculeEdgeAdjacent_iff
    (realization : ComponentRestrictionRealization source target components)
    (first second : ComponentRestrictionEdge source components) :
    target.incidence.MoleculeEdgeAdjacent
        (realization.edgeEquiv first) (realization.edgeEquiv second) ↔
      source.incidence.MoleculeEdgeAdjacent first.1 second.1 := by
  constructor
  · rintro ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
    let sourceAtom := realization.atomEquiv.symm atom
    have hfirstMap : target.incidence.EdgeAtAtomOnSide
        (realization.atomEquiv sourceAtom) firstSide
        (realization.edgeEquiv first) := by
      simpa [sourceAtom] using hfirst
    have hsecondMap : target.incidence.EdgeAtAtomOnSide
        (realization.atomEquiv sourceAtom) secondSide
        (realization.edgeEquiv second) := by
      simpa [sourceAtom] using hsecond
    exact ⟨sourceAtom.1, firstSide, secondSide,
      (realization.edgeAtAtomOnSide_iff sourceAtom firstSide first).mp
        hfirstMap,
      (realization.edgeAtAtomOnSide_iff sourceAtom secondSide second).mp
        hsecondMap⟩
  · rintro ⟨atom, firstSide, secondSide, hfirst, hsecond⟩
    let sourceAtom : ComponentRestrictionAtom source components :=
      ComponentRestrictionAtom.ofEdgeAt first atom firstSide hfirst
    exact ⟨realization.atomEquiv sourceAtom, firstSide, secondSide,
      (realization.edgeAtAtomOnSide_iff sourceAtom firstSide first).mpr
        hfirst,
      (realization.edgeAtAtomOnSide_iff sourceAtom secondSide second).mpr
        hsecond⟩

/-- Complete-component connectivity of target edges reflects to the unique
source preimages. -/
theorem sameMoleculeComponent_reflect
    (realization : ComponentRestrictionRealization source target components)
    {first second : target.incidence.Edge}
    (hsame : target.incidence.SameMoleculeComponent first second) :
    source.incidence.SameMoleculeComponent
      (realization.edgeEquiv.symm first).1
      (realization.edgeEquiv.symm second).1 := by
  induction hsame with
  | rel first second hadjacent =>
      apply Relation.EqvGen.rel _ _
      apply (realization.moleculeEdgeAdjacent_iff
        (realization.edgeEquiv.symm first)
        (realization.edgeEquiv.symm second)).mp
      simpa using hadjacent
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first second third _ _ ihFirst ihSecond =>
      exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond

/-- Complete-component connectivity between selected source edges maps to
the target. -/
theorem sameMoleculeComponent_map
    (realization : ComponentRestrictionRealization source target components)
    {first second : source.incidence.Edge}
    (hfirst : first ∈ source.edgesInMoleculeComponents components)
    (hsecond : second ∈ source.edgesInMoleculeComponents components)
    (hsame : source.incidence.SameMoleculeComponent first second) :
    target.incidence.SameMoleculeComponent
      (realization.edgeEquiv ⟨first, hfirst⟩)
      (realization.edgeEquiv ⟨second, hsecond⟩) := by
  induction hsame with
  | rel first second hadjacent =>
      exact Relation.EqvGen.rel _ _
        ((realization.moleculeEdgeAdjacent_iff
          ⟨first, hfirst⟩ ⟨second, hsecond⟩).mpr hadjacent)
  | refl edge => exact Relation.EqvGen.refl _
  | symm first second hsame ih =>
      exact Relation.EqvGen.symm _ _ (ih hsecond hfirst)
  | trans first middle last hfirstMiddle hmiddleLast ihFirst ihSecond =>
      let retainedFirst : ComponentRestrictionEdge source components :=
        ⟨first, hfirst⟩
      let retainedMiddle := retainedFirst.ofSameMoleculeComponent middle
        hfirstMiddle
      exact Relation.EqvGen.trans _ _ _
        (ihFirst hfirst retainedMiddle.2)
        (ihSecond retainedMiddle.2 hsecond)

/-- Complete components of the target are exactly the selected complete
source components. -/
def moleculeComponentEquivSelectedSource
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.MoleculeComponent ≃
      {component : source.incidence.MoleculeComponent // component ∈ components} where
  toFun component := Quotient.lift
    (fun edge : target.incidence.Edge =>
      ⟨source.incidence.moleculeComponentOfEdge
          (realization.edgeEquiv.symm edge).1,
        realization.sourceComponentOf_targetEdge_mem edge⟩)
    (by
      intro first second hsame
      apply Subtype.ext
      rw [source.incidence.moleculeComponentOfEdge_eq_iff]
      exact realization.sameMoleculeComponent_reflect hsame)
    component
  invFun component := by
    let sourceEdge := Quotient.out component.1
    have hedge : sourceEdge ∈ source.edgesInMoleculeComponents components := by
      rw [source.mem_edgesInMoleculeComponents_iff]
      unfold MoleculeData.EdgeInMoleculeComponents
      have howner : source.incidence.moleculeComponentOfEdge sourceEdge =
          component.1 := by
        change Quotient.mk _ sourceEdge = component.1
        dsimp [sourceEdge]
        exact Quotient.out_eq component.1
      rw [howner]
      exact component.2
    exact target.incidence.moleculeComponentOfEdge
      (realization.edgeEquiv ⟨sourceEdge, hedge⟩)
  left_inv component := by
    refine Quotient.inductionOn component ?_
    intro edge
    apply (target.incidence.moleculeComponentOfEdge_eq_iff _ _).mpr
    let sourcePreimage := realization.edgeEquiv.symm edge
    let sourceComponent :=
      source.incidence.moleculeComponentOfEdge sourcePreimage.1
    let chosenSourceEdge := Quotient.out sourceComponent
    have hchosenOwner : source.incidence.moleculeComponentOfEdge
        chosenSourceEdge = sourceComponent := Quotient.out_eq sourceComponent
    have hchosen : chosenSourceEdge ∈
        source.edgesInMoleculeComponents components := by
      rw [source.mem_edgesInMoleculeComponents_iff]
      unfold MoleculeData.EdgeInMoleculeComponents
      rw [hchosenOwner]
      exact realization.sourceComponentOf_targetEdge_mem edge
    have hsourceSame : source.incidence.SameMoleculeComponent
        chosenSourceEdge sourcePreimage.1 :=
      (source.incidence.moleculeComponentOfEdge_eq_iff _ _).mp hchosenOwner
    have hmapped := realization.sameMoleculeComponent_map hchosen
      sourcePreimage.2 hsourceSame
    simpa [sourcePreimage, sourceComponent, chosenSourceEdge] using hmapped
  right_inv component := by
    apply Subtype.ext
    let sourceEdge := Quotient.out component.1
    have hedge : sourceEdge ∈ source.edgesInMoleculeComponents components := by
      rw [source.mem_edgesInMoleculeComponents_iff]
      unfold MoleculeData.EdgeInMoleculeComponents
      have howner : source.incidence.moleculeComponentOfEdge sourceEdge =
          component.1 := by
        change Quotient.mk _ sourceEdge = component.1
        dsimp [sourceEdge]
        exact Quotient.out_eq component.1
      rw [howner]
      exact component.2
    change source.incidence.moleculeComponentOfEdge
        (realization.edgeEquiv.symm
          (realization.edgeEquiv ⟨sourceEdge, hedge⟩)).1 = component.1
    rw [realization.edgeEquiv.symm_apply_apply]
    exact Quotient.out_eq component.1

@[simp]
theorem moleculeComponentEquivSelectedSource_moleculeComponentOfEdge
    (realization : ComponentRestrictionRealization source target components)
    (edge : target.incidence.Edge) :
    (realization.moleculeComponentEquivSelectedSource
      (target.incidence.moleculeComponentOfEdge edge)).1 =
        source.incidence.moleculeComponentOfEdge
          (realization.edgeEquiv.symm edge).1 :=
  rfl

/-! ## Exact deleted-cluster equivalence -/

/-- Map a target deleted cluster to the selected source deleted cluster of
the unique source preimage of any representative edge. -/
def deletedClusterMapSelectedSource
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.DeletedCluster →
      ComponentRestrictionDeletedCluster source components :=
  Quotient.lift
    (fun edge : target.incidence.Edge =>
      ⟨source.incidence.deletedClusterOfEdge
          (realization.edgeEquiv.symm edge).1,
        realization.sourceComponentOf_targetEdge_mem edge⟩)
    (by
      intro first second hsame
      apply Subtype.ext
      rw [source.incidence.deletedClusterOfEdge_eq_iff]
      exact realization.sameDeletedCluster_reflect hsame)

/-- The deleted-cluster map commutes with the unique source preimage of an
edge. -/
@[simp]
theorem deletedClusterMapSelectedSource_deletedClusterOfEdge
    (realization : ComponentRestrictionRealization source target components)
    (edge : target.incidence.Edge) :
    (realization.deletedClusterMapSelectedSource
      (target.incidence.deletedClusterOfEdge edge)).1 =
        source.incidence.deletedClusterOfEdge
          (realization.edgeEquiv.symm edge).1 :=
  rfl

/-- The target deleted clusters are exactly the source deleted clusters in
the selected complete components. -/
def deletedClusterEquivSelectedSource
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.DeletedCluster ≃
      ComponentRestrictionDeletedCluster source components :=
  Equiv.ofBijective realization.deletedClusterMapSelectedSource ⟨by
    intro first second heq
    let firstEdge := Quotient.out first
    let secondEdge := Quotient.out second
    have hfirst : target.incidence.deletedClusterOfEdge firstEdge = first :=
      Quotient.out_eq first
    have hsecond : target.incidence.deletedClusterOfEdge secondEdge = second :=
      Quotient.out_eq second
    rw [← hfirst, ← hsecond] at heq ⊢
    rw [target.incidence.deletedClusterOfEdge_eq_iff]
    have hmapped := realization.sameDeletedCluster_map
        (realization.edgeEquiv.symm firstEdge).2
        (realization.edgeEquiv.symm secondEdge).2 (by
          rw [← source.incidence.deletedClusterOfEdge_eq_iff]
          simpa using congrArg Subtype.val heq)
    simpa using hmapped, by
    intro cluster
    let sourceEdge := Quotient.out cluster.1
    have howner : source.incidence.deletedClusterOfEdge sourceEdge =
        cluster.1 := Quotient.out_eq cluster.1
    have hedge : sourceEdge ∈ source.edgesInMoleculeComponents components := by
      rw [source.mem_edgesInMoleculeComponents_iff]
      unfold MoleculeData.EdgeInMoleculeComponents
      rw [← source.incidence
        |>.deletedClusterToMoleculeComponent_deletedClusterOfEdge,
        howner]
      exact cluster.2
    refine ⟨target.incidence.deletedClusterOfEdge
      (realization.edgeEquiv ⟨sourceEdge, hedge⟩), ?_⟩
    apply Subtype.ext
    change source.incidence.deletedClusterOfEdge
        (realization.edgeEquiv.symm
          (realization.edgeEquiv ⟨sourceEdge, hedge⟩)).1 = cluster.1
    rw [realization.edgeEquiv.symm_apply_apply]
    exact howner⟩

/-- Edge ownership commutes with the deleted-cluster equivalence. -/
@[simp]
theorem deletedClusterEquivSelectedSource_deletedClusterOfEdge
    (realization : ComponentRestrictionRealization source target components)
    (edge : target.incidence.Edge) :
    (realization.deletedClusterEquivSelectedSource
      (target.incidence.deletedClusterOfEdge edge)).1 =
        source.incidence.deletedClusterOfEdge
          (realization.edgeEquiv.symm edge).1 :=
  rfl

/-- Complete-component ownership commutes with the exact deleted-cluster and
complete-component equivalences. -/
@[simp]
theorem moleculeComponentEquivSelectedSource_deletedCluster
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster) :
    (realization.moleculeComponentEquivSelectedSource
      (target.incidence.deletedClusterToMoleculeComponent cluster)).1 =
        source.incidence.deletedClusterToMoleculeComponent
          (realization.deletedClusterEquivSelectedSource cluster).1 := by
  refine Quotient.inductionOn cluster ?_
  intro edge
  rfl

/-- Per-component equivalence of exact deleted clusters.  The source fiber is
the full literal fiber of the corresponding selected source component, so
clusters represented only by empty ends are included. -/
def deletedClusterInComponentEquiv
    (realization : ComponentRestrictionRealization source target components)
    (component : target.incidence.MoleculeComponent) :
    DeletedClusterInComponent target.incidence component ≃
      DeletedClusterInComponent source.incidence
        (realization.moleculeComponentEquivSelectedSource component).1 where
  toFun cluster := ⟨
    (realization.deletedClusterEquivSelectedSource cluster.1).1, by
      have howner :=
        realization.moleculeComponentEquivSelectedSource_deletedCluster
          cluster.1
      have hcomponent := congrArg
        (fun selected : {component : source.incidence.MoleculeComponent //
          component ∈ components} => selected.1)
        (congrArg realization.moleculeComponentEquivSelectedSource cluster.2)
      exact howner.symm.trans hcomponent⟩
  invFun cluster := by
    let selectedCluster : ComponentRestrictionDeletedCluster source components :=
      ⟨cluster.1, by
        rw [cluster.2]
        exact (realization.moleculeComponentEquivSelectedSource component).2⟩
    refine ⟨realization.deletedClusterEquivSelectedSource.symm
      selectedCluster, ?_⟩
    apply realization.moleculeComponentEquivSelectedSource.injective
    apply Subtype.ext
    rw [realization.moleculeComponentEquivSelectedSource_deletedCluster]
    rw [realization.deletedClusterEquivSelectedSource.apply_symm_apply]
    exact cluster.2
  left_inv cluster := by
    apply Subtype.ext
    exact realization.deletedClusterEquivSelectedSource.symm_apply_apply
      cluster.1
  right_inv cluster := by
    apply Subtype.ext
    simp

/-- Corresponding complete components contain exactly the same number of
exact deleted clusters. -/
theorem card_deletedClusterInComponent_eq
    (realization : ComponentRestrictionRealization source target components)
    (component : target.incidence.MoleculeComponent) :
    Fintype.card (DeletedClusterInComponent target.incidence component) =
      Fintype.card (DeletedClusterInComponent source.incidence
        (realization.moleculeComponentEquivSelectedSource component).1) :=
  Fintype.card_congr (realization.deletedClusterInComponentEquiv component)

/-! ## Exact particle-line fibers -/

/-- Mapping a retained source line to the target commutes with its exact
deleted-cluster owner.  The selected-cluster proof records the complete
source component of the line. -/
theorem deletedClusterEquivSelectedSource_lineEquiv
    (realization : ComponentRestrictionRealization source target components)
    (line : ComponentRestrictionLine source
      realization.sourceWellFormed.lineEndWellFormed components) :
    realization.deletedClusterEquivSelectedSource
        (target.incidence.deletedClusterOfLine
          realization.targetWellFormed.lineEndWellFormed
          (realization.lineEquiv line)) =
      ⟨source.incidence.deletedClusterOfLine
          realization.sourceWellFormed.lineEndWellFormed line.1,
        (source.mem_linesInMoleculeComponents_iff
          realization.sourceWellFormed.lineEndWellFormed components
          line.1).mp line.2⟩ := by
  apply Subtype.ext
  let sourceBottom := line.bottomEnd realization.sourceWellFormed
  let retainedBottom : ComponentRestrictionEdge source components :=
    ⟨sourceBottom.1,
      (source.mem_edgesInMoleculeComponents_iff components
        sourceBottom.1).mpr sourceBottom.2⟩
  let targetBottom := realization.targetWellFormed.lineEndWellFormed.bottomEndOf
    (realization.lineEquiv line)
  have htargetBottom : targetBottom.1 =
      realization.edgeEquiv retainedBottom := by
    calc
      targetBottom.1 =
          (realization.bottomEndEquiv sourceBottom).1 := by
        exact congrArg Subtype.val (realization.bottomEndOf_map line)
      _ = realization.edgeEquiv retainedBottom := by
        exact realization.bottomEndEquiv_edge sourceBottom
  have hsourceBottom :
      (realization.edgeEquiv.symm targetBottom.1).1 = sourceBottom.1 := by
    have hretained : realization.edgeEquiv.symm targetBottom.1 =
        retainedBottom := by
      rw [htargetBottom, realization.edgeEquiv.symm_apply_apply]
    exact congrArg Subtype.val hretained
  change source.incidence.deletedClusterOfEdge
      (realization.edgeEquiv.symm targetBottom.1).1 =
    source.incidence.deletedClusterOfEdge sourceBottom.1
  rw [hsourceBottom]

/-- Exact line-fiber equivalence for a selected source deleted cluster.
The source side uses all source lines in the cluster; selected-component
membership is derived, not added as a hypothesis. -/
def deletedClusterLineEquiv
    (realization : ComponentRestrictionRealization source target components)
    (cluster : ComponentRestrictionDeletedCluster source components) :
    DeletedClusterLine source.incidence
        realization.sourceWellFormed.lineEndWellFormed cluster.1 ≃
      DeletedClusterLine target.incidence
        realization.targetWellFormed.lineEndWellFormed
        (realization.deletedClusterEquivSelectedSource.symm cluster) where
  toFun line := by
    have hlineSelected : source.LineInMoleculeComponents
        realization.sourceWellFormed.lineEndWellFormed components line.1 := by
      unfold MoleculeData.LineInMoleculeComponents
      rw [← source.incidence
        |>.deletedClusterToMoleculeComponent_deletedClusterOfLine,
        line.2]
      exact cluster.2
    let retainedLine : ComponentRestrictionLine source
        realization.sourceWellFormed.lineEndWellFormed components :=
      ⟨line.1,
        (source.mem_linesInMoleculeComponents_iff
          realization.sourceWellFormed.lineEndWellFormed components
          line.1).mpr hlineSelected⟩
    refine ⟨realization.lineEquiv retainedLine, ?_⟩
    apply realization.deletedClusterEquivSelectedSource.injective
    rw [realization.deletedClusterEquivSelectedSource_lineEquiv,
      realization.deletedClusterEquivSelectedSource.apply_symm_apply]
    exact Subtype.ext line.2
  invFun line := by
    let retainedLine := realization.lineEquiv.symm line.1
    refine ⟨retainedLine.1, ?_⟩
    have htransport :=
      realization.deletedClusterEquivSelectedSource_lineEquiv retainedLine
    have htarget : target.incidence.deletedClusterOfLine
        realization.targetWellFormed.lineEndWellFormed
        (realization.lineEquiv retainedLine) =
          realization.deletedClusterEquivSelectedSource.symm cluster := by
      simpa [retainedLine] using line.2
    have hmapped := congrArg realization.deletedClusterEquivSelectedSource
      htarget
    rw [realization.deletedClusterEquivSelectedSource.apply_symm_apply]
      at hmapped
    rw [htransport] at hmapped
    exact congrArg Subtype.val hmapped
  left_inv line := by
    apply Subtype.ext
    simp
  right_inv line := by
    apply Subtype.ext
    exact realization.lineEquiv.apply_symm_apply line.1

/-- Corresponding exact deleted clusters have exactly the same number of
particle lines, including the atom-free and empty-end cases. -/
theorem card_deletedClusterLine_eq
    (realization : ComponentRestrictionRealization source target components)
    (cluster : ComponentRestrictionDeletedCluster source components) :
    Fintype.card (DeletedClusterLine source.incidence
        realization.sourceWellFormed.lineEndWellFormed cluster.1) =
      Fintype.card (DeletedClusterLine target.incidence
        realization.targetWellFormed.lineEndWellFormed
        (realization.deletedClusterEquivSelectedSource.symm cluster)) :=
  Fintype.card_congr (realization.deletedClusterLineEquiv cluster)

/-- Target-facing line-count form: a standalone deleted cluster and its
selected source image contain exactly the same particle-line cardinality. -/
theorem card_deletedClusterLine_eq_selectedSource
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster) :
    Fintype.card (DeletedClusterLine target.incidence
        realization.targetWellFormed.lineEndWellFormed cluster) =
      Fintype.card (DeletedClusterLine source.incidence
        realization.sourceWellFormed.lineEndWellFormed
        (realization.deletedClusterEquivSelectedSource cluster).1) := by
  have hcard := realization.card_deletedClusterLine_eq
    (realization.deletedClusterEquivSelectedSource cluster)
  rw [realization.deletedClusterEquivSelectedSource.symm_apply_apply]
    at hcard
  exact hcard.symm

/-- The standalone target has exactly as many deleted clusters as the source
has in the selected complete components. -/
theorem card_deletedCluster_eq_card_selected
    (realization : ComponentRestrictionRealization source target components) :
    Fintype.card target.incidence.DeletedCluster =
      Fintype.card (ComponentRestrictionDeletedCluster source components) :=
  Fintype.card_congr realization.deletedClusterEquivSelectedSource

/-- Target C-atoms are exactly the literal source C-atoms retained by the
component restriction. -/
def cAtomEquivSelectedSource
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.CAtom ≃ ComponentRestrictionCAtom source components where
  toFun atom := by
    let sourceAtom := realization.atomEquiv.symm atom.1
    refine ⟨⟨sourceAtom.1, ?_⟩, sourceAtom.2⟩
    have hmap := realization.atomKind_map sourceAtom
    have hatomMap : realization.atomEquiv sourceAtom = atom.1 :=
      realization.atomEquiv.apply_symm_apply atom.1
    rw [hatomMap] at hmap
    exact hmap.symm.trans atom.2
  invFun atom := by
    let sourceAtom : ComponentRestrictionAtom source components :=
      ⟨atom.1.1, atom.2⟩
    refine ⟨realization.atomEquiv sourceAtom, ?_⟩
    exact (realization.atomKind_map sourceAtom).trans atom.1.2
  left_inv atom := by
    apply Subtype.ext
    exact realization.atomEquiv.apply_symm_apply atom.1
  right_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    change (realization.atomEquiv.symm
      (realization.atomEquiv ⟨atom.1.1, atom.2⟩)).1 = atom.1.1
    rw [realization.atomEquiv.symm_apply_apply]

/-! ## Exact maximal-ov-segment carrier -/

/-- Map a target C-skeleton edge to the selected source maximal ov-segment
containing the preimage of an arbitrary target representative. -/
def cSkeletonEdgeMapSelectedSource
    (realization : ComponentRestrictionRealization source target components)
    (segment : target.incidence.CSkeletonEdge) :
    ComponentRestrictionCSkeletonEdge source components := by
  let targetEdge := Classical.choose segment.nonempty
  let retainedEdge := realization.edgeEquiv.symm targetEdge
  let sourceSegment := source.incidence.maximalOvSegmentOf retainedEdge.1
  refine ⟨sourceSegment, ?_⟩
  have hedgeOwner : source.incidence.deletedClusterOfEdge retainedEdge.1 =
      source.incidence.deletedClusterOfCSkeletonEdge sourceSegment :=
    source.incidence.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
      sourceSegment (source.incidence.mem_maximalOvSegmentOf retainedEdge.1)
  rw [← hedgeOwner,
    source.incidence.deletedClusterToMoleculeComponent_deletedClusterOfEdge]
  exact realization.sourceComponentOf_targetEdge_mem targetEdge

/-- The maximal-segment map may be computed from any raw target edge in the
represented segment. -/
theorem cSkeletonEdgeMapSelectedSource_eq_maximalOvSegmentOf_of_mem
    (realization : ComponentRestrictionRealization source target components)
    (segment : target.incidence.CSkeletonEdge)
    {edge : target.incidence.Edge} (hedge : edge ∈ segment.1) :
    (realization.cSkeletonEdgeMapSelectedSource segment).1 =
      source.incidence.maximalOvSegmentOf
        (realization.edgeEquiv.symm edge).1 := by
  apply Subtype.ext
  apply (source.incidence.maximalOvSegmentEdges_eq_iff _ _).mpr
  apply realization.sameMaximalOvSegment_reflect
  exact target.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
    segment (Classical.choose_spec segment.nonempty) hedge

@[simp]
theorem cSkeletonEdgeMapSelectedSource_maximalOvSegmentOf
    (realization : ComponentRestrictionRealization source target components)
    (edge : target.incidence.Edge) :
    (realization.cSkeletonEdgeMapSelectedSource
      (target.incidence.maximalOvSegmentOf edge)).1 =
        source.incidence.maximalOvSegmentOf
          (realization.edgeEquiv.symm edge).1 :=
  realization.cSkeletonEdgeMapSelectedSource_eq_maximalOvSegmentOf_of_mem
    _ (target.incidence.mem_maximalOvSegmentOf edge)

/-- Exact equivalence from target maximal ov-segments to the literal source
maximal ov-segments in selected complete components.  Singleton segments of
atom-free lines are included. -/
def cSkeletonEdgeEquivSelectedSource
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.CSkeletonEdge ≃
      ComponentRestrictionCSkeletonEdge source components :=
  Equiv.ofBijective realization.cSkeletonEdgeMapSelectedSource ⟨by
    intro first second heq
    let firstEdge := Classical.choose first.nonempty
    let secondEdge := Classical.choose second.nonempty
    have hsameSource : source.incidence.SameMaximalOvSegment
        (realization.edgeEquiv.symm firstEdge).1
        (realization.edgeEquiv.symm secondEdge).1 := by
      apply (source.incidence.maximalOvSegmentEdges_eq_iff _ _).mp
      exact congrArg Subtype.val (congrArg Subtype.val heq)
    have hsameTarget : target.incidence.SameMaximalOvSegment
        firstEdge secondEdge := by
      have hmapped := realization.sameMaximalOvSegment_map
        (realization.edgeEquiv.symm firstEdge).2
        (realization.edgeEquiv.symm secondEdge).2 hsameSource
      simpa [firstEdge, secondEdge] using hmapped
    apply Subtype.ext
    have hfirst : first = target.incidence.maximalOvSegmentOf firstEdge :=
      target.incidence.eq_maximalOvSegmentOf_of_mem first
        (Classical.choose_spec first.nonempty)
    have hsecond : second = target.incidence.maximalOvSegmentOf secondEdge :=
      target.incidence.eq_maximalOvSegmentOf_of_mem second
        (Classical.choose_spec second.nonempty)
    rw [hfirst, hsecond]
    exact (target.incidence.maximalOvSegmentEdges_eq_iff _ _).mpr
      hsameTarget, by
    intro sourceSegment
    let sourceEdge := Classical.choose sourceSegment.1.nonempty
    have hedge : sourceEdge ∈ source.edgesInMoleculeComponents components := by
      rw [source.mem_edgesInMoleculeComponents_iff]
      unfold MoleculeData.EdgeInMoleculeComponents
      rw [← source.incidence
        |>.deletedClusterToMoleculeComponent_deletedClusterOfEdge,
        source.incidence
          |>.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
            sourceSegment.1 (Classical.choose_spec sourceSegment.1.nonempty)]
      exact sourceSegment.2
    let retainedEdge : ComponentRestrictionEdge source components :=
      ⟨sourceEdge, hedge⟩
    let targetSegment := target.incidence.maximalOvSegmentOf
      (realization.edgeEquiv retainedEdge)
    refine ⟨targetSegment, ?_⟩
    apply Subtype.ext
    have hmap := realization
      |>.cSkeletonEdgeMapSelectedSource_maximalOvSegmentOf
        (realization.edgeEquiv retainedEdge)
    rw [realization.edgeEquiv.symm_apply_apply] at hmap
    have hsourceOwner : sourceSegment.1 =
        source.incidence.maximalOvSegmentOf sourceEdge :=
      source.incidence.eq_maximalOvSegmentOf_of_mem sourceSegment.1
        (Classical.choose_spec sourceSegment.1.nonempty)
    exact hmap.trans hsourceOwner.symm⟩

theorem cSkeletonEdgeEquivSelectedSource_apply
    (realization : ComponentRestrictionRealization source target components)
    (segment : target.incidence.CSkeletonEdge) :
    realization.cSkeletonEdgeEquivSelectedSource segment =
      realization.cSkeletonEdgeMapSelectedSource segment :=
  rfl

@[simp]
theorem cSkeletonEdgeEquivSelectedSource_maximalOvSegmentOf
    (realization : ComponentRestrictionRealization source target components)
    (edge : target.incidence.Edge) :
    (realization.cSkeletonEdgeEquivSelectedSource
      (target.incidence.maximalOvSegmentOf edge)).1 =
        source.incidence.maximalOvSegmentOf
          (realization.edgeEquiv.symm edge).1 :=
  realization.cSkeletonEdgeMapSelectedSource_maximalOvSegmentOf edge

/-- Every raw source edge in a selected represented maximal ov-segment lies
in a selected complete component. -/
theorem edge_mem_of_mem_componentRestrictionCSkeletonEdge
    (_realization : ComponentRestrictionRealization source target components)
    (segment : ComponentRestrictionCSkeletonEdge source components)
    {edge : source.incidence.Edge} (hedge : edge ∈ segment.1.1) :
    edge ∈ source.edgesInMoleculeComponents components := by
  rw [source.mem_edgesInMoleculeComponents_iff]
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [← source.incidence
    |>.deletedClusterToMoleculeComponent_deletedClusterOfEdge,
    source.incidence
      |>.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
        segment.1 hedge]
  exact segment.2

/-- Side-resolved incidence of a retained C-atom with a represented maximal
ov-segment is preserved and reflected. -/
theorem cSkeletonEdgeIncidentAtOnSide_iff
    (realization : ComponentRestrictionRealization source target components)
    (segment : target.incidence.CSkeletonEdge)
    (atom : target.incidence.CAtom) (side : Side) :
    source.incidence.CSkeletonEdgeIncidentAtOnSide
        (realization.cSkeletonEdgeEquivSelectedSource segment).1
        (realization.cAtomEquivSelectedSource atom).1.1 side ↔
      target.incidence.CSkeletonEdgeIncidentAtOnSide segment atom.1 side := by
  let retainedAtom := realization.atomEquiv.symm atom.1
  have hatomSource : (realization.cAtomEquivSelectedSource atom).1.1 =
      retainedAtom.1 := rfl
  constructor
  · rintro ⟨sourceEdge, hsourceEdge, hsourceIncidence⟩
    have hedgeSelected : sourceEdge ∈
        source.edgesInMoleculeComponents components :=
      realization.edge_mem_of_mem_componentRestrictionCSkeletonEdge
        (realization.cSkeletonEdgeEquivSelectedSource segment) hsourceEdge
    let retainedEdge : ComponentRestrictionEdge source components :=
      ⟨sourceEdge, hedgeSelected⟩
    let targetEdge := realization.edgeEquiv retainedEdge
    have htargetIncidence : target.incidence.EdgeAtAtomOnSide atom.1 side
        targetEdge := by
      have hmap : realization.atomEquiv retainedAtom = atom.1 :=
        realization.atomEquiv.apply_symm_apply atom.1
      have hsource : source.incidence.EdgeAtAtomOnSide retainedAtom.1 side
          retainedEdge.1 := by
        simpa [hatomSource] using hsourceIncidence
      simpa [hmap, targetEdge] using
        (realization.edgeAtAtomOnSide_iff retainedAtom side retainedEdge).mpr
          hsource
    have htargetEdge : targetEdge ∈ segment.1 := by
      let targetRepresentative := Classical.choose segment.nonempty
      have htargetRepresentative : targetRepresentative ∈ segment.1 :=
        Classical.choose_spec segment.nonempty
      have hsegment : segment =
          target.incidence.maximalOvSegmentOf targetRepresentative :=
        target.incidence.eq_maximalOvSegmentOf_of_mem segment
          htargetRepresentative
      have hsourceRepresentative :
          (realization.edgeEquiv.symm targetRepresentative).1 ∈
            (realization.cSkeletonEdgeEquivSelectedSource segment).1.1 := by
        rw [hsegment,
          realization.cSkeletonEdgeEquivSelectedSource_maximalOvSegmentOf]
        exact source.incidence.mem_maximalOvSegmentOf _
      have hsameSource : source.incidence.SameMaximalOvSegment
          (realization.edgeEquiv.symm targetRepresentative).1 sourceEdge :=
        source.incidence.sameMaximalOvSegment_of_mem_maximalOvSegment
          (realization.cSkeletonEdgeEquivSelectedSource segment).1
          hsourceRepresentative hsourceEdge
      have hsameTarget := realization.sameMaximalOvSegment_map
        (realization.edgeEquiv.symm targetRepresentative).2
        hedgeSelected hsameSource
      have hsameTarget' : target.incidence.SameMaximalOvSegment
          targetRepresentative targetEdge := by
        simpa [targetEdge] using hsameTarget
      rw [hsegment]
      change targetEdge ∈
        target.incidence.maximalOvSegmentEdges targetRepresentative
      rw [target.incidence.mem_maximalOvSegmentEdges]
      exact hsameTarget'
    exact ⟨targetEdge, htargetEdge, htargetIncidence⟩
  · rintro ⟨targetEdge, htargetEdge, htargetIncidence⟩
    let retainedEdge := realization.edgeEquiv.symm targetEdge
    have hsourceEdge : retainedEdge.1 ∈
        (realization.cSkeletonEdgeEquivSelectedSource segment).1.1 := by
      have hmap := realization
        |>.cSkeletonEdgeMapSelectedSource_eq_maximalOvSegmentOf_of_mem
          segment htargetEdge
      rw [cSkeletonEdgeEquivSelectedSource_apply, hmap]
      exact source.incidence.mem_maximalOvSegmentOf _
    have htargetMap : target.incidence.EdgeAtAtomOnSide
        (realization.atomEquiv retainedAtom) side
        (realization.edgeEquiv retainedEdge) := by
      simpa [retainedAtom, retainedEdge] using htargetIncidence
    have hsourceIncidence : source.incidence.EdgeAtAtomOnSide
        retainedAtom.1 side retainedEdge.1 :=
      (realization.edgeAtAtomOnSide_iff retainedAtom side retainedEdge).mp
        htargetMap
    exact ⟨retainedEdge.1, hsourceEdge, by
      simpa [hatomSource] using hsourceIncidence⟩

/-! ## Boundary slots and C-skeleton bonds -/

/-- A target C-atom occupies the lower boundary slot exactly when its
selected source representative occupies the selected source lower boundary
slot. -/
theorem mem_lowerBoundary_selectedSource_iff
    (realization : ComponentRestrictionRealization source target components)
    (segment : target.incidence.CSkeletonEdge)
    (atom : target.incidence.CAtom) :
    (realization.cAtomEquivSelectedSource atom).1 ∈
        source.incidence.cAtomsAtEdgeSide
          (source.incidence.orientedCSkeletonEdge
            realization.sourceWellFormed.linePathWellFormed
            (realization.cSkeletonEdgeEquivSelectedSource segment).1).firstEdge
          .top ↔
      atom ∈ target.incidence.cAtomsAtEdgeSide
        (target.incidence.orientedCSkeletonEdge
          realization.targetWellFormed.linePathWellFormed segment).firstEdge
        .top := by
  let sourceOriented := source.incidence.orientedCSkeletonEdge
    realization.sourceWellFormed.linePathWellFormed
      (realization.cSkeletonEdgeEquivSelectedSource segment).1
  let targetOriented := target.incidence.orientedCSkeletonEdge
    realization.targetWellFormed.linePathWellFormed segment
  rw [source.incidence.mem_cAtomsAtEdgeSide,
    target.incidence.mem_cAtomsAtEdgeSide]
  constructor
  · intro hsource
    have hsourceFirst : sourceOriented.firstEdge ∈
        (realization.cSkeletonEdgeEquivSelectedSource segment).1.1 := by
      have : sourceOriented.firstEdge ∈ sourceOriented.edges.toFinset := by
        simpa using sourceOriented.firstEdge_mem
      simpa [sourceOriented,
        source.incidence.orientedCSkeletonEdge_toFinset
          realization.sourceWellFormed.linePathWellFormed
            (realization.cSkeletonEdgeEquivSelectedSource segment).1]
        using this
    have hsourceIncident :
        source.incidence.CSkeletonEdgeIncidentAtOnSide
          (realization.cSkeletonEdgeEquivSelectedSource segment).1
          (realization.cAtomEquivSelectedSource atom).1.1 .top :=
      ⟨sourceOriented.firstEdge, hsourceFirst, hsource⟩
    rcases (realization.cSkeletonEdgeIncidentAtOnSide_iff
      segment atom .top).mp hsourceIncident with
      ⟨targetEdge, htargetEdge, htargetIncidence⟩
    have htargetEdgeOriented : targetEdge ∈ targetOriented.edges := by
      have : targetEdge ∈ targetOriented.edges.toFinset := by
        simpa [targetOriented,
          target.incidence.orientedCSkeletonEdge_toFinset
            realization.targetWellFormed.linePathWellFormed segment]
          using htargetEdge
      simpa using this
    have hedgeFirst := targetOriented.eq_firstEdge_of_cAtom_top_incidence
      realization.targetWellFormed.linePathWellFormed atom
        htargetEdgeOriented htargetIncidence
    simpa [hedgeFirst] using htargetIncidence
  · intro htarget
    have htargetFirst : targetOriented.firstEdge ∈ segment.1 := by
      have : targetOriented.firstEdge ∈ targetOriented.edges.toFinset := by
        simpa using targetOriented.firstEdge_mem
      simpa [targetOriented,
        target.incidence.orientedCSkeletonEdge_toFinset
          realization.targetWellFormed.linePathWellFormed segment] using this
    have htargetIncident :
        target.incidence.CSkeletonEdgeIncidentAtOnSide segment atom.1 .top :=
      ⟨targetOriented.firstEdge, htargetFirst, htarget⟩
    rcases (realization.cSkeletonEdgeIncidentAtOnSide_iff
      segment atom .top).mpr htargetIncident with
      ⟨sourceEdge, hsourceEdge, hsourceIncidence⟩
    have hsourceEdgeOriented : sourceEdge ∈ sourceOriented.edges := by
      have : sourceEdge ∈ sourceOriented.edges.toFinset := by
        simpa [sourceOriented,
          source.incidence.orientedCSkeletonEdge_toFinset
            realization.sourceWellFormed.linePathWellFormed
              (realization.cSkeletonEdgeEquivSelectedSource segment).1]
          using hsourceEdge
      simpa using this
    have hedgeFirst := sourceOriented.eq_firstEdge_of_cAtom_top_incidence
      realization.sourceWellFormed.linePathWellFormed
        (realization.cAtomEquivSelectedSource atom).1
          hsourceEdgeOriented hsourceIncidence
    simpa [hedgeFirst] using hsourceIncidence

/-- A target C-atom occupies the upper boundary slot exactly when its
selected source representative occupies the selected source upper boundary
slot. -/
theorem mem_upperBoundary_selectedSource_iff
    (realization : ComponentRestrictionRealization source target components)
    (segment : target.incidence.CSkeletonEdge)
    (atom : target.incidence.CAtom) :
    (realization.cAtomEquivSelectedSource atom).1 ∈
        source.incidence.cAtomsAtEdgeSide
          (source.incidence.orientedCSkeletonEdge
            realization.sourceWellFormed.linePathWellFormed
            (realization.cSkeletonEdgeEquivSelectedSource segment).1).lastEdge
          .bottom ↔
      atom ∈ target.incidence.cAtomsAtEdgeSide
        (target.incidence.orientedCSkeletonEdge
          realization.targetWellFormed.linePathWellFormed segment).lastEdge
        .bottom := by
  let sourceOriented := source.incidence.orientedCSkeletonEdge
    realization.sourceWellFormed.linePathWellFormed
      (realization.cSkeletonEdgeEquivSelectedSource segment).1
  let targetOriented := target.incidence.orientedCSkeletonEdge
    realization.targetWellFormed.linePathWellFormed segment
  rw [source.incidence.mem_cAtomsAtEdgeSide,
    target.incidence.mem_cAtomsAtEdgeSide]
  constructor
  · intro hsource
    have hsourceLast : sourceOriented.lastEdge ∈
        (realization.cSkeletonEdgeEquivSelectedSource segment).1.1 := by
      have : sourceOriented.lastEdge ∈ sourceOriented.edges.toFinset := by
        simpa using sourceOriented.lastEdge_mem
      simpa [sourceOriented,
        source.incidence.orientedCSkeletonEdge_toFinset
          realization.sourceWellFormed.linePathWellFormed
            (realization.cSkeletonEdgeEquivSelectedSource segment).1]
        using this
    have hsourceIncident :
        source.incidence.CSkeletonEdgeIncidentAtOnSide
          (realization.cSkeletonEdgeEquivSelectedSource segment).1
          (realization.cAtomEquivSelectedSource atom).1.1 .bottom :=
      ⟨sourceOriented.lastEdge, hsourceLast, hsource⟩
    rcases (realization.cSkeletonEdgeIncidentAtOnSide_iff
      segment atom .bottom).mp hsourceIncident with
      ⟨targetEdge, htargetEdge, htargetIncidence⟩
    have htargetEdgeOriented : targetEdge ∈ targetOriented.edges := by
      have : targetEdge ∈ targetOriented.edges.toFinset := by
        simpa [targetOriented,
          target.incidence.orientedCSkeletonEdge_toFinset
            realization.targetWellFormed.linePathWellFormed segment]
          using htargetEdge
      simpa using this
    have hedgeLast := targetOriented.eq_lastEdge_of_cAtom_bottom_incidence
      realization.targetWellFormed.linePathWellFormed atom
        htargetEdgeOriented htargetIncidence
    simpa [hedgeLast] using htargetIncidence
  · intro htarget
    have htargetLast : targetOriented.lastEdge ∈ segment.1 := by
      have : targetOriented.lastEdge ∈ targetOriented.edges.toFinset := by
        simpa using targetOriented.lastEdge_mem
      simpa [targetOriented,
        target.incidence.orientedCSkeletonEdge_toFinset
          realization.targetWellFormed.linePathWellFormed segment] using this
    have htargetIncident :
        target.incidence.CSkeletonEdgeIncidentAtOnSide segment atom.1 .bottom :=
      ⟨targetOriented.lastEdge, htargetLast, htarget⟩
    rcases (realization.cSkeletonEdgeIncidentAtOnSide_iff
      segment atom .bottom).mpr htargetIncident with
      ⟨sourceEdge, hsourceEdge, hsourceIncidence⟩
    have hsourceEdgeOriented : sourceEdge ∈ sourceOriented.edges := by
      have : sourceEdge ∈ sourceOriented.edges.toFinset := by
        simpa [sourceOriented,
          source.incidence.orientedCSkeletonEdge_toFinset
            realization.sourceWellFormed.linePathWellFormed
              (realization.cSkeletonEdgeEquivSelectedSource segment).1]
          using hsourceEdge
      simpa using this
    have hedgeLast := sourceOriented.eq_lastEdge_of_cAtom_bottom_incidence
      realization.sourceWellFormed.linePathWellFormed
        (realization.cAtomEquivSelectedSource atom).1
          hsourceEdgeOriented hsourceIncidence
    simpa [hedgeLast] using hsourceIncidence

/-- Package a source C-atom incident to a selected maximal ov-segment in the
exact retained C-atom carrier. -/
def retainedCAtomOfSelectedSegmentIncidence
    (realization : ComponentRestrictionRealization source target components)
    (segment : ComponentRestrictionCSkeletonEdge source components)
    (atom : source.incidence.CAtom) (side : Side)
    (hincidence : source.incidence.CSkeletonEdgeIncidentAtOnSide
      segment.1 atom.1 side) :
    ComponentRestrictionCAtom source components := by
  refine ⟨atom, ?_⟩
  rw [source.mem_atomsInMoleculeComponents_iff]
  rcases hincidence with ⟨edge, hedge, hedgeAt⟩
  exact ⟨edge, side,
    (source.mem_edgesInMoleculeComponents_iff components edge).mp
      (realization.edge_mem_of_mem_componentRestrictionCSkeletonEdge
        segment hedge),
    hedgeAt⟩

/-- Exact equivalence of the target and selected-source lower boundary-slot
C-atom carriers. -/
def cSkeletonLowerCAtomEquivSelectedSource
    (realization : ComponentRestrictionRealization source target components)
    (segment : target.incidence.CSkeletonEdge) :
    ODeletion.CSkeletonLowerCAtom
        realization.targetWellFormed.linePathWellFormed segment ≃
      ODeletion.CSkeletonLowerCAtom
        realization.sourceWellFormed.linePathWellFormed
          (realization.cSkeletonEdgeEquivSelectedSource segment).1 :=
  Equiv.ofBijective (fun atom =>
    ⟨(realization.cAtomEquivSelectedSource atom.1).1,
      (realization.mem_lowerBoundary_selectedSource_iff
        segment atom.1).mpr atom.2⟩) ⟨by
    intro first second heq
    have hsource :
        (realization.cAtomEquivSelectedSource first.1).1 =
          (realization.cAtomEquivSelectedSource second.1).1 :=
      congrArg (fun atom : ODeletion.CSkeletonLowerCAtom
        realization.sourceWellFormed.linePathWellFormed
          (realization.cSkeletonEdgeEquivSelectedSource segment).1 => atom.1)
        heq
    have hselected : realization.cAtomEquivSelectedSource first.1 =
        realization.cAtomEquivSelectedSource second.1 :=
      Subtype.ext hsource
    exact Subtype.ext
      (realization.cAtomEquivSelectedSource.injective hselected), by
    intro sourceAtom
    let sourceOriented := source.incidence.orientedCSkeletonEdge
      realization.sourceWellFormed.linePathWellFormed
        (realization.cSkeletonEdgeEquivSelectedSource segment).1
    have hsourceFirst : sourceOriented.firstEdge ∈
        (realization.cSkeletonEdgeEquivSelectedSource segment).1.1 := by
      have : sourceOriented.firstEdge ∈ sourceOriented.edges.toFinset := by
        simpa using sourceOriented.firstEdge_mem
      simpa [sourceOriented,
        source.incidence.orientedCSkeletonEdge_toFinset
          realization.sourceWellFormed.linePathWellFormed
            (realization.cSkeletonEdgeEquivSelectedSource segment).1]
        using this
    let retainedAtom := realization.retainedCAtomOfSelectedSegmentIncidence
      (realization.cSkeletonEdgeEquivSelectedSource segment) sourceAtom.1 .top
        ⟨sourceOriented.firstEdge, hsourceFirst,
          (source.incidence.mem_cAtomsAtEdgeSide _ _ _).mp sourceAtom.2⟩
    let targetAtom := realization.cAtomEquivSelectedSource.symm retainedAtom
    have htarget : targetAtom ∈ target.incidence.cAtomsAtEdgeSide
        (target.incidence.orientedCSkeletonEdge
          realization.targetWellFormed.linePathWellFormed segment).firstEdge
        .top := by
      apply (realization.mem_lowerBoundary_selectedSource_iff
        segment targetAtom).mp
      have happly : realization.cAtomEquivSelectedSource targetAtom =
          retainedAtom :=
        realization.cAtomEquivSelectedSource.apply_symm_apply retainedAtom
      rw [happly]
      exact sourceAtom.2
    refine ⟨⟨targetAtom, htarget⟩, ?_⟩
    apply Subtype.ext
    change (realization.cAtomEquivSelectedSource targetAtom).1 = sourceAtom.1
    rw [realization.cAtomEquivSelectedSource.apply_symm_apply]
    rfl⟩

/-- Exact equivalence of the target and selected-source upper boundary-slot
C-atom carriers. -/
def cSkeletonUpperCAtomEquivSelectedSource
    (realization : ComponentRestrictionRealization source target components)
    (segment : target.incidence.CSkeletonEdge) :
    ODeletion.CSkeletonUpperCAtom
        realization.targetWellFormed.linePathWellFormed segment ≃
      ODeletion.CSkeletonUpperCAtom
        realization.sourceWellFormed.linePathWellFormed
          (realization.cSkeletonEdgeEquivSelectedSource segment).1 :=
  Equiv.ofBijective (fun atom =>
    ⟨(realization.cAtomEquivSelectedSource atom.1).1,
      (realization.mem_upperBoundary_selectedSource_iff
        segment atom.1).mpr atom.2⟩) ⟨by
    intro first second heq
    have hsource :
        (realization.cAtomEquivSelectedSource first.1).1 =
          (realization.cAtomEquivSelectedSource second.1).1 :=
      congrArg (fun atom : ODeletion.CSkeletonUpperCAtom
        realization.sourceWellFormed.linePathWellFormed
          (realization.cSkeletonEdgeEquivSelectedSource segment).1 => atom.1)
        heq
    have hselected : realization.cAtomEquivSelectedSource first.1 =
        realization.cAtomEquivSelectedSource second.1 :=
      Subtype.ext hsource
    exact Subtype.ext
      (realization.cAtomEquivSelectedSource.injective hselected), by
    intro sourceAtom
    let sourceOriented := source.incidence.orientedCSkeletonEdge
      realization.sourceWellFormed.linePathWellFormed
        (realization.cSkeletonEdgeEquivSelectedSource segment).1
    have hsourceLast : sourceOriented.lastEdge ∈
        (realization.cSkeletonEdgeEquivSelectedSource segment).1.1 := by
      have : sourceOriented.lastEdge ∈ sourceOriented.edges.toFinset := by
        simpa using sourceOriented.lastEdge_mem
      simpa [sourceOriented,
        source.incidence.orientedCSkeletonEdge_toFinset
          realization.sourceWellFormed.linePathWellFormed
            (realization.cSkeletonEdgeEquivSelectedSource segment).1]
        using this
    let retainedAtom := realization.retainedCAtomOfSelectedSegmentIncidence
      (realization.cSkeletonEdgeEquivSelectedSource segment) sourceAtom.1
        .bottom ⟨sourceOriented.lastEdge, hsourceLast,
          (source.incidence.mem_cAtomsAtEdgeSide _ _ _).mp sourceAtom.2⟩
    let targetAtom := realization.cAtomEquivSelectedSource.symm retainedAtom
    have htarget : targetAtom ∈ target.incidence.cAtomsAtEdgeSide
        (target.incidence.orientedCSkeletonEdge
          realization.targetWellFormed.linePathWellFormed segment).lastEdge
        .bottom := by
      apply (realization.mem_upperBoundary_selectedSource_iff
        segment targetAtom).mp
      have happly : realization.cAtomEquivSelectedSource targetAtom =
          retainedAtom :=
        realization.cAtomEquivSelectedSource.apply_symm_apply retainedAtom
      rw [happly]
      exact sourceAtom.2
    refine ⟨⟨targetAtom, htarget⟩, ?_⟩
    apply Subtype.ext
    change (realization.cAtomEquivSelectedSource targetAtom).1 = sourceAtom.1
    rw [realization.cAtomEquivSelectedSource.apply_symm_apply]
    rfl⟩

/-- Whole-component restriction preserves the two boundary-slot counts of
each represented C-skeleton edge.  The two slots remain separate in the
loop case. -/
theorem cSkeletonEndpointSlotNumber_selectedSource
    (realization : ComponentRestrictionRealization source target components)
    (segment : target.incidence.CSkeletonEdge) :
    target.incidence.cSkeletonEndpointSlotNumber
        realization.targetWellFormed.linePathWellFormed segment =
      source.incidence.cSkeletonEndpointSlotNumber
        realization.sourceWellFormed.linePathWellFormed
          (realization.cSkeletonEdgeEquivSelectedSource segment).1 := by
  change
    (target.incidence.cAtomsAtEdgeSide
        (target.incidence.orientedCSkeletonEdge
          realization.targetWellFormed.linePathWellFormed segment).firstEdge
          .top).card +
      (target.incidence.cAtomsAtEdgeSide
        (target.incidence.orientedCSkeletonEdge
          realization.targetWellFormed.linePathWellFormed segment).lastEdge
          .bottom).card =
    (source.incidence.cAtomsAtEdgeSide
        (source.incidence.orientedCSkeletonEdge
          realization.sourceWellFormed.linePathWellFormed
            (realization.cSkeletonEdgeEquivSelectedSource segment).1).firstEdge
          .top).card +
      (source.incidence.cAtomsAtEdgeSide
        (source.incidence.orientedCSkeletonEdge
          realization.sourceWellFormed.linePathWellFormed
            (realization.cSkeletonEdgeEquivSelectedSource segment).1).lastEdge
          .bottom).card
  apply congrArg₂ Nat.add
  · calc
      (target.incidence.cAtomsAtEdgeSide
          (target.incidence.orientedCSkeletonEdge
            realization.targetWellFormed.linePathWellFormed segment).firstEdge
            .top).card =
          Fintype.card (ODeletion.CSkeletonLowerCAtom
            realization.targetWellFormed.linePathWellFormed segment) :=
        (Fintype.card_coe _).symm
      _ = Fintype.card (ODeletion.CSkeletonLowerCAtom
            realization.sourceWellFormed.linePathWellFormed
              (realization.cSkeletonEdgeEquivSelectedSource segment).1) :=
        Fintype.card_congr
          (realization.cSkeletonLowerCAtomEquivSelectedSource segment)
      _ = (source.incidence.cAtomsAtEdgeSide
          (source.incidence.orientedCSkeletonEdge
            realization.sourceWellFormed.linePathWellFormed
              (realization.cSkeletonEdgeEquivSelectedSource segment).1).firstEdge
            .top).card := Fintype.card_coe _
  · calc
      (target.incidence.cAtomsAtEdgeSide
          (target.incidence.orientedCSkeletonEdge
            realization.targetWellFormed.linePathWellFormed segment).lastEdge
            .bottom).card =
          Fintype.card (ODeletion.CSkeletonUpperCAtom
            realization.targetWellFormed.linePathWellFormed segment) :=
        (Fintype.card_coe _).symm
      _ = Fintype.card (ODeletion.CSkeletonUpperCAtom
            realization.sourceWellFormed.linePathWellFormed
              (realization.cSkeletonEdgeEquivSelectedSource segment).1) :=
        Fintype.card_congr
          (realization.cSkeletonUpperCAtomEquivSelectedSource segment)
      _ = (source.incidence.cAtomsAtEdgeSide
          (source.incidence.orientedCSkeletonEdge
            realization.sourceWellFormed.linePathWellFormed
              (realization.cSkeletonEdgeEquivSelectedSource segment).1).lastEdge
            .bottom).card := Fintype.card_coe _

/-- The post-deletion C-skeleton edge form is preserved exactly by
whole-component restriction. -/
theorem cSkeletonEdgeForm_selectedSource
    (realization : ComponentRestrictionRealization source target components)
    (segment : target.incidence.CSkeletonEdge) :
    target.incidence.cSkeletonEdgeForm
        realization.targetWellFormed.linePathWellFormed segment =
      source.incidence.cSkeletonEdgeForm
        realization.sourceWellFormed.linePathWellFormed
          (realization.cSkeletonEdgeEquivSelectedSource segment).1 := by
  unfold RawIncidence.cSkeletonEdgeForm
  rw [realization.cSkeletonEndpointSlotNumber_selectedSource segment]

/-- Deleted-cluster ownership of a represented maximal ov-segment commutes
with the target-to-selected-source equivalence. -/
theorem deletedClusterEquivSelectedSource_deletedClusterOfCSkeletonEdge
    (realization : ComponentRestrictionRealization source target components)
    (segment : target.incidence.CSkeletonEdge) :
    realization.deletedClusterEquivSelectedSource
        (target.incidence.deletedClusterOfCSkeletonEdge segment) =
      ⟨source.incidence.deletedClusterOfCSkeletonEdge
          (realization.cSkeletonEdgeEquivSelectedSource segment).1,
        (realization.cSkeletonEdgeEquivSelectedSource segment).2⟩ := by
  apply Subtype.ext
  let targetEdge := Classical.choose segment.nonempty
  have htargetEdge : targetEdge ∈ segment.1 :=
    Classical.choose_spec segment.nonempty
  have hsourceEdge : (realization.edgeEquiv.symm targetEdge).1 ∈
      (realization.cSkeletonEdgeEquivSelectedSource segment).1.1 := by
    rw [realization.cSkeletonEdgeEquivSelectedSource_apply,
      realization.cSkeletonEdgeMapSelectedSource_eq_maximalOvSegmentOf_of_mem
        segment htargetEdge]
    exact source.incidence.mem_maximalOvSegmentOf _
  change source.incidence.deletedClusterOfEdge
      (realization.edgeEquiv.symm targetEdge).1 =
    source.incidence.deletedClusterOfCSkeletonEdge
      (realization.cSkeletonEdgeEquivSelectedSource segment).1
  exact source.incidence
    |>.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
      (realization.cSkeletonEdgeEquivSelectedSource segment).1 hsourceEdge

/-- Map a target post-deletion bond to its literal selected source bond.
Both the maximal-segment identity and its two boundary slots are preserved. -/
def cSkeletonBondMapSelectedSource
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.CSkeletonBond
        realization.targetWellFormed.linePathWellFormed →
      ComponentRestrictionCSkeletonBond source
        realization.sourceWellFormed.linePathWellFormed components :=
  fun bond => by
    let sourceSegment :=
      realization.cSkeletonEdgeEquivSelectedSource bond.1
    refine ⟨⟨sourceSegment.1, ?_⟩, sourceSegment.2⟩
    exact (realization.cSkeletonEdgeForm_selectedSource bond.1).symm.trans
      bond.2

/-- Exact equivalence between target post-deletion bond identities and the
literal source bond identities in selected complete components. -/
def cSkeletonBondEquivSelectedSource
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.CSkeletonBond
        realization.targetWellFormed.linePathWellFormed ≃
      ComponentRestrictionCSkeletonBond source
        realization.sourceWellFormed.linePathWellFormed components :=
  Equiv.ofBijective realization.cSkeletonBondMapSelectedSource ⟨by
    intro first second heq
    have hsegmentVal :
        (realization.cSkeletonEdgeEquivSelectedSource first.1).1 =
          (realization.cSkeletonEdgeEquivSelectedSource second.1).1 :=
      congrArg (fun bond : ComponentRestrictionCSkeletonBond source
        realization.sourceWellFormed.linePathWellFormed components =>
          bond.1.1) heq
    have hsegment : realization.cSkeletonEdgeEquivSelectedSource first.1 =
        realization.cSkeletonEdgeEquivSelectedSource second.1 :=
      Subtype.ext hsegmentVal
    exact Subtype.ext
      (realization.cSkeletonEdgeEquivSelectedSource.injective hsegment), by
    intro sourceBond
    let sourceSegment : ComponentRestrictionCSkeletonEdge source components :=
      ⟨sourceBond.1.1, sourceBond.2⟩
    let targetSegment :=
      realization.cSkeletonEdgeEquivSelectedSource.symm sourceSegment
    have hform := realization.cSkeletonEdgeForm_selectedSource targetSegment
    have hsegment :
        (realization.cSkeletonEdgeEquivSelectedSource targetSegment).1 =
          sourceBond.1.1 := by
      exact congrArg Subtype.val
        (realization.cSkeletonEdgeEquivSelectedSource.apply_symm_apply
          sourceSegment)
    rw [hsegment] at hform
    let targetBond : target.incidence.CSkeletonBond
        realization.targetWellFormed.linePathWellFormed :=
      ⟨targetSegment, hform.trans sourceBond.1.2⟩
    refine ⟨targetBond, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hsegment⟩

@[simp]
theorem cSkeletonBondEquivSelectedSource_coe
    (realization : ComponentRestrictionRealization source target components)
    (bond : target.incidence.CSkeletonBond
      realization.targetWellFormed.linePathWellFormed) :
    (realization.cSkeletonBondEquivSelectedSource bond).1.1 =
      (realization.cSkeletonEdgeEquivSelectedSource bond.1).1 :=
  rfl

/-! ## Exact retained C-atom fibers -/

/-- A source C-atom in a selected deleted cluster, packaged in the exact
retained atom carrier. -/
def retainedAtomOfDeletedClusterCAtom
    (_realization : ComponentRestrictionRealization source target components)
    (cluster : ComponentRestrictionDeletedCluster source components)
    (atom : DeletedClusterCAtom source.incidence cluster.1) :
    ComponentRestrictionAtom source components := by
  refine ⟨atom.1.1, ?_⟩
  rw [source.mem_atomsInMoleculeComponents_iff]
  rcases atom.2 with ⟨edge, side, howner, hincidence⟩
  refine ⟨edge, side, ?_, hincidence⟩
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [← source.incidence
    |>.deletedClusterToMoleculeComponent_deletedClusterOfEdge,
    howner]
  exact cluster.2

@[simp]
theorem retainedAtomOfDeletedClusterCAtom_val
    (realization : ComponentRestrictionRealization source target components)
    (cluster : ComponentRestrictionDeletedCluster source components)
    (atom : DeletedClusterCAtom source.incidence cluster.1) :
    (realization.retainedAtomOfDeletedClusterCAtom cluster atom).1 = atom.1.1 :=
  rfl

/-- Map one literal source C-atom in a selected deleted cluster to its exact
target C-atom. -/
def deletedClusterCAtomMap
    (realization : ComponentRestrictionRealization source target components)
    (cluster : ComponentRestrictionDeletedCluster source components) :
    DeletedClusterCAtom source.incidence cluster.1 →
      DeletedClusterCAtom target.incidence
        (realization.deletedClusterEquivSelectedSource.symm cluster) :=
  fun atom => by
    let retainedAtom :=
      realization.retainedAtomOfDeletedClusterCAtom cluster atom
    refine ⟨⟨realization.atomEquiv retainedAtom, ?_⟩, ?_⟩
    · exact (realization.atomKind_map retainedAtom).trans atom.1.2
    · rcases atom.2 with ⟨edge, side, howner, hincidence⟩
      have hedge : edge ∈ source.edgesInMoleculeComponents components := by
        rw [source.mem_edgesInMoleculeComponents_iff]
        unfold MoleculeData.EdgeInMoleculeComponents
        rw [← source.incidence
          |>.deletedClusterToMoleculeComponent_deletedClusterOfEdge,
          howner]
        exact cluster.2
      let retainedEdge : ComponentRestrictionEdge source components :=
        ⟨edge, hedge⟩
      refine ⟨realization.edgeEquiv retainedEdge, side, ?_, ?_⟩
      · apply realization.deletedClusterEquivSelectedSource.injective
        rw [realization.deletedClusterEquivSelectedSource.apply_symm_apply]
        apply Subtype.ext
        rw [realization.deletedClusterEquivSelectedSource_deletedClusterOfEdge]
        simpa [retainedEdge] using howner
      · exact (realization.edgeAtAtomOnSide_iff retainedAtom side
          retainedEdge).mpr hincidence

@[simp]
theorem deletedClusterCAtomMap_val
    (realization : ComponentRestrictionRealization source target components)
    (cluster : ComponentRestrictionDeletedCluster source components)
    (atom : DeletedClusterCAtom source.incidence cluster.1) :
    (realization.deletedClusterCAtomMap cluster atom).1.1 =
      realization.atomEquiv
        (realization.retainedAtomOfDeletedClusterCAtom cluster atom) :=
  rfl

/-- Exact C-atom fiber equivalence for corresponding deleted clusters. -/
def deletedClusterCAtomEquiv
    (realization : ComponentRestrictionRealization source target components)
    (cluster : ComponentRestrictionDeletedCluster source components) :
    DeletedClusterCAtom source.incidence cluster.1 ≃
      DeletedClusterCAtom target.incidence
        (realization.deletedClusterEquivSelectedSource.symm cluster) :=
  Equiv.ofBijective (realization.deletedClusterCAtomMap cluster) ⟨by
    intro first second heq
    have htarget := congrArg (fun atom => atom.1.1) heq
    have hretained := realization.atomEquiv.injective htarget
    have hraw := congrArg
      (fun atom : ComponentRestrictionAtom source components => atom.1)
      hretained
    exact Subtype.ext (Subtype.ext hraw), by
    intro atom
    let retainedAtom := realization.atomEquiv.symm atom.1.1
    have hsourceKind : source.incidence.atomKind retainedAtom.1 = .C := by
      have hmap := realization.atomKind_map retainedAtom
      have hatomMap : realization.atomEquiv retainedAtom = atom.1.1 :=
        realization.atomEquiv.apply_symm_apply atom.1.1
      rw [hatomMap] at hmap
      exact hmap.symm.trans atom.1.2
    let sourceAtom : source.incidence.CAtom :=
      ⟨retainedAtom.1, hsourceKind⟩
    rcases atom.2 with ⟨targetEdge, side, htargetOwner, htargetIncidence⟩
    let retainedEdge := realization.edgeEquiv.symm targetEdge
    have htargetIncidenceMap : target.incidence.EdgeAtAtomOnSide
        (realization.atomEquiv retainedAtom) side
        (realization.edgeEquiv retainedEdge) := by
      simpa [retainedAtom, retainedEdge] using htargetIncidence
    have hsourceIncidence : source.incidence.EdgeAtAtomOnSide
        retainedAtom.1 side retainedEdge.1 :=
      (realization.edgeAtAtomOnSide_iff retainedAtom side retainedEdge).mp
        htargetIncidenceMap
    have hsourceOwner : source.incidence.deletedClusterOfEdge
        retainedEdge.1 = cluster.1 := by
      have hmapped := congrArg realization.deletedClusterEquivSelectedSource
        htargetOwner
      rw [realization.deletedClusterEquivSelectedSource.apply_symm_apply]
        at hmapped
      have hmappedVal := congrArg Subtype.val hmapped
      rw [realization.deletedClusterEquivSelectedSource_deletedClusterOfEdge]
        at hmappedVal
      simpa [retainedEdge] using hmappedVal
    let sourceClusterAtom : DeletedClusterCAtom source.incidence cluster.1 :=
      ⟨sourceAtom, ⟨retainedEdge.1, side, hsourceOwner,
        hsourceIncidence⟩⟩
    refine ⟨sourceClusterAtom, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change realization.atomEquiv
      (realization.retainedAtomOfDeletedClusterCAtom cluster
        sourceClusterAtom) = atom.1.1
    have hretained :
        realization.retainedAtomOfDeletedClusterCAtom cluster
            sourceClusterAtom = retainedAtom := by
      apply Subtype.ext
      rfl
    rw [hretained, realization.atomEquiv.apply_symm_apply]⟩

/-- Corresponding deleted clusters contain exactly the same number of
retained C-atoms. -/
theorem card_deletedClusterCAtom_eq
    (realization : ComponentRestrictionRealization source target components)
    (cluster : ComponentRestrictionDeletedCluster source components) :
    Fintype.card (DeletedClusterCAtom source.incidence cluster.1) =
      Fintype.card (DeletedClusterCAtom target.incidence
        (realization.deletedClusterEquivSelectedSource.symm cluster)) :=
  Fintype.card_congr (realization.deletedClusterCAtomEquiv cluster)

/-- Target-facing retained-C-atom count for one exact deleted cluster. -/
theorem card_deletedClusterCAtom_eq_selectedSource
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster) :
    Fintype.card (DeletedClusterCAtom target.incidence cluster) =
      Fintype.card (DeletedClusterCAtom source.incidence
        (realization.deletedClusterEquivSelectedSource cluster).1) := by
  have hcard := realization.card_deletedClusterCAtom_eq
    (realization.deletedClusterEquivSelectedSource cluster)
  rw [realization.deletedClusterEquivSelectedSource.symm_apply_apply]
    at hcard
  exact hcard.symm

/-- Map a target C-atom in one exact deleted cluster to its literal selected
source C-atom in the corresponding exact source cluster. -/
def deletedClusterCAtomMapSelectedSource
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster) :
    DeletedClusterCAtom target.incidence cluster →
      DeletedClusterCAtom source.incidence
        (realization.deletedClusterEquivSelectedSource cluster).1 :=
  fun atom => by
    let retainedAtom := realization.atomEquiv.symm atom.1.1
    let targetEdge := Classical.choose atom.2
    let side := Classical.choose (Classical.choose_spec atom.2)
    have htargetSpec : target.incidence.deletedClusterOfEdge targetEdge =
        cluster ∧ target.incidence.EdgeAtAtomOnSide atom.1.1 side
          targetEdge := by
      dsimp [targetEdge, side]
      exact Classical.choose_spec (Classical.choose_spec atom.2)
    have htargetOwner := htargetSpec.1
    have htargetIncidence := htargetSpec.2
    let retainedEdge := realization.edgeEquiv.symm targetEdge
    have htargetMap : target.incidence.EdgeAtAtomOnSide
        (realization.atomEquiv retainedAtom) side
        (realization.edgeEquiv retainedEdge) := by
      simpa [retainedAtom, retainedEdge] using htargetIncidence
    have hsourceIncidence : source.incidence.EdgeAtAtomOnSide
        retainedAtom.1 side retainedEdge.1 :=
      (realization.edgeAtAtomOnSide_iff retainedAtom side retainedEdge).mp
        htargetMap
    refine ⟨(realization.cAtomEquivSelectedSource atom.1).1,
      ⟨retainedEdge.1, side, ?_, ?_⟩⟩
    · have hmapped := congrArg
        realization.deletedClusterEquivSelectedSource htargetOwner
      have hmappedVal := congrArg Subtype.val hmapped
      rw [realization
        |>.deletedClusterEquivSelectedSource_deletedClusterOfEdge]
        at hmappedVal
      simpa [retainedEdge] using hmappedVal
    · have hatomSource :
          (realization.cAtomEquivSelectedSource atom.1).1.1 =
            retainedAtom.1 := rfl
      simpa only [hatomSource] using hsourceIncidence

@[simp]
theorem deletedClusterCAtomMapSelectedSource_val
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster)
    (atom : DeletedClusterCAtom target.incidence cluster) :
    (realization.deletedClusterCAtomMapSelectedSource cluster atom).1 =
      (realization.cAtomEquivSelectedSource atom.1).1 :=
  by
    apply Subtype.ext
    rfl

/-- Target-facing exact C-atom-fiber equivalence for corresponding deleted
clusters. -/
def deletedClusterCAtomEquivSelectedSource
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster) :
    DeletedClusterCAtom target.incidence cluster ≃
      DeletedClusterCAtom source.incidence
        (realization.deletedClusterEquivSelectedSource cluster).1 :=
  Equiv.ofBijective
    (realization.deletedClusterCAtomMapSelectedSource cluster)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro first second heq
      have hsource :
          (realization.cAtomEquivSelectedSource first.1).1 =
            (realization.cAtomEquivSelectedSource second.1).1 :=
        by
          have hmap := congrArg (fun atom => atom.1) heq
          rw [realization.deletedClusterCAtomMapSelectedSource_val,
            realization.deletedClusterCAtomMapSelectedSource_val] at hmap
          exact hmap
      have hselected : realization.cAtomEquivSelectedSource first.1 =
          realization.cAtomEquivSelectedSource second.1 :=
        Subtype.ext hsource
      exact Subtype.ext
        (realization.cAtomEquivSelectedSource.injective hselected),
      realization.card_deletedClusterCAtom_eq_selectedSource cluster⟩)

/-- Map a target cluster-owned post-deletion bond to the literal selected
source bond in the corresponding exact source cluster. -/
def deletedClusterBondMapSelectedSource
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster) :
    DeletedClusterCSkeletonBond target.incidence
        realization.targetWellFormed.linePathWellFormed cluster →
      DeletedClusterCSkeletonBond source.incidence
        realization.sourceWellFormed.linePathWellFormed
        (realization.deletedClusterEquivSelectedSource cluster).1 :=
  fun bond => by
    let sourceBond := realization.cSkeletonBondEquivSelectedSource bond.1
    refine ⟨sourceBond.1, ?_⟩
    have htransport := realization
      |>.deletedClusterEquivSelectedSource_deletedClusterOfCSkeletonEdge
        bond.1.1
    have hmapped := congrArg
      realization.deletedClusterEquivSelectedSource bond.2
    have hselectedOwner := htransport.symm.trans hmapped
    exact congrArg Subtype.val hselectedOwner

@[simp]
theorem deletedClusterBondMapSelectedSource_coe
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster)
    (bond : DeletedClusterCSkeletonBond target.incidence
      realization.targetWellFormed.linePathWellFormed cluster) :
    (realization.deletedClusterBondMapSelectedSource cluster bond).1 =
      (realization.cSkeletonBondEquivSelectedSource bond.1).1 :=
  rfl

/-- Exact equivalence of the literal post-deletion bond identities in
corresponding target and selected-source deleted clusters. -/
def deletedClusterBondEquivSelectedSource
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster) :
    DeletedClusterCSkeletonBond target.incidence
        realization.targetWellFormed.linePathWellFormed cluster ≃
      DeletedClusterCSkeletonBond source.incidence
        realization.sourceWellFormed.linePathWellFormed
        (realization.deletedClusterEquivSelectedSource cluster).1 :=
  Equiv.ofBijective
    (realization.deletedClusterBondMapSelectedSource cluster) ⟨by
      intro first second heq
      have hsourceBond :
          (realization.cSkeletonBondEquivSelectedSource first.1).1 =
            (realization.cSkeletonBondEquivSelectedSource second.1).1 := by
        have hmap := congrArg
          (fun bond : DeletedClusterCSkeletonBond source.incidence
            realization.sourceWellFormed.linePathWellFormed
              (realization.deletedClusterEquivSelectedSource cluster).1 =>
                bond.1) heq
        simpa only [realization.deletedClusterBondMapSelectedSource_coe]
          using hmap
      have hselected :
          realization.cSkeletonBondEquivSelectedSource first.1 =
            realization.cSkeletonBondEquivSelectedSource second.1 :=
        Subtype.ext hsourceBond
      exact Subtype.ext
        (realization.cSkeletonBondEquivSelectedSource.injective hselected), by
      intro sourceBond
      let selectedBond : ComponentRestrictionCSkeletonBond source
          realization.sourceWellFormed.linePathWellFormed components :=
        ⟨sourceBond.1, by
          rw [sourceBond.2]
          exact (realization.deletedClusterEquivSelectedSource cluster).2⟩
      let targetBond :=
        realization.cSkeletonBondEquivSelectedSource.symm selectedBond
      have htargetOwner : target.incidence.deletedClusterOfCSkeletonEdge
          targetBond.1 = cluster := by
        apply realization.deletedClusterEquivSelectedSource.injective
        rw [realization
          |>.deletedClusterEquivSelectedSource_deletedClusterOfCSkeletonEdge]
        apply Subtype.ext
        have hselected :
            realization.cSkeletonBondEquivSelectedSource targetBond =
              selectedBond :=
          realization.cSkeletonBondEquivSelectedSource.apply_symm_apply
            selectedBond
        have hsegment :
            (realization.cSkeletonEdgeEquivSelectedSource targetBond.1).1 =
              sourceBond.1.1 := by
          calc
            _ = (realization.cSkeletonBondEquivSelectedSource
                  targetBond).1.1 :=
              (realization.cSkeletonBondEquivSelectedSource_coe
                targetBond).symm
            _ = selectedBond.1.1 := congrArg
              (fun bond : ComponentRestrictionCSkeletonBond source
                realization.sourceWellFormed.linePathWellFormed components =>
                  bond.1.1) hselected
            _ = sourceBond.1.1 := rfl
        change source.incidence.deletedClusterOfCSkeletonEdge
            (realization.cSkeletonEdgeEquivSelectedSource targetBond.1).1 =
          (realization.deletedClusterEquivSelectedSource cluster).1
        exact (congrArg source.incidence.deletedClusterOfCSkeletonEdge
          hsegment).trans sourceBond.2
      let targetClusterBond : DeletedClusterCSkeletonBond target.incidence
          realization.targetWellFormed.linePathWellFormed cluster :=
        ⟨targetBond, htargetOwner⟩
      refine ⟨targetClusterBond, ?_⟩
      apply Subtype.ext
      change (realization.cSkeletonBondEquivSelectedSource targetBond).1 =
        sourceBond.1
      have hselected :
          realization.cSkeletonBondEquivSelectedSource targetBond =
            selectedBond :=
        realization.cSkeletonBondEquivSelectedSource.apply_symm_apply
          selectedBond
      exact congrArg Subtype.val hselected⟩

/-- The selected-source image of the target lower boundary atom is exactly
the lower endpoint of the selected-source bond. -/
theorem cSkeletonBondLowerCAtom_selectedSource
    (realization : ComponentRestrictionRealization source target components)
    (bond : target.incidence.CSkeletonBond
      realization.targetWellFormed.linePathWellFormed) :
    (realization.cAtomEquivSelectedSource
      (target.incidence.cSkeletonBondLowerCAtom
        realization.targetWellFormed.linePathWellFormed bond)).1 =
      source.incidence.cSkeletonBondLowerCAtom
        realization.sourceWellFormed.linePathWellFormed
        (realization.cSkeletonBondEquivSelectedSource bond).1 := by
  apply source.incidence.eq_cSkeletonBondLowerCAtom_of_mem
  have htarget := target.incidence.cSkeletonBondLowerCAtom_mem
    realization.targetWellFormed.linePathWellFormed bond
  have hsource := (realization.mem_lowerBoundary_selectedSource_iff
    bond.1 (target.incidence.cSkeletonBondLowerCAtom
      realization.targetWellFormed.linePathWellFormed bond)).mpr htarget
  exact hsource

/-- The selected-source image of the target upper boundary atom is exactly
the upper endpoint of the selected-source bond. -/
theorem cSkeletonBondUpperCAtom_selectedSource
    (realization : ComponentRestrictionRealization source target components)
    (bond : target.incidence.CSkeletonBond
      realization.targetWellFormed.linePathWellFormed) :
    (realization.cAtomEquivSelectedSource
      (target.incidence.cSkeletonBondUpperCAtom
        realization.targetWellFormed.linePathWellFormed bond)).1 =
      source.incidence.cSkeletonBondUpperCAtom
        realization.sourceWellFormed.linePathWellFormed
        (realization.cSkeletonBondEquivSelectedSource bond).1 := by
  apply source.incidence.eq_cSkeletonBondUpperCAtom_of_mem
  have htarget := target.incidence.cSkeletonBondUpperCAtom_mem
    realization.targetWellFormed.linePathWellFormed bond
  have hsource := (realization.mem_upperBoundary_selectedSource_iff
    bond.1 (target.incidence.cSkeletonBondUpperCAtom
      realization.targetWellFormed.linePathWellFormed bond)).mpr htarget
  exact hsource

/-- Lower endpoints commute with the exact per-cluster C-atom and bond
equivalences. -/
theorem deletedClusterBondLowerEndpoint_selectedSource
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster)
    (bond : DeletedClusterCSkeletonBond target.incidence
      realization.targetWellFormed.linePathWellFormed cluster) :
    realization.deletedClusterCAtomEquivSelectedSource cluster
        (deletedClusterBondLowerEndpoint target.incidence
          realization.targetWellFormed.linePathWellFormed cluster bond) =
      deletedClusterBondLowerEndpoint source.incidence
        realization.sourceWellFormed.linePathWellFormed
        (realization.deletedClusterEquivSelectedSource cluster).1
        (realization.deletedClusterBondEquivSelectedSource cluster bond) := by
  apply Subtype.ext
  exact realization.cSkeletonBondLowerCAtom_selectedSource bond.1

/-- Upper endpoints commute with the exact per-cluster C-atom and bond
equivalences. -/
theorem deletedClusterBondUpperEndpoint_selectedSource
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster)
    (bond : DeletedClusterCSkeletonBond target.incidence
      realization.targetWellFormed.linePathWellFormed cluster) :
    realization.deletedClusterCAtomEquivSelectedSource cluster
        (deletedClusterBondUpperEndpoint target.incidence
          realization.targetWellFormed.linePathWellFormed cluster bond) =
      deletedClusterBondUpperEndpoint source.incidence
        realization.sourceWellFormed.linePathWellFormed
        (realization.deletedClusterEquivSelectedSource cluster).1
        (realization.deletedClusterBondEquivSelectedSource cluster bond) := by
  apply Subtype.ext
  exact realization.cSkeletonBondUpperCAtom_selectedSource bond.1

/-- Carrier-exact isomorphism of the post-deletion bond multigraphs in one
target deleted cluster and its literal selected source counterpart. -/
def deletedClusterBondMultigraphIsoSelectedSource
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster) :
    FiniteUndirectedMultigraphIso
      (deletedClusterBondMultigraph target.incidence
        realization.targetWellFormed.linePathWellFormed cluster)
      (deletedClusterBondMultigraph source.incidence
        realization.sourceWellFormed.linePathWellFormed
        (realization.deletedClusterEquivSelectedSource cluster).1) where
  vertexEquiv := realization.deletedClusterCAtomEquivSelectedSource cluster
  edgeEquiv := realization.deletedClusterBondEquivSelectedSource cluster
  endpoints_map bond := by
    change Sym2.mk
        (deletedClusterBondLowerEndpoint source.incidence
          realization.sourceWellFormed.linePathWellFormed
          (realization.deletedClusterEquivSelectedSource cluster).1
          (realization.deletedClusterBondEquivSelectedSource cluster bond))
        (deletedClusterBondUpperEndpoint source.incidence
          realization.sourceWellFormed.linePathWellFormed
          (realization.deletedClusterEquivSelectedSource cluster).1
          (realization.deletedClusterBondEquivSelectedSource cluster bond)) =
      Sym2.map (realization.deletedClusterCAtomEquivSelectedSource cluster)
        (Sym2.mk
          (deletedClusterBondLowerEndpoint target.incidence
            realization.targetWellFormed.linePathWellFormed cluster bond)
          (deletedClusterBondUpperEndpoint target.incidence
            realization.targetWellFormed.linePathWellFormed cluster bond))
    rw [Sym2.map_mk,
      realization.deletedClusterBondLowerEndpoint_selectedSource,
      realization.deletedClusterBondUpperEndpoint_selectedSource]

/-- The exact per-deleted-cluster recollision number is preserved by
restriction to complete molecule components. -/
theorem deletedClusterRecollisionNumber_eq_selectedSource
    (realization : ComponentRestrictionRealization source target components)
    (cluster : target.incidence.DeletedCluster) :
    deletedClusterRecollisionNumber target.incidence
        realization.targetWellFormed.linePathWellFormed cluster =
      deletedClusterRecollisionNumber source.incidence
        realization.sourceWellFormed.linePathWellFormed
        (realization.deletedClusterEquivSelectedSource cluster).1 :=
  (realization.deletedClusterBondMultigraphIsoSelectedSource cluster)
    |>.circuitRank_eq

/-! ## Selected O-atoms and the induced source graph -/

/-- Target O-atoms are exactly the literal source O-atoms retained by the
component restriction. -/
def oAtomEquivSelectedSource
    (realization : ComponentRestrictionRealization source target components) :
    target.incidence.OAtom ≃ ComponentRestrictionOAtom source components where
  toFun atom := by
    let sourceAtom := realization.atomEquiv.symm atom.1
    refine ⟨⟨sourceAtom.1, ?_⟩, sourceAtom.2⟩
    have hmap := realization.atomKind_map sourceAtom
    have hatomMap : realization.atomEquiv sourceAtom = atom.1 :=
      realization.atomEquiv.apply_symm_apply atom.1
    rw [hatomMap] at hmap
    exact hmap.symm.trans atom.2
  invFun atom := by
    let sourceAtom : ComponentRestrictionAtom source components :=
      ⟨atom.1.1, atom.2⟩
    refine ⟨realization.atomEquiv sourceAtom, ?_⟩
    exact (realization.atomKind_map sourceAtom).trans atom.1.2
  left_inv atom := by
    apply Subtype.ext
    exact realization.atomEquiv.apply_symm_apply atom.1
  right_inv atom := by
    apply Subtype.ext
    apply Subtype.ext
    change (realization.atomEquiv.symm
      (realization.atomEquiv ⟨atom.1.1, atom.2⟩)).1 = atom.1.1
    rw [realization.atomEquiv.symm_apply_apply]

/-- Every edge incident to a retained source atom belongs to a selected
complete component. -/
theorem edge_mem_of_atom_mem
    (_realization : ComponentRestrictionRealization source target components)
    {atom : source.incidence.Atom}
    (hatom : atom ∈ source.atomsInMoleculeComponents components)
    {edge : source.incidence.Edge} {side : Side}
    (hincidence : source.incidence.EdgeAtAtomOnSide atom side edge) :
    edge ∈ source.edgesInMoleculeComponents components := by
  rw [source.mem_atomsInMoleculeComponents_iff] at hatom
  rcases hatom with ⟨anchor, anchorSide, hanchor, hanchorIncidence⟩
  let retainedAnchor : ComponentRestrictionEdge source components :=
    ⟨anchor,
      (source.mem_edgesInMoleculeComponents_iff components anchor).mpr
        hanchor⟩
  let retainedEdge := retainedAnchor.ofSameMoleculeComponent edge
    (Relation.EqvGen.rel _ _
      ⟨atom, anchorSide, side, hanchorIncidence, hincidence⟩)
  exact retainedEdge.2

/-- Every endpoint cluster of a retained source O-atom has a selected
complete-component owner. -/
theorem deletedClusterEndpoint_mem_components
    (realization : ComponentRestrictionRealization source target components)
    (atom : ComponentRestrictionOAtom source components)
    (cluster : source.incidence.DeletedCluster)
    (hcluster : cluster ∈ source.incidence.deletedClusterEndpoints
      realization.sourceWellFormed.atomsHaveTwoBottomPorts atom.1) :
    source.incidence.deletedClusterToMoleculeComponent cluster ∈
      components := by
  rcases (source.incidence.mem_deletedClusterEndpoints_iff
      realization.sourceWellFormed.linePathWellFormed
      realization.sourceWellFormed.atomsHaveTwoBottomPorts atom.1
      cluster).mp hcluster with ⟨lower, upper, hserial, howner⟩
  have hlower : lower ∈ source.edgesInMoleculeComponents components :=
    realization.edge_mem_of_atom_mem atom.2 hserial.1
  have hcomponent : source.incidence.moleculeComponentOfEdge lower ∈
      components :=
    (source.mem_edgesInMoleculeComponents_iff components lower).mp hlower
  rw [← howner,
    source.incidence.deletedClusterToMoleculeComponent_deletedClusterOfEdge]
  exact hcomponent

/-- Endpoint pair of one retained source O-atom, with selected-cluster
membership attached to both entries. -/
def selectedDeletedClusterEndpoints
    (realization : ComponentRestrictionRealization source target components)
    (atom : ComponentRestrictionOAtom source components) :
    Sym2 (ComponentRestrictionDeletedCluster source components) :=
  (source.incidence.deletedClusterEndpoints
      realization.sourceWellFormed.atomsHaveTwoBottomPorts atom.1).attachWith
    (fun cluster hcluster =>
      realization.deletedClusterEndpoint_mem_components atom cluster hcluster)

/-- Forgetting selected-cluster proofs recovers the literal source endpoint
pair. -/
@[simp]
theorem selectedDeletedClusterEndpoints_map_val
    (realization : ComponentRestrictionRealization source target components)
    (atom : ComponentRestrictionOAtom source components) :
    Sym2.map (fun cluster : ComponentRestrictionDeletedCluster source components
      => cluster.1) (realization.selectedDeletedClusterEndpoints atom) =
      source.incidence.deletedClusterEndpoints
        realization.sourceWellFormed.atomsHaveTwoBottomPorts atom.1 := by
  exact Sym2.attachWith_map_subtypeVal _

/-- The literal source deleted-cluster graph induced by the selected complete
components.  Edge identities are retained source O-atoms, so loops and
parallel edges are not collapsed. -/
def selectedDeletedClusterGraph
    (realization : ComponentRestrictionRealization source target components) :
    FiniteUndirectedMultigraph
      (ComponentRestrictionDeletedCluster source components)
      (ComponentRestrictionOAtom source components) where
  endpoints := realization.selectedDeletedClusterEndpoints

/-- A target O-atom joining two target deleted clusters reflects to the
literal selected source O-atom joining the corresponding source clusters. -/
theorem oAtomJoinsDeletedClusters_reflect
    (realization : ComponentRestrictionRealization source target components)
    (atom : target.incidence.OAtom)
    (first second : target.incidence.DeletedCluster)
    (hjoins : target.incidence.OAtomJoinsDeletedClusters atom first second) :
    source.incidence.OAtomJoinsDeletedClusters
      (realization.oAtomEquivSelectedSource atom).1
      (realization.deletedClusterEquivSelectedSource first).1
      (realization.deletedClusterEquivSelectedSource second).1 := by
  rcases hjoins with
    ⟨firstLower, firstUpper, secondLower, secondUpper,
      hfirstSerial, hsecondSerial, hlines, hfirstOwner, hsecondOwner⟩
  let sourceAtom := realization.atomEquiv.symm atom.1
  let retainedFirstLower := realization.edgeEquiv.symm firstLower
  let retainedFirstUpper := realization.edgeEquiv.symm firstUpper
  let retainedSecondLower := realization.edgeEquiv.symm secondLower
  let retainedSecondUpper := realization.edgeEquiv.symm secondUpper
  have hfirstSerialMap : target.incidence.SerialAt
      (realization.atomEquiv sourceAtom)
      (realization.edgeEquiv retainedFirstLower)
      (realization.edgeEquiv retainedFirstUpper) := by
    simpa [sourceAtom, retainedFirstLower, retainedFirstUpper] using
      hfirstSerial
  have hsecondSerialMap : target.incidence.SerialAt
      (realization.atomEquiv sourceAtom)
      (realization.edgeEquiv retainedSecondLower)
      (realization.edgeEquiv retainedSecondUpper) := by
    simpa [sourceAtom, retainedSecondLower, retainedSecondUpper] using
      hsecondSerial
  have hfirstSource : source.incidence.SerialAt sourceAtom.1
      retainedFirstLower.1 retainedFirstUpper.1 :=
    (realization.serialAt_iff sourceAtom retainedFirstLower
      retainedFirstUpper).mp hfirstSerialMap
  have hsecondSource : source.incidence.SerialAt sourceAtom.1
      retainedSecondLower.1 retainedSecondUpper.1 :=
    (realization.serialAt_iff sourceAtom retainedSecondLower
      retainedSecondUpper).mp hsecondSerialMap
  have hsourceLines : source.incidence.lineOfEdge retainedFirstLower.1 ≠
      source.incidence.lineOfEdge retainedSecondLower.1 := by
    intro heq
    apply hlines
    calc
      target.incidence.lineOfEdge firstLower =
          realization.lineEquiv
            (retainedFirstLower.line realization.sourceWellFormed) := by
        rw [← realization.edgeEquiv.apply_symm_apply firstLower,
          realization.lineOfEdge_map]
      _ = realization.lineEquiv
            (retainedSecondLower.line realization.sourceWellFormed) := by
        apply congrArg realization.lineEquiv
        exact Subtype.ext heq
      _ = target.incidence.lineOfEdge secondLower := by
        rw [← realization.lineOfEdge_map,
          realization.edgeEquiv.apply_symm_apply secondLower]
  have hfirstSourceOwner : source.incidence.deletedClusterOfEdge
      retainedFirstLower.1 =
        (realization.deletedClusterEquivSelectedSource first).1 := by
    have hmap := congrArg
      (fun cluster =>
        (realization.deletedClusterEquivSelectedSource cluster).1)
      hfirstOwner
    simpa [retainedFirstLower] using hmap
  have hsecondSourceOwner : source.incidence.deletedClusterOfEdge
      retainedSecondLower.1 =
        (realization.deletedClusterEquivSelectedSource second).1 := by
    have hmap := congrArg
      (fun cluster =>
        (realization.deletedClusterEquivSelectedSource cluster).1)
      hsecondOwner
    simpa [retainedSecondLower] using hmap
  refine ⟨retainedFirstLower.1, retainedFirstUpper.1,
    retainedSecondLower.1, retainedSecondUpper.1, ?_, ?_, hsourceLines,
    hfirstSourceOwner, hsecondSourceOwner⟩
  · change source.incidence.SerialAt sourceAtom.1
      retainedFirstLower.1 retainedFirstUpper.1
    exact hfirstSource
  · change source.incidence.SerialAt sourceAtom.1
      retainedSecondLower.1 retainedSecondUpper.1
    exact hsecondSource

/-- After forgetting selected-cluster proofs, source endpoints of the
reflected O-atom are exactly the images of the target endpoints. -/
theorem deletedClusterEndpoints_map_val
    (realization : ComponentRestrictionRealization source target components)
    (atom : target.incidence.OAtom) :
    source.incidence.deletedClusterEndpoints
        realization.sourceWellFormed.atomsHaveTwoBottomPorts
        (realization.oAtomEquivSelectedSource atom).1 =
      Sym2.map
        (fun cluster : target.incidence.DeletedCluster =>
          (realization.deletedClusterEquivSelectedSource cluster).1)
        (target.incidence.deletedClusterEndpoints
          realization.targetWellFormed.atomsHaveTwoBottomPorts atom) := by
  generalize hp : target.incidence.deletedClusterEndpoints
    realization.targetWellFormed.atomsHaveTwoBottomPorts atom = pair
  induction pair using Sym2.inductionOn with
  | _ first second =>
      have htargetJoins : target.incidence.OAtomJoinsDeletedClusters
          atom first second :=
        (target.incidence.deletedClusterEndpoints_eq_iff
          realization.targetWellFormed.linePathWellFormed
          realization.targetWellFormed.atomsHaveTwoBottomPorts atom
          first second).mp hp
      have hsourceJoins := realization.oAtomJoinsDeletedClusters_reflect
        atom first second htargetJoins
      have hsourceEndpoints :=
        (source.incidence.deletedClusterEndpoints_eq_iff
          realization.sourceWellFormed.linePathWellFormed
          realization.sourceWellFormed.atomsHaveTwoBottomPorts
          (realization.oAtomEquivSelectedSource atom).1
          (realization.deletedClusterEquivSelectedSource first).1
          (realization.deletedClusterEquivSelectedSource second).1).mpr
            hsourceJoins
      rw [hsourceEndpoints]
      simp

/-- Carrier-exact graph isomorphism from the standalone target graph to the
literal selected source graph. -/
def deletedClusterGraphIsoSelectedSource
    (realization : ComponentRestrictionRealization source target components) :
    FiniteUndirectedMultigraphIso
      (target.incidence.deletedClusterGraph
        realization.targetWellFormed.atomsHaveTwoBottomPorts)
      realization.selectedDeletedClusterGraph where
  vertexEquiv := realization.deletedClusterEquivSelectedSource
  edgeEquiv := realization.oAtomEquivSelectedSource
  endpoints_map atom := by
    apply Sym2.map.injective (fun _ _ h => Subtype.ext h)
    change Sym2.map Subtype.val
        (realization.selectedDeletedClusterEndpoints
          (realization.oAtomEquivSelectedSource atom)) =
      Sym2.map Subtype.val
        (Sym2.map realization.deletedClusterEquivSelectedSource
          (target.incidence.deletedClusterEndpoints
            realization.targetWellFormed.atomsHaveTwoBottomPorts atom))
    rw [realization.selectedDeletedClusterEndpoints_map_val]
    simpa [Sym2.map_map] using
      realization.deletedClusterEndpoints_map_val atom

/-- A forest on the full source deleted-cluster graph restricts to a forest
on any union of whole selected molecule components.  The proof orients each
literal selected O-atom using the inverse of the full graph's bijective
rooted-forest map, so loops and parallel edge identities cannot disappear. -/
theorem selectedDeletedClusterGraph_isForest_of_source
    (realization : ComponentRestrictionRealization source target components)
    (hforest : (source.incidence.deletedClusterGraph
      realization.sourceWellFormed.atomsHaveTwoBottomPorts).IsForest) :
    realization.selectedDeletedClusterGraph.IsForest := by
  let fullGraph := source.incidence.deletedClusterGraph
    realization.sourceWellFormed.atomsHaveTwoBottomPorts
  let sourceChild : ComponentRestrictionOAtom source components →
      source.incidence.DeletedCluster :=
    fun edge => Classical.choose (hforest.2 (Sum.inl edge.1))
  have sourceChild_map (edge : ComponentRestrictionOAtom source components) :
      fullGraph.rootedForestMap (sourceChild edge) = Sum.inl edge.1 :=
    Classical.choose_spec (hforest.2 (Sum.inl edge.1))
  have sourceChild_ne_representative
      (edge : ComponentRestrictionOAtom source components) :
      sourceChild edge ≠
        fullGraph.vertexComponentRepresentative (sourceChild edge) := by
    intro hrepresentative
    have hmap := sourceChild_map edge
    rw [fullGraph.rootedForestMap_of_representative _ hrepresentative]
      at hmap
    cases hmap
  let descent (edge : ComponentRestrictionOAtom source components) :=
    fullGraph.edgeDescent (sourceChild edge)
      (sourceChild_ne_representative edge)
  have descent_edge (edge : ComponentRestrictionOAtom source components) :
      (descent edge).edge = edge.1 := by
    have hmap := sourceChild_map edge
    rw [fullGraph.rootedForestMap_of_nonrepresentative (sourceChild edge)
      (sourceChild_ne_representative edge)] at hmap
    exact Sum.inl.inj hmap
  have descent_connects (edge : ComponentRestrictionOAtom source components) :
      fullGraph.Connects edge.1 (sourceChild edge)
        (descent edge).neighbor := by
    rw [← descent_edge edge]
    exact (descent edge).connects
  have child_mem_endpoints
      (edge : ComponentRestrictionOAtom source components) :
      sourceChild edge ∈ source.incidence.deletedClusterEndpoints
        realization.sourceWellFormed.atomsHaveTwoBottomPorts edge.1 := by
    change sourceChild edge ∈ fullGraph.endpoints edge.1
    rw [show fullGraph.endpoints edge.1 =
      Sym2.mk (sourceChild edge) (descent edge).neighbor from
        descent_connects edge]
    simp
  have parent_mem_endpoints
      (edge : ComponentRestrictionOAtom source components) :
      (descent edge).neighbor ∈ source.incidence.deletedClusterEndpoints
        realization.sourceWellFormed.atomsHaveTwoBottomPorts edge.1 := by
    change (descent edge).neighbor ∈ fullGraph.endpoints edge.1
    rw [show fullGraph.endpoints edge.1 =
      Sym2.mk (sourceChild edge) (descent edge).neighbor from
        descent_connects edge]
    simp
  let child (edge : ComponentRestrictionOAtom source components) :
      ComponentRestrictionDeletedCluster source components :=
    ⟨sourceChild edge,
      realization.deletedClusterEndpoint_mem_components edge _
        (child_mem_endpoints edge)⟩
  let parent (edge : ComponentRestrictionOAtom source components) :
      ComponentRestrictionDeletedCluster source components :=
    ⟨(descent edge).neighbor,
      realization.deletedClusterEndpoint_mem_components edge _
        (parent_mem_endpoints edge)⟩
  let rank (cluster : ComponentRestrictionDeletedCluster source components) :
      ℕ := fullGraph.simpleGraph.dist cluster.1
        (fullGraph.vertexComponentRepresentative cluster.1)
  apply realization.selectedDeletedClusterGraph.isForest_of_rankedCertificate
  refine
    { rank := rank
      edgeParent := parent
      edgeChild := child
      connects := ?_
      rank_decreases := ?_
      edgeChild_injective := ?_ }
  · intro edge
    unfold FiniteUndirectedMultigraph.Connects
    apply Sym2.map.injective (fun _ _ h => Subtype.ext h)
    change Sym2.map Subtype.val
        (realization.selectedDeletedClusterEndpoints edge) =
      Sym2.map Subtype.val (Sym2.mk (parent edge) (child edge))
    rw [realization.selectedDeletedClusterEndpoints_map_val, Sym2.map_mk]
    exact fullGraph.connects_symm (descent_connects edge)
  · intro edge
    have hsame : fullGraph.SameComponent (sourceChild edge)
        (descent edge).neighbor :=
      Relation.EqvGen.rel _ _ ⟨edge.1, descent_connects edge⟩
    have hrepresentative :=
      fullGraph.vertexComponentRepresentative_eq_of_same hsame
    simpa [rank, parent, child, hrepresentative] using
      (descent edge).closer
  · intro first second heq
    apply Subtype.ext
    have hvertices := congrArg Subtype.val heq
    have hmaps := congrArg fullGraph.rootedForestMap hvertices
    rw [sourceChild_map first, sourceChild_map second] at hmaps
    exact Sum.inl.inj hmaps

/-- Forestness of the exact deleted-cluster graph is invariant under
whole-component restriction. -/
theorem deletedClusterGraph_isForest_iff_selectedSource
    (realization : ComponentRestrictionRealization source target components) :
    (target.incidence.deletedClusterGraph
        realization.targetWellFormed.atomsHaveTwoBottomPorts).IsForest ↔
      realization.selectedDeletedClusterGraph.IsForest :=
  realization.deletedClusterGraphIsoSelectedSource.isForest_iff

/-- Direct forest inheritance from the full source graph to the standalone
target graph through restriction to whole complete components. -/
theorem deletedClusterGraph_isForest_of_source
    (realization : ComponentRestrictionRealization source target components)
    (hforest : (source.incidence.deletedClusterGraph
      realization.sourceWellFormed.atomsHaveTwoBottomPorts).IsForest) :
    (target.incidence.deletedClusterGraph
      realization.targetWellFormed.atomsHaveTwoBottomPorts).IsForest :=
  realization.deletedClusterGraph_isForest_iff_selectedSource.mpr
    (realization.selectedDeletedClusterGraph_isForest_of_source hforest)

end ComponentRestrictionRealization

end

end Boltzmann.Molecule
