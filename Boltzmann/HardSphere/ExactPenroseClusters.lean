module

public import Boltzmann.HardSphere.PenroseMolecules
public import Boltzmann.Molecule.DeletedClusterGraph

/-!
# Exact cluster bounds for paper Definition 5.7

The older Definition-5.7 interface uses a quotient whose vertices are
retained C-atoms.  Such a quotient cannot represent a cluster that becomes
an empty end after all O-atoms are deleted.  This file supplies a
non-destructive source-exact adapter based on `RawIncidence.DeletedCluster`,
whose representatives are raw molecule edges.

The adapter has four exact finite fibers.

* Every raw edge and particle line has a deleted-cluster owner.
* Every deleted cluster has a complete-molecule component owner.
* The particle number of a cluster is the cardinality of its particle-line
  fiber.
* The recollision number is the circuit rank of the literal post-deletion
  bond multigraph induced on that cluster.

Consequently isolated empty ends and C-free particle lines contribute one
cluster to their complete component, zero particles outside their own line,
and circuit rank zero.  No identification with the legacy C-atom-only
carrier is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics
open Boltzmann.Molecule

noncomputable section

/-! ## Connectivity facts for the edge-based deleted-cluster carrier -/

/-- Edges in one maximal ov-segment remain in one cluster after all O-atoms
are deleted. -/
theorem definition57SameDeletedCluster_of_sameMaximalOvSegment
    {M : RawIncidence} {first second : M.Edge}
    (hsame : M.SameMaximalOvSegment first second) :
    M.SameDeletedCluster first second := by
  induction hsame with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih =>
      exact Relation.EqvGen.trans _ _ _ ih
        (Relation.EqvGen.rel _ _ (Or.inr hstep))

/-- Every edge in an oriented particle-line traversal has the same exact
deleted-cluster owner as its incoming edge. -/
theorem definition57LineTraversal_sameDeletedCluster_incoming_of_mem
    {M : RawIncidence} {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) {edge : M.Edge}
    (hedge : edge ∈ walk.edges) :
    M.SameDeletedCluster incoming edge := by
  induction walk with
  | @finish incoming top atom serial =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons,
        List.not_mem_nil, or_false] at hedge
      rcases hedge with rfl | rfl
      · exact Relation.EqvGen.refl _
      · cases hkind : M.atomKind atom with
        | C =>
            exact Relation.EqvGen.rel _ _ (Or.inl
              ⟨atom, .bottom, .top, hkind, serial.1, serial.2.1⟩)
        | O =>
            exact Relation.EqvGen.rel _ _ (Or.inr
              (Or.inl ⟨atom, hkind, serial⟩))
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.edges, List.mem_cons] at hedge
      rcases hedge with rfl | hrest
      · exact Relation.EqvGen.refl _
      · have hfirst : M.SameDeletedCluster incoming bond := by
          cases hkind : M.atomKind child with
          | C =>
              exact Relation.EqvGen.rel _ _ (Or.inl
                ⟨child, .bottom, .top, hkind, serial.1, serial.2.1⟩)
          | O =>
              exact Relation.EqvGen.rel _ _ (Or.inr
                (Or.inl ⟨child, hkind, serial⟩))
        exact Relation.EqvGen.trans _ _ _ hfirst (ih hrest)

/-! ## Exact owners -/

/-- The exact cluster carrier obtained by deleting every O-atom.  Its edge
quotient retains clusters with no C-atoms. -/
abbrev Definition57ExactCluster (M : LabeledMolecule) :=
  M.data.incidence.DeletedCluster

/-- The exact complete-component carrier, including atom-free lines. -/
abbrev Definition57ExactComponent (M : LabeledMolecule) :=
  M.data.incidence.MoleculeComponent

/-- The exact deleted cluster containing a raw edge. -/
def definition57ExactClusterOfEdge (M : LabeledMolecule)
    (edge : M.data.incidence.Edge) : Definition57ExactCluster M :=
  M.data.incidence.deletedClusterOfEdge edge

/-- The exact deleted cluster containing a particle line, selected by its
certified bottom end. -/
def definition57ExactClusterOfLine (M : LabeledMolecule)
    (line : M.data.incidence.Line) : Definition57ExactCluster M :=
  M.data.incidence.deletedClusterOfEdge
    (M.wellFormed.lineEndWellFormed.bottomEndOf line).1

/-- Every raw edge has the same exact deleted-cluster owner as its particle
line. -/
theorem definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
    (M : LabeledMolecule) (line : M.data.incidence.Line)
    (edge : M.data.incidence.Edge)
    (howner : M.data.incidence.lineOfEdge edge = line) :
    definition57ExactClusterOfEdge M edge =
      definition57ExactClusterOfLine M line := by
  have hedge : edge ∈ M.data.incidence.edgesOfLine line :=
    (M.data.incidence.mem_edgesOfLine line edge).mpr howner
  by_cases hempty : M.data.incidence.edgeForm
      (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 = .emptyEnd
  · rw [M.wellFormed.linePathWellFormed.edgesOfLine_eq_singleton_of_bottom_emptyEnd
      line hempty] at hedge
    have hedgeEq : edge =
        (M.wellFormed.lineEndWellFormed.bottomEndOf line).1 := by
      simpa using hedge
    subst edge
    rfl
  · obtain ⟨_top, startAtom, walk, _hedgesNodup, _hatomsNodup,
      hwalkEdges⟩ :=
      M.wellFormed.linePathWellFormed.exists_traversal_of_bottom_not_emptyEnd
        line hempty
    have hedgeWalkFinset : edge ∈ walk.edges.toFinset := by
      rw [hwalkEdges]
      exact hedge
    have hedgeWalk : edge ∈ walk.edges := by
      simpa using hedgeWalkFinset
    rw [definition57ExactClusterOfEdge, definition57ExactClusterOfLine,
      M.data.incidence.deletedClusterOfEdge_eq_iff]
    exact (definition57LineTraversal_sameDeletedCluster_incoming_of_mem
      walk hedgeWalk).symm

/-- The complete molecule component containing one exact deleted cluster. -/
def definition57ExactComponentOfCluster (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M) : Definition57ExactComponent M :=
  M.data.incidence.deletedClusterToMoleculeComponent cluster

/-- The complete component containing one particle line. -/
def definition57ExactComponentOfLine (M : LabeledMolecule)
    (line : M.data.incidence.Line) : Definition57ExactComponent M :=
  M.data.incidence.moleculeComponentOfLine
    M.wellFormed.lineEndWellFormed line

/-- The cluster owner and complete-component owner of a raw edge commute. -/
@[simp]
theorem definition57ExactComponentOfCluster_clusterOfEdge
    (M : LabeledMolecule) (edge : M.data.incidence.Edge) :
    definition57ExactComponentOfCluster M
        (definition57ExactClusterOfEdge M edge) =
      M.data.incidence.moleculeComponentOfEdge edge :=
  rfl

/-- The exact cluster of a line lies in the exact component of that line. -/
@[simp]
theorem definition57ExactComponentOfCluster_clusterOfLine
    (M : LabeledMolecule) (line : M.data.incidence.Line) :
    definition57ExactComponentOfCluster M
        (definition57ExactClusterOfLine M line) =
      definition57ExactComponentOfLine M line :=
  rfl

/-- Source-facing ownership of an exact cluster by a complete component. -/
def Definition57ExactClusterBelongsToComponent (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M)
    (component : Definition57ExactComponent M) : Prop :=
  definition57ExactComponentOfCluster M cluster = component

/-- The exact cluster fiber of one complete molecule component. -/
def definition57ExactClustersInComponent (M : LabeledMolecule)
    (component : Definition57ExactComponent M) :
    Finset (Definition57ExactCluster M) :=
  M.data.incidence.exactClustersInComponent component

@[simp]
theorem definition57_mem_exactClustersInComponent_iff
    (M : LabeledMolecule) (component : Definition57ExactComponent M)
    (cluster : Definition57ExactCluster M) :
    cluster ∈ definition57ExactClustersInComponent M component ↔
      Definition57ExactClusterBelongsToComponent M cluster component := by
  exact M.data.incidence.mem_exactClustersInComponent_iff component cluster

/-! ## Exact particle and post-deletion bond fibers -/

/-- The particle lines of one exact deleted cluster. -/
def definition57ExactClusterLines (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M) :
    Finset M.data.incidence.Line := by
  classical
  exact M.data.incidence.lineFinset.filter fun line =>
    definition57ExactClusterOfLine M line = cluster

@[simp]
theorem definition57_mem_exactClusterLines_iff
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (line : M.data.incidence.Line) :
    line ∈ definition57ExactClusterLines M cluster ↔
      definition57ExactClusterOfLine M line = cluster := by
  simp [definition57ExactClusterLines]

/-- Paper notation `|M_j|_p` for an exact cluster. -/
def definition57ExactClusterParticleNumber (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M) : ℕ :=
  (definition57ExactClusterLines M cluster).card

/-- The particle number of a deleted cluster never exceeds the total number
of particle lines. -/
theorem definition57ExactClusterParticleNumber_le_lineCount
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    definition57ExactClusterParticleNumber M cluster ≤
      M.data.incidence.lineCount := by
  classical
  rw [definition57ExactClusterParticleNumber,
    ← M.data.incidence.card_lineFinset]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Every exact deleted cluster contains at least one particle line.  This
includes a cluster represented only by an empty end. -/
theorem definition57ExactClusterParticleNumber_pos
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    0 < definition57ExactClusterParticleNumber M cluster := by
  rw [definition57ExactClusterParticleNumber, Finset.card_pos]
  refine Quotient.inductionOn cluster ?_
  intro edge
  refine ⟨M.data.incidence.lineOfEdge edge, ?_⟩
  rw [definition57_mem_exactClusterLines_iff]
  exact (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner
    M (M.data.incidence.lineOfEdge edge) edge rfl).symm

/-- The retained C-atoms incident to edges of one exact deleted cluster. -/
def definition57ExactClusterCAtoms (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M) :
    Finset M.data.incidence.CAtom := by
  classical
  exact M.data.incidence.cAtomFinset.filter fun atom =>
    ∃ (edge : M.data.incidence.Edge) (side : Side),
      definition57ExactClusterOfEdge M edge = cluster ∧
        M.data.incidence.EdgeAtAtomOnSide atom.1 side edge

@[simp]
theorem definition57_mem_exactClusterCAtoms_iff
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (atom : M.data.incidence.CAtom) :
    atom ∈ definition57ExactClusterCAtoms M cluster ↔
      ∃ (edge : M.data.incidence.Edge) (side : Side),
        definition57ExactClusterOfEdge M edge = cluster ∧
          M.data.incidence.EdgeAtAtomOnSide atom.1 side edge := by
  simp [definition57ExactClusterCAtoms]

/-- Each boundary side of a post-deletion bond contains exactly one retained
C-atom.  The two slots are counted separately, including a possible loop. -/
theorem definition57ExactBond_boundary_cards {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) :
    let segment := M.orientedCSkeletonEdge hpath bond.1
    (M.cAtomsAtEdgeSide segment.firstEdge .top).card = 1 ∧
      (M.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 1 := by
  let segment := M.orientedCSkeletonEdge hpath bond.1
  have hslots : M.cSkeletonEndpointSlotNumber hpath bond.1 = 2 :=
    (M.cSkeletonEdgeForm_eq_bond_iff hpath bond.1).mp bond.2
  have hlower := M.card_cAtomsAtEdgeSide_le_one
    hpath segment.firstEdge .top
  have hupper := M.card_cAtomsAtEdgeSide_le_one
    hpath segment.lastEdge .bottom
  change
    (M.cAtomsAtEdgeSide segment.firstEdge .top).card = 1 ∧
      (M.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 1
  change
    (M.cAtomsAtEdgeSide segment.firstEdge .top).card +
      (M.cAtomsAtEdgeSide segment.lastEdge .bottom).card = 2 at hslots
  omega

/-- The retained C-atom in the lower boundary slot of a post-deletion bond. -/
def definition57ExactBondLowerCAtom {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) : M.CAtom :=
  let segment := M.orientedCSkeletonEdge hpath bond.1
  Classical.choose
    ((Finset.card_pos (s := M.cAtomsAtEdgeSide segment.firstEdge .top)).mp (by
    rw [(definition57ExactBond_boundary_cards hpath bond).1]
    omega))

/-- The retained C-atom in the upper boundary slot of a post-deletion bond. -/
def definition57ExactBondUpperCAtom {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) : M.CAtom :=
  let segment := M.orientedCSkeletonEdge hpath bond.1
  Classical.choose
    ((Finset.card_pos (s := M.cAtomsAtEdgeSide segment.lastEdge .bottom)).mp (by
    rw [(definition57ExactBond_boundary_cards hpath bond).2]
    omega))

theorem definition57ExactBondLowerCAtom_mem {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) :
    let segment := M.orientedCSkeletonEdge hpath bond.1
    definition57ExactBondLowerCAtom hpath bond ∈
      M.cAtomsAtEdgeSide segment.firstEdge .top := by
  intro segment
  exact Classical.choose_spec
    ((Finset.card_pos (s := M.cAtomsAtEdgeSide segment.firstEdge .top)).mp (by
    rw [(definition57ExactBond_boundary_cards hpath bond).1]
    omega))

theorem definition57ExactBondUpperCAtom_mem {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) :
    let segment := M.orientedCSkeletonEdge hpath bond.1
    definition57ExactBondUpperCAtom hpath bond ∈
      M.cAtomsAtEdgeSide segment.lastEdge .bottom := by
  intro segment
  exact Classical.choose_spec
    ((Finset.card_pos (s := M.cAtomsAtEdgeSide segment.lastEdge .bottom)).mp (by
    rw [(definition57ExactBond_boundary_cards hpath bond).2]
    omega))

/-- The literal post-deletion bonds belonging to one exact cluster.  The
first oriented edge is only a canonical representative of the maximal
ov-segment; all its edges have the same deleted-cluster owner. -/
abbrev Definition57ExactClusterBond (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M) :=
  {bond : M.data.incidence.CSkeletonBond
      M.wellFormed.linePathWellFormed //
    definition57ExactClusterOfEdge M
      (M.data.incidence.orientedCSkeletonEdge
        M.wellFormed.linePathWellFormed bond.1).firstEdge = cluster}

noncomputable instance definition57ExactClusterBondFintype
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    Fintype (Definition57ExactClusterBond M cluster) :=
  Fintype.ofFinite _

/-- The retained C-atom carrier of one exact cluster. -/
abbrev Definition57ExactClusterCAtom (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M) :=
  {atom : M.data.incidence.CAtom //
    atom ∈ definition57ExactClusterCAtoms M cluster}

noncomputable instance definition57ExactClusterCAtomFintype
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    Fintype (Definition57ExactClusterCAtom M cluster) :=
  Fintype.ofFinite _

/-- Lower endpoint of one exact-cluster bond, with ownership certified. -/
def definition57ExactClusterBondLowerEndpoint (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M)
    (bond : Definition57ExactClusterBond M cluster) :
    Definition57ExactClusterCAtom M cluster := by
  let segment := M.data.incidence.orientedCSkeletonEdge
    M.wellFormed.linePathWellFormed bond.1.1
  let atom := definition57ExactBondLowerCAtom
    M.wellFormed.linePathWellFormed bond.1
  refine ⟨atom, (definition57_mem_exactClusterCAtoms_iff
    M cluster atom).2 ?_⟩
  refine ⟨segment.firstEdge, .top, bond.2, ?_⟩
  exact (M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
    (definition57ExactBondLowerCAtom_mem
      M.wellFormed.linePathWellFormed bond.1)

/-- Upper endpoint of one exact-cluster bond, with ownership certified. -/
def definition57ExactClusterBondUpperEndpoint (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M)
    (bond : Definition57ExactClusterBond M cluster) :
    Definition57ExactClusterCAtom M cluster := by
  let segment := M.data.incidence.orientedCSkeletonEdge
    M.wellFormed.linePathWellFormed bond.1.1
  let atom := definition57ExactBondUpperCAtom
    M.wellFormed.linePathWellFormed bond.1
  have hsame : M.data.incidence.SameDeletedCluster
      segment.firstEdge segment.lastEdge :=
    definition57SameDeletedCluster_of_sameMaximalOvSegment
      (segment.sameMaximalOvSegment_firstEdge_of_mem segment.lastEdge_mem)
  have howners : definition57ExactClusterOfEdge M segment.firstEdge =
      definition57ExactClusterOfEdge M segment.lastEdge :=
    (M.data.incidence.deletedClusterOfEdge_eq_iff
      segment.firstEdge segment.lastEdge).2 hsame
  have hlast : definition57ExactClusterOfEdge M segment.lastEdge = cluster :=
    howners.symm.trans bond.2
  refine ⟨atom, (definition57_mem_exactClusterCAtoms_iff
    M cluster atom).2 ?_⟩
  refine ⟨segment.lastEdge, .bottom, hlast, ?_⟩
  exact (M.data.incidence.mem_cAtomsAtEdgeSide _ _ _).mp
    (definition57ExactBondUpperCAtom_mem
      M.wellFormed.linePathWellFormed bond.1)

/-- The literal post-deletion bond multigraph induced on one exact cluster.
Bond identities, loops, and parallel bonds are retained. -/
def definition57ExactClusterBondMultigraph (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M) :
    FiniteUndirectedMultigraph
      (Definition57ExactClusterCAtom M cluster)
      (Definition57ExactClusterBond M cluster) where
  endpoints := fun bond => Sym2.mk
    (definition57ExactClusterBondLowerEndpoint M cluster bond)
    (definition57ExactClusterBondUpperEndpoint M cluster bond)

/-- Definition 3.13's recollision number for one exact post-deletion
cluster. -/
def definition57ExactClusterRecollisionNumber (M : LabeledMolecule)
    (cluster : Definition57ExactCluster M) : ℤ :=
  (definition57ExactClusterBondMultigraph M cluster).circuitRank

/-- The recollision number is literally bonds minus retained C-atoms plus
the number of connected components of their induced multigraph. -/
theorem definition57ExactClusterRecollisionNumber_eq_card_excess
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    definition57ExactClusterRecollisionNumber M cluster =
      (Fintype.card (Definition57ExactClusterBond M cluster) : ℤ) -
        (Fintype.card (Definition57ExactClusterCAtom M cluster) : ℤ) +
          Fintype.card
            (definition57ExactClusterBondMultigraph M cluster).Component := by
  rfl

/-- Remark 3.14 for the exact post-deletion cluster carrier. -/
theorem definition57ExactClusterRecollisionNumber_nonneg
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M) :
    0 ≤ definition57ExactClusterRecollisionNumber M cluster :=
  (definition57ExactClusterBondMultigraph M cluster).circuitRank_nonneg

/-- A cluster with no retained C-atoms has no post-deletion bonds and has
recollision number zero.  In particular this covers isolated empty ends and
C-free particle-line clusters. -/
theorem definition57ExactClusterRecollisionNumber_eq_zero_of_cAtoms_eq_empty
    (M : LabeledMolecule) (cluster : Definition57ExactCluster M)
    (hempty : definition57ExactClusterCAtoms M cluster = ∅) :
    definition57ExactClusterRecollisionNumber M cluster = 0 := by
  let atomEmpty : IsEmpty (Definition57ExactClusterCAtom M cluster) :=
    ⟨fun atom => by
      have hmem := atom.2
      have hmemEmpty : atom.1 ∈
          (∅ : Finset M.data.incidence.CAtom) :=
        Eq.mp (congrArg (fun atoms => atom.1 ∈ atoms) hempty) hmem
      simp at hmemEmpty⟩
  let bondEmpty : IsEmpty (Definition57ExactClusterBond M cluster) :=
    ⟨fun bond => atomEmpty.false
      (definition57ExactClusterBondLowerEndpoint M cluster bond)⟩
  let componentEmpty : IsEmpty
      (definition57ExactClusterBondMultigraph M cluster).Component :=
    ⟨fun component => Quotient.inductionOn component atomEmpty.false⟩
  rw [definition57ExactClusterRecollisionNumber_eq_card_excess,
    Fintype.card_eq_zero_iff.mpr bondEmpty,
    Fintype.card_eq_zero_iff.mpr atomEmpty,
    Fintype.card_eq_zero_iff.mpr componentEmpty]
  norm_num

/-! ## Exact component counts and Definition-5.7 bounds -/

/-- Number of exact post-deletion clusters in one complete component.  This
fiber count includes isolated empty ends and clusters created from O-only
particle lines. -/
def definition57ExactComponentClusterNumber (M : LabeledMolecule)
    (component : Definition57ExactComponent M) : ℕ :=
  (definition57ExactClustersInComponent M component).card

/-- Every complete component owns at least one exact deleted cluster. -/
theorem definition57ExactComponentClusterNumber_pos
    (M : LabeledMolecule) (component : Definition57ExactComponent M) :
    0 < definition57ExactComponentClusterNumber M component := by
  refine Finset.card_pos.mpr ?_
  refine Quotient.inductionOn component ?_
  intro edge
  refine ⟨definition57ExactClusterOfEdge M edge, ?_⟩
  rw [definition57_mem_exactClustersInComponent_iff]
  change Definition57ExactClusterBelongsToComponent M
    (definition57ExactClusterOfEdge M edge)
    (M.data.incidence.moleculeComponentOfEdge edge)
  rfl

/-- In a C-molecule, deleting O-atoms changes nothing, so every complete
component contains exactly one exact cluster. -/
theorem definition57ExactComponentClusterNumber_eq_one_of_isCMolecule
    (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    (component : Definition57ExactComponent M) :
    definition57ExactComponentClusterNumber M component = 1 := by
  rw [definition57ExactComponentClusterNumber, Finset.card_eq_one]
  let cluster := hC.moleculeComponentToDeletedCluster component
  refine ⟨cluster, ?_⟩
  ext current
  rw [Finset.mem_singleton,
    definition57_mem_exactClustersInComponent_iff]
  change M.data.incidence.deletedClusterToMoleculeComponent current =
      component ↔ current = cluster
  exact hC.deletedClusterEquivMoleculeComponent.eq_symm_apply.symm

/-- The two per-cluster inequalities in Definition 5.7(3b), now quantified
over every exact cluster, including empty-end clusters. -/
def Definition57ExactEveryClusterWithinBounds
    (parameters : Definition57Parameters) (M : LabeledMolecule) : Prop :=
  ∀ cluster : Definition57ExactCluster M,
    definition57ExactClusterParticleNumber M cluster ≤ parameters.Lambda ∧
      definition57ExactClusterRecollisionNumber M cluster ≤
        (parameters.Gamma : ℤ)

/-- The component cap and cluster bounds for the source set `F_Lambda`. -/
def Definition57ExactFBounds
    (parameters : Definition57Parameters) (M : LabeledMolecule) : Prop :=
  Definition57ExactEveryClusterWithinBounds parameters M ∧
    ∀ component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component < parameters.Lambda

/-- The component cap, unique saturated component, and cluster bounds for
the source set `F_Lambda^err`. -/
def Definition57ExactFErrorBounds
    (parameters : Definition57Parameters) (M : LabeledMolecule) : Prop :=
  Definition57ExactEveryClusterWithinBounds parameters M ∧
    (∀ component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component ≤
        parameters.Lambda) ∧
    ∃! component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component = parameters.Lambda

/-- A complete component contains a root particle line.  The complete
edge-component carrier handles atom-free root lines without a separate sum
case. -/
def Definition57ExactComponentContainsRoot (M : LabeledMolecule)
    (component : Definition57ExactComponent M) : Prop :=
  ∃ line : M.data.incidence.Line,
    M.data.layers.IsRootLine line ∧
      definition57ExactComponentOfLine M line = component

/-- Definition 5.7(3c)'s exact auxiliary cluster-graph forest condition. -/
def Definition57ExactClusterGraphIsForest (M : LabeledMolecule) : Prop :=
  (M.data.incidence.deletedClusterGraph
    M.wellFormed.atomsHaveTwoBottomPorts).IsForest

/-- The common source-exact clauses of `F_Lambda` and `F_Lambda^err`.
Unlike the legacy predicate, every quantifier uses a carrier that retains
empty-end clusters and O-only components. -/
def Definition57ExactCommonRepresentativeConditions
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) : Prop :=
  1 ≤ ell ∧
    Definition57IsSingleLayerAt ell M ∧
    Definition57RootLabelsAreInitialSegment s M ∧
    (∀ component : Definition57ExactComponent M,
      Definition57ExactComponentContainsRoot M component) ∧
    Definition57ExactEveryClusterWithinBounds parameters M ∧
    Definition57ExactClusterGraphIsForest M

/-- Source-exact labeled representative predicate for `F_Lambda`. -/
def Definition57ExactIsFRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) : Prop :=
  Definition57ExactCommonRepresentativeConditions parameters ell s M ∧
    ∀ component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component < parameters.Lambda

/-- Source-exact labeled representative predicate for `F_Lambda^err`. -/
def Definition57ExactIsFErrorRepresentative
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) : Prop :=
  Definition57ExactCommonRepresentativeConditions parameters ell s M ∧
    (∀ component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component ≤
        parameters.Lambda) ∧
    ∃! component : Definition57ExactComponent M,
      definition57ExactComponentClusterNumber M component = parameters.Lambda

/-- The literal source-exact labeled set `F_Lambda`. -/
abbrev Definition57ExactF
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  {M : LabeledMolecule //
    Definition57ExactIsFRepresentative parameters ell s M}

/-- The literal source-exact labeled set `F_Lambda^err`. -/
abbrev Definition57ExactFError
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  {M : LabeledMolecule //
    Definition57ExactIsFErrorRepresentative parameters ell s M}

/-- Definition-3.3 equivalence restricted to the source-exact
`F_Lambda` representatives. -/
abbrev definition57ExactFRepresentativeSetoid
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  representativeSetoid
    (Definition57ExactIsFRepresentative parameters ell s)

/-- Definition-3.3 equivalence restricted to the source-exact
`F_Lambda^err` representatives. -/
abbrev definition57ExactFErrorRepresentativeSetoid
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  representativeSetoid
    (Definition57ExactIsFErrorRepresentative parameters ell s)

/-- Fully exposed exact `F_Lambda` bounds. -/
theorem definition57ExactFBounds_iff
    (parameters : Definition57Parameters) (M : LabeledMolecule) :
    Definition57ExactFBounds parameters M ↔
      Definition57ExactEveryClusterWithinBounds parameters M ∧
        ∀ component : Definition57ExactComponent M,
          definition57ExactComponentClusterNumber M component <
            parameters.Lambda :=
  Iff.rfl

/-- Fully exposed exact `F_Lambda^err` bounds. -/
theorem definition57ExactFErrorBounds_iff
    (parameters : Definition57Parameters) (M : LabeledMolecule) :
    Definition57ExactFErrorBounds parameters M ↔
      Definition57ExactEveryClusterWithinBounds parameters M ∧
        (∀ component : Definition57ExactComponent M,
          definition57ExactComponentClusterNumber M component ≤
            parameters.Lambda) ∧
        ∃! component : Definition57ExactComponent M,
          definition57ExactComponentClusterNumber M component =
            parameters.Lambda :=
  Iff.rfl

/-- Fully exposed membership in the source-exact set `F_Lambda`. -/
theorem definition57Exact_mem_F_iff
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) :
    Definition57ExactIsFRepresentative parameters ell s M ↔
      Definition57ExactCommonRepresentativeConditions
          parameters ell s M ∧
        ∀ component : Definition57ExactComponent M,
          definition57ExactComponentClusterNumber M component <
            parameters.Lambda :=
  Iff.rfl

/-- Fully exposed membership in the source-exact set `F_Lambda^err`. -/
theorem definition57Exact_mem_FError_iff
    (parameters : Definition57Parameters) (ell s : ℕ)
    (M : LabeledMolecule) :
    Definition57ExactIsFErrorRepresentative parameters ell s M ↔
      Definition57ExactCommonRepresentativeConditions
          parameters ell s M ∧
        (∀ component : Definition57ExactComponent M,
          definition57ExactComponentClusterNumber M component ≤
            parameters.Lambda) ∧
        ∃! component : Definition57ExactComponent M,
          definition57ExactComponentClusterNumber M component =
            parameters.Lambda :=
  Iff.rfl

end

end Boltzmann.HardSphere
