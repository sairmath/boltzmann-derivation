module

public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.OvSegment
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Deleting overlap atoms and forming clusters

This file formalizes paper Definitions 3.10--3.11 at the derived finite-
combinatorics level.  Deleting every O-atom leaves the C-atoms, and each
maximal ov-segment becomes one edge identity of the deleted skeleton.  Its
zero, one, or two retained C-endpoint slots determine whether it is an empty
end, a nonempty end, or a bond.  Endpoint slots, rather than a set cardinality,
also give the correct bond form in the logically possible loop case.  Thus
distinct maximal ov-segments remain distinct even when they have the same two
endpoints.

The construction is derived from `RawIncidence` and a certified particle-line
path; it contains no user-chosen deletion order or reconnection data.  The
proved equivalence with the unique oriented representative is used only to
expose the two boundary sides of an extensional maximal ov-segment.
Definition 3.10 says
that particle lines and maximal ov-segments are not broken by deletion, which
is exactly the invariant represented here.

This is intentionally not a second `RawIncidence` reconstruction.  In
particular, the cluster construction does not use initial links, layers, or
the free/fixed status of ends, so those fields are not invented.  The exact
derived data needed by Definition 3.11 are retained C-atoms, maximal-segment
edge identities, their C-endpoints, C-connectivity, and one auxiliary edge
identity for each joining O-atom.  A full incidence-level create/delete
operation, including end-status transport and a proof that creation inverts
deletion, remains a separate formalization task; no such surgery is claimed
here.  Accordingly, this module implements the exact cluster-relevant
quotient of deletion, not the full create/delete inverse operation.
-/

@[expose] public section

namespace Boltzmann.Molecule

namespace RawIncidence

noncomputable section

/-! ## The all-O-deleted C-skeleton -/

/-- A retained atom after all O-atoms are deleted. -/
abbrev CAtom (M : RawIncidence) :=
  {atom : M.Atom // M.atomKind atom = .C}

/-- An atom deleted by the all-O deletion.  Its identity is retained for the
auxiliary cluster multigraph. -/
abbrev OAtom (M : RawIncidence) :=
  {atom : M.Atom // M.atomKind atom = .O}

/-- The finite set of all retained C-atoms. -/
def cAtomFinset (M : RawIncidence) : Finset M.CAtom :=
  Finset.univ

/-- The finite set of all deleted O-atoms. -/
def oAtomFinset (M : RawIncidence) : Finset M.OAtom :=
  Finset.univ

@[simp]
theorem mem_cAtomFinset (M : RawIncidence) (atom : M.CAtom) :
    atom ∈ M.cAtomFinset := by
  simp [cAtomFinset]

@[simp]
theorem mem_oAtomFinset (M : RawIncidence) (atom : M.OAtom) :
    atom ∈ M.oAtomFinset := by
  simp [oAtomFinset]

/-- The retained subtype has exactly the number of collision atoms in the
original incidence carrier. -/
theorem card_cAtomFinset_eq_collisionAtoms (M : RawIncidence) :
    M.cAtomFinset.card = M.collisionAtoms.card := by
  classical
  rw [cAtomFinset, Finset.card_univ]
  exact Fintype.card_of_subtype M.collisionAtoms (by simp)

/-- The deleted subtype has exactly the number of overlap atoms in the
original incidence carrier. -/
theorem card_oAtomFinset_eq_overlapAtoms (M : RawIncidence) :
    M.oAtomFinset.card = M.overlapAtoms.card := by
  classical
  rw [oAtomFinset, Finset.card_univ]
  exact Fintype.card_of_subtype M.overlapAtoms (by simp)

/-- One edge identity in the all-O-deleted skeleton.  Definition 3.10 leaves
maximal ov-segments unbroken, so maximal ov-segments are exactly the new edge
identities. -/
abbrev CSkeletonEdge (M : RawIncidence) := M.MaximalOvSegment

/-- All edge identities in the all-O-deleted skeleton. -/
def cSkeletonEdgeFinset (M : RawIncidence) : Finset M.CSkeletonEdge :=
  Finset.univ

@[simp]
theorem mem_cSkeletonEdgeFinset (M : RawIncidence)
    (edge : M.CSkeletonEdge) : edge ∈ M.cSkeletonEdgeFinset := by
  simp [cSkeletonEdgeFinset]

/-- There is exactly one deleted-skeleton edge identity for each maximal
ov-segment edge class. -/
theorem card_cSkeletonEdgeFinset_eq_maximalOvSegments (M : RawIncidence) :
    M.cSkeletonEdgeFinset.card = M.maximalOvSegments.card := by
  simp [cSkeletonEdgeFinset]

/-- The unique source-facing maximal oriented representative of an
extensional maximal ov-segment.  It is obtained from the proved
orientation-preserving equivalence, rather than from an arbitrary choice. -/
noncomputable def orientedCSkeletonEdge {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge) : M.OvSegment :=
  ((OvSegment.maximalOrientedOvSegmentEquiv hpath).symm edge).1

/-- The chosen representative really is maximal. -/
theorem orientedCSkeletonEdge_isMaximal {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge) :
  (M.orientedCSkeletonEdge hpath edge).IsMaximal :=
  ((OvSegment.maximalOrientedOvSegmentEquiv hpath).symm edge).2

/-- The chosen representative has exactly the extensional maximal-segment
edge class it represents. -/
theorem orientedCSkeletonEdge_toFinset {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge) :
  (M.orientedCSkeletonEdge hpath edge).edges.toFinset = edge.1 :=
  OvSegment.maximalOrientedOvSegmentEquiv_symm_toFinset hpath edge

/-- Retained C-atoms incident to one local side of an original edge. -/
def cAtomsAtEdgeSide (M : RawIncidence) (edge : M.Edge) (side : Side) :
    Finset M.CAtom := by
  classical
  exact Finset.univ.filter fun atom =>
    M.EdgeAtAtomOnSide atom.1 side edge

@[simp]
theorem mem_cAtomsAtEdgeSide (M : RawIncidence) (edge : M.Edge)
    (side : Side) (atom : M.CAtom) :
    atom ∈ M.cAtomsAtEdgeSide edge side ↔
      M.EdgeAtAtomOnSide atom.1 side edge := by
  simp [cAtomsAtEdgeSide]

/-- A certified edge has at most one retained atom on a fixed local side. -/
theorem card_cAtomsAtEdgeSide_le_one {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.Edge) (side : Side) :
    (M.cAtomsAtEdgeSide edge side).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro atom₁ hatom₁ atom₂ hatom₂
  apply Subtype.ext
  exact hpath.eq_atom_of_edgeAtAtomOnSide
    ((M.mem_cAtomsAtEdgeSide edge side atom₁).mp hatom₁)
    ((M.mem_cAtomsAtEdgeSide edge side atom₂).mp hatom₂)

/-- The retained C-endpoints of one deleted-skeleton edge.

The oriented path runs from the bottom end to the top end.  Consequently its
lower boundary is the top side of its first edge, and its upper boundary is
the bottom side of its last edge.  Internal incidences are precisely the
O-serial transitions erased by Definition 3.10. -/
def cSkeletonEndpoints {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge) :
    Finset M.CAtom :=
  let segment := M.orientedCSkeletonEdge hpath edge
  M.cAtomsAtEdgeSide segment.firstEdge .top ∪
    M.cAtomsAtEdgeSide segment.lastEdge .bottom

@[simp]
theorem mem_cSkeletonEndpoints {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge)
    (atom : M.CAtom) :
    atom ∈ M.cSkeletonEndpoints hpath edge ↔
      M.EdgeAtAtomOnSide atom.1 .top
          (M.orientedCSkeletonEdge hpath edge).firstEdge ∨
        M.EdgeAtAtomOnSide atom.1 .bottom
          (M.orientedCSkeletonEdge hpath edge).lastEdge := by
  simp [cSkeletonEndpoints]

/-- Every deleted-skeleton edge has at most its two boundary C-endpoints. -/
theorem card_cSkeletonEndpoints_le_two {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge) :
    (M.cSkeletonEndpoints hpath edge).card ≤ 2 := by
  let segment := M.orientedCSkeletonEdge hpath edge
  calc
    (M.cSkeletonEndpoints hpath edge).card ≤
        (M.cAtomsAtEdgeSide segment.firstEdge .top).card +
          (M.cAtomsAtEdgeSide segment.lastEdge .bottom).card := by
            simpa [cSkeletonEndpoints, segment] using
              Finset.card_union_le
                (M.cAtomsAtEdgeSide segment.firstEdge .top)
                (M.cAtomsAtEdgeSide segment.lastEdge .bottom)
    _ ≤ 1 + 1 := Nat.add_le_add
      (M.card_cAtomsAtEdgeSide_le_one hpath segment.firstEdge .top)
      (M.card_cAtomsAtEdgeSide_le_one hpath segment.lastEdge .bottom)
    _ = 2 := rfl

/-- Number of retained boundary incidences of a deleted-skeleton edge.

Unlike `cSkeletonEndpoints.card`, this counts the two boundary slots
separately.  This is the source-exact arity even if both ends happen to name
the same C-atom. -/
def cSkeletonEndpointSlotNumber {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge) : ℕ :=
  let segment := M.orientedCSkeletonEdge hpath edge
  (M.cAtomsAtEdgeSide segment.firstEdge .top).card +
    (M.cAtomsAtEdgeSide segment.lastEdge .bottom).card

/-- A deleted-skeleton edge has at most two retained endpoint slots. -/
theorem cSkeletonEndpointSlotNumber_le_two {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge) :
    M.cSkeletonEndpointSlotNumber hpath edge ≤ 2 := by
  let segment := M.orientedCSkeletonEdge hpath edge
  unfold cSkeletonEndpointSlotNumber
  exact (Nat.add_le_add
    (M.card_cAtomsAtEdgeSide_le_one hpath segment.firstEdge .top)
    (M.card_cAtomsAtEdgeSide_le_one hpath segment.lastEdge .bottom)).trans_eq rfl

/-- Forgetting which boundary slot an endpoint occupies can only decrease
the endpoint count. -/
theorem card_cSkeletonEndpoints_le_endpointSlotNumber {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge) :
    (M.cSkeletonEndpoints hpath edge).card ≤
      M.cSkeletonEndpointSlotNumber hpath edge := by
  let segment := M.orientedCSkeletonEdge hpath edge
  simpa [cSkeletonEndpoints, cSkeletonEndpointSlotNumber, segment] using
    Finset.card_union_le
      (M.cAtomsAtEdgeSide segment.firstEdge .top)
      (M.cAtomsAtEdgeSide segment.lastEdge .bottom)

/-- The endpoint-arity form of an edge after deleting all O-atoms.

This deliberately omits free/fixed end status: that status is irrelevant to
Definition 3.11 and cannot be reconstructed from C-endpoints alone. -/
inductive CSkeletonEdgeForm where
  | bond
  | nonemptyEnd
  | emptyEnd
  deriving DecidableEq, Repr

/-- Definition 3.10's post-deletion edge form, determined exactly by the
number of retained C-endpoint slots. -/
def cSkeletonEdgeForm {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge) :
    CSkeletonEdgeForm :=
  if M.cSkeletonEndpointSlotNumber hpath edge = 2 then .bond
  else if M.cSkeletonEndpointSlotNumber hpath edge = 1 then .nonemptyEnd
  else .emptyEnd

@[simp]
theorem cSkeletonEdgeForm_eq_bond_iff {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge) :
    M.cSkeletonEdgeForm hpath edge = .bond ↔
      M.cSkeletonEndpointSlotNumber hpath edge = 2 := by
  unfold cSkeletonEdgeForm
  by_cases htwo : M.cSkeletonEndpointSlotNumber hpath edge = 2
  · simp [htwo]
  · rw [ite_eq_right htwo]
    split <;> simp [htwo]

@[simp]
theorem cSkeletonEdgeForm_eq_nonemptyEnd_iff {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge) :
    M.cSkeletonEdgeForm hpath edge = .nonemptyEnd ↔
      M.cSkeletonEndpointSlotNumber hpath edge = 1 := by
  unfold cSkeletonEdgeForm
  by_cases htwo : M.cSkeletonEndpointSlotNumber hpath edge = 2
  · simp [htwo]
  · rw [ite_eq_right htwo]
    by_cases hone : M.cSkeletonEndpointSlotNumber hpath edge = 1
    · simp [hone]
    · simp [hone]

@[simp]
theorem cSkeletonEdgeForm_eq_emptyEnd_iff {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge) :
    M.cSkeletonEdgeForm hpath edge = .emptyEnd ↔
      M.cSkeletonEndpointSlotNumber hpath edge = 0 := by
  have hle := M.cSkeletonEndpointSlotNumber_le_two hpath edge
  unfold cSkeletonEdgeForm
  by_cases htwo : M.cSkeletonEndpointSlotNumber hpath edge = 2
  · simp [htwo]
  · rw [ite_eq_right htwo]
    by_cases hone : M.cSkeletonEndpointSlotNumber hpath edge = 1
    · simp [hone]
    · have hzero : M.cSkeletonEndpointSlotNumber hpath edge = 0 := by omega
      simp [hzero]

/-- Bond identities of the deleted C-skeleton.  Distinct parallel bonds are
not collapsed because the carrier remains the maximal-segment carrier. -/
abbrev CSkeletonBond {M : RawIncidence} (hpath : M.LinePathWellFormed) :=
  {edge : M.CSkeletonEdge // M.cSkeletonEdgeForm hpath edge = .bond}

/-- The finite collection of deleted-skeleton bond identities. -/
def cSkeletonBondFinset {M : RawIncidence}
    (hpath : M.LinePathWellFormed) : Finset (M.CSkeletonBond hpath) :=
  Finset.univ

@[simp]
theorem mem_cSkeletonBondFinset {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) :
    bond ∈ M.cSkeletonBondFinset hpath := by
  simp [cSkeletonBondFinset]

/-! ## C-skeleton connectivity and clusters -/

/-- Undirected adjacency of retained C-atoms in the all-O-deleted skeleton.
A bond identity is retained as the witness, although connectivity itself is
the induced existential relation. -/
def CSkeletonAdjacent {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (a b : M.CAtom) : Prop :=
  a ≠ b ∧ ∃ bond : M.CSkeletonBond hpath,
    a ∈ M.cSkeletonEndpoints hpath bond.1 ∧
      b ∈ M.cSkeletonEndpoints hpath bond.1

/-- Deleted-skeleton adjacency is symmetric. -/
theorem cSkeletonAdjacent_symm {M : RawIncidence}
    (hpath : M.LinePathWellFormed) {a b : M.CAtom}
    (h : M.CSkeletonAdjacent hpath a b) :
    M.CSkeletonAdjacent hpath b a := by
  rcases h with ⟨hne, bond, ha, hb⟩
  exact ⟨hne.symm, bond, hb, ha⟩

/-- Two distinct endpoints of one deleted-skeleton bond are adjacent. -/
theorem cSkeletonAdjacent_of_mem_bond {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath)
    {a b : M.CAtom} (ha : a ∈ M.cSkeletonEndpoints hpath bond.1)
    (hb : b ∈ M.cSkeletonEndpoints hpath bond.1) (hne : a ≠ b) :
    M.CSkeletonAdjacent hpath a b :=
  ⟨hne, bond, ha, hb⟩

/-- Connectivity among retained C-atoms after deleting all O-atoms. -/
def SameCSkeletonCluster {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (a b : M.CAtom) : Prop :=
  Relation.EqvGen (M.CSkeletonAdjacent hpath) a b

/-- The cluster-component setoid of Definition 3.11. -/
def cSkeletonClusterSetoid {M : RawIncidence}
    (hpath : M.LinePathWellFormed) : Setoid M.CAtom :=
  Relation.EqvGen.setoid (M.CSkeletonAdjacent hpath)

/-- A cluster is a connected component of the all-O-deleted C-skeleton. -/
abbrev CSkeletonCluster {M : RawIncidence}
    (hpath : M.LinePathWellFormed) :=
  Quotient (M.cSkeletonClusterSetoid hpath)

/-- The cluster containing a retained C-atom. -/
def cSkeletonClusterOf {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (atom : M.CAtom) :
    M.CSkeletonCluster hpath :=
  Quotient.mk'' atom

theorem cSkeletonClusterOf_eq_iff {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (a b : M.CAtom) :
    M.cSkeletonClusterOf hpath a = M.cSkeletonClusterOf hpath b ↔
      M.SameCSkeletonCluster hpath a b := by
  exact Quotient.eq

/-- Both endpoints of one deleted-skeleton bond lie in the same cluster.
This includes the loop case, where the endpoint identities already agree. -/
theorem cSkeletonClusterOf_eq_of_mem_bond {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath)
    {a b : M.CAtom} (ha : a ∈ M.cSkeletonEndpoints hpath bond.1)
    (hb : b ∈ M.cSkeletonEndpoints hpath bond.1) :
    M.cSkeletonClusterOf hpath a = M.cSkeletonClusterOf hpath b := by
  by_cases hab : a = b
  · exact congrArg (M.cSkeletonClusterOf hpath) hab
  · rw [M.cSkeletonClusterOf_eq_iff]
    exact Relation.EqvGen.rel a b
      (M.cSkeletonAdjacent_of_mem_bond hpath bond ha hb hab)

/-- All retained endpoints of one deleted-skeleton edge lie in one cluster.
If the endpoint identities differ, their two occupied boundary slots make the
edge a bond; if they agree, the conclusion is immediate. -/
theorem cSkeletonClusterOf_eq_of_mem_endpoints {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.CSkeletonEdge)
    {a b : M.CAtom} (ha : a ∈ M.cSkeletonEndpoints hpath edge)
    (hb : b ∈ M.cSkeletonEndpoints hpath edge) :
    M.cSkeletonClusterOf hpath a = M.cSkeletonClusterOf hpath b := by
  by_cases hab : a = b
  · exact congrArg (M.cSkeletonClusterOf hpath) hab
  · have hcard : 1 < (M.cSkeletonEndpoints hpath edge).card :=
      Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
    have hcardSlot :=
      M.card_cSkeletonEndpoints_le_endpointSlotNumber hpath edge
    have hslotLe := M.cSkeletonEndpointSlotNumber_le_two hpath edge
    have hslot : M.cSkeletonEndpointSlotNumber hpath edge = 2 := by omega
    let bond : M.CSkeletonBond hpath :=
      ⟨edge, (M.cSkeletonEdgeForm_eq_bond_iff hpath edge).mpr hslot⟩
    exact M.cSkeletonClusterOf_eq_of_mem_bond hpath bond ha hb

/-- All cluster identities. -/
def cSkeletonClusterFinset {M : RawIncidence}
    (hpath : M.LinePathWellFormed) :
    Finset (M.CSkeletonCluster hpath) := by
  classical
  exact Finset.univ

/-- The retained C-atoms in one cluster. -/
def cSkeletonClusterCAtoms {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (cluster : M.CSkeletonCluster hpath) :
    Finset M.CAtom := by
  classical
  exact M.cAtomFinset.filter fun atom =>
    M.cSkeletonClusterOf hpath atom = cluster

@[simp]
theorem mem_cSkeletonClusterCAtoms {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (cluster : M.CSkeletonCluster hpath)
    (atom : M.CAtom) :
    atom ∈ M.cSkeletonClusterCAtoms hpath cluster ↔
      M.cSkeletonClusterOf hpath atom = cluster := by
  simp [cSkeletonClusterCAtoms]

/-- Every retained C-atom belongs to its canonical cluster. -/
@[simp]
theorem mem_cSkeletonClusterCAtoms_clusterOf {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (atom : M.CAtom) :
    atom ∈ M.cSkeletonClusterCAtoms hpath
      (M.cSkeletonClusterOf hpath atom) := by
  simp

/-- Each retained C-atom belongs to exactly one cluster. -/
theorem existsUnique_cSkeletonCluster_containing {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (atom : M.CAtom) :
    ∃! cluster : M.CSkeletonCluster hpath,
      atom ∈ M.cSkeletonClusterCAtoms hpath cluster := by
  refine ⟨M.cSkeletonClusterOf hpath atom, by simp, ?_⟩
  intro cluster hcluster
  simpa using (M.mem_cSkeletonClusterCAtoms hpath cluster atom).mp hcluster |>.symm

/-- Distinct clusters have disjoint retained atom sets. -/
theorem disjoint_cSkeletonClusterCAtoms {M : RawIncidence}
    (hpath : M.LinePathWellFormed)
    {cluster₁ cluster₂ : M.CSkeletonCluster hpath}
    (hne : cluster₁ ≠ cluster₂) :
    Disjoint (M.cSkeletonClusterCAtoms hpath cluster₁)
      (M.cSkeletonClusterCAtoms hpath cluster₂) := by
  refine Finset.disjoint_left.mpr ?_
  intro atom h₁ h₂
  exact hne (((M.mem_cSkeletonClusterCAtoms hpath cluster₁ atom).mp h₁).symm.trans
    ((M.mem_cSkeletonClusterCAtoms hpath cluster₂ atom).mp h₂))

/-- The clusters partition the complete retained C-atom carrier. -/
theorem biUnion_cSkeletonClusterCAtoms_eq {M : RawIncidence}
    (hpath : M.LinePathWellFormed) :
    (M.cSkeletonClusterFinset hpath).biUnion
        (M.cSkeletonClusterCAtoms hpath) = M.cAtomFinset := by
  ext atom
  simp [cSkeletonClusterFinset, cAtomFinset]

/-- Number of retained C-atoms. -/
def cSkeletonAtomNumber (M : RawIncidence) : ℕ :=
  M.cAtomFinset.card

/-- Number of clusters in Definition 3.11. -/
def cSkeletonClusterNumber {M : RawIncidence}
    (hpath : M.LinePathWellFormed) : ℕ :=
  (M.cSkeletonClusterFinset hpath).card

/-- Exact finite-fiber count: the sum of cluster sizes is the number of
retained C-atoms. -/
theorem sum_cluster_card_eq_cSkeletonAtomNumber {M : RawIncidence}
    (hpath : M.LinePathWellFormed) :
    ∑ cluster ∈ M.cSkeletonClusterFinset hpath,
        (M.cSkeletonClusterCAtoms hpath cluster).card =
      M.cSkeletonAtomNumber := by
  classical
  have hcount := Finset.card_eq_sum_card_fiberwise
    (s := M.cAtomFinset)
    (t := M.cSkeletonClusterFinset hpath)
    (f := M.cSkeletonClusterOf hpath)
    (by
      intro atom _
      simp [cSkeletonClusterFinset])
  simpa [cSkeletonAtomNumber, cSkeletonClusterCAtoms] using hcount.symm

/-- A raw atom set consists only of C-atoms.  This is the atom-kind content
of paper Definition 3.12, usable for a derived cluster that is intentionally
not reconstructed as a second `RawIncidence`. -/
def IsCAtomSet (M : RawIncidence) (atoms : Finset M.Atom) : Prop :=
  ∀ atom ∈ atoms, M.atomKind atom = .C

/-- The raw-atom image of one cluster. -/
def cSkeletonClusterAtoms {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (cluster : M.CSkeletonCluster hpath) :
    Finset M.Atom :=
  (M.cSkeletonClusterCAtoms hpath cluster).image Subtype.val

@[simp]
theorem mem_cSkeletonClusterAtoms {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (cluster : M.CSkeletonCluster hpath)
    (atom : M.Atom) :
    atom ∈ M.cSkeletonClusterAtoms hpath cluster ↔
      ∃ hC : M.atomKind atom = .C,
        M.cSkeletonClusterOf hpath ⟨atom, hC⟩ = cluster := by
  classical
  simp [cSkeletonClusterAtoms]

/-- Paper Definition 3.12: every cluster contains only C-atoms, hence is a
C-molecule at the exact atom-kind level of this derived skeleton. -/
theorem cSkeletonCluster_isCMolecule {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (cluster : M.CSkeletonCluster hpath) :
    M.IsCAtomSet (M.cSkeletonClusterAtoms hpath cluster) := by
  intro atom hatom
  rcases (M.mem_cSkeletonClusterAtoms hpath cluster atom).mp hatom with
    ⟨hC, _⟩
  exact hC

/-! ## O-atoms joining clusters and the auxiliary multigraph -/

/-- One serial particle-line branch through an atom, identified by its line
identity.  The edge witnesses are existential so no local pairing is added
as user data. -/
def OLineBranch (M : RawIncidence) (atom : M.OAtom) (line : M.Line) : Prop :=
  ∃ lower upper : M.Edge,
    M.SerialAt atom.1 lower upper ∧ M.lineOfEdge lower = line

/-- On a certified particle-line path, the serial pair at a fixed atom and
line is unique.  This is the local fact that makes the two branches of an
O-atom intrinsic rather than chosen pairing data. -/
theorem serialAt_edges_eq_of_same_atom_line {M : RawIncidence}
    (hpath : M.LinePathWellFormed) {atom : M.Atom} {line : M.Line}
    {lower₁ upper₁ lower₂ upper₂ : M.Edge}
    (hline₁ : M.lineOfEdge lower₁ = line)
    (hline₂ : M.lineOfEdge lower₂ = line)
    (hserial₁ : M.SerialAt atom lower₁ upper₁)
    (hserial₂ : M.SerialAt atom lower₂ upper₂) :
    lower₁ = lower₂ ∧ upper₁ = upper₂ := by
  have hupper₁ : M.lineOfEdge upper₁ = line :=
    hserial₁.2.2.symm.trans hline₁
  have hupper₂ : M.lineOfEdge upper₂ = line :=
    hserial₂.2.2.symm.trans hline₂
  have hbottom :
      M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro hempty
    have hlowerMem : lower₁ ∈ M.edgesOfLine line :=
      (M.mem_edgesOfLine line lower₁).mpr hline₁
    rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty] at hlowerMem
    have hlowerEq : lower₁ = (hpath.lineEnds.bottomEndOf line).1 := by
      simpa using hlowerMem
    have hincidence : M.EdgeAtAtomOnSide atom .bottom
        (hpath.lineEnds.bottomEndOf line).1 := by
      simpa only [hlowerEq] using hserial₁.1
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hempty atom .bottom hincidence
  rcases hpath.exists_traversal_of_bottom_not_emptyEnd line hbottom with
    ⟨htop, start, walk, _, hnodupAtoms, hedges⟩
  have htransition₁ := hpath.mem_transitions_of_serialAt line hbottom htop walk
    hnodupAtoms hedges hline₁ hupper₁ hserial₁
  have htransition₂ := hpath.mem_transitions_of_serialAt line hbottom htop walk
    hnodupAtoms hedges hline₂ hupper₂ hserial₂
  exact walk.edges_eq_of_mem_transitions_of_same_atom
    hnodupAtoms htransition₁ htransition₂

/-- A maximal ov-segment is the segment preserved by a serial branch through
an O-atom. -/
def OLineBranchSegment (M : RawIncidence) (atom : M.OAtom)
    (line : M.Line) (segment : M.CSkeletonEdge) : Prop :=
  ∃ lower upper : M.Edge,
    M.SerialAt atom.1 lower upper ∧
      M.lineOfEdge lower = line ∧
      segment = M.maximalOvSegmentOf lower

/-- Exact membership description of a branch segment. -/
theorem oLineBranchSegment_iff (M : RawIncidence) (atom : M.OAtom)
    (line : M.Line) (segment : M.CSkeletonEdge) :
    M.OLineBranchSegment atom line segment ↔
      ∃ lower upper : M.Edge,
        M.SerialAt atom.1 lower upper ∧
          M.lineOfEdge lower = line ∧
          segment = M.maximalOvSegmentOf lower := by
  rfl

/-- The preserved maximal ov-segment of a fixed O-atom branch is unique. -/
theorem oLineBranchSegment_unique {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (atom : M.OAtom) (line : M.Line)
    {segment₁ segment₂ : M.CSkeletonEdge}
    (h₁ : M.OLineBranchSegment atom line segment₁)
    (h₂ : M.OLineBranchSegment atom line segment₂) :
    segment₁ = segment₂ := by
  rcases h₁ with ⟨lower₁, upper₁, hserial₁, hline₁, hsegment₁⟩
  rcases h₂ with ⟨lower₂, upper₂, hserial₂, hline₂, hsegment₂⟩
  have hedges := M.serialAt_edges_eq_of_same_atom_line hpath
    hline₁ hline₂ hserial₁ hserial₂
  calc
    segment₁ = M.maximalOvSegmentOf lower₁ := hsegment₁
    _ = M.maximalOvSegmentOf lower₂ := congrArg M.maximalOvSegmentOf hedges.1
    _ = segment₂ := hsegment₂.symm

/-- Either edge in the O-serial pair generates the same preserved maximal
ov-segment. -/
theorem maximalOvSegmentOf_eq_of_oLineBranch {M : RawIncidence}
    (atom : M.OAtom) {lower upper : M.Edge}
    (hserial : M.SerialAt atom.1 lower upper) :
    M.maximalOvSegmentOf lower = M.maximalOvSegmentOf upper := by
  apply Subtype.ext
  exact (M.maximalOvSegmentEdges_eq_iff lower upper).mpr
    (M.sameMaximalOvSegment_of_oSerialNext ⟨atom.1, atom.2, hserial⟩)

/-- A serial branch connects retained C-atoms in a specified cluster after
the O-atoms on that maximal segment are deleted. -/
def OLineBranchMeetsCluster {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (atom : M.OAtom) (line : M.Line)
    (cluster : M.CSkeletonCluster hpath) : Prop :=
  ∃ segment : M.CSkeletonEdge,
    M.OLineBranchSegment atom line segment ∧
      ∃ cAtom ∈ M.cSkeletonEndpoints hpath segment,
        M.cSkeletonClusterOf hpath cAtom = cluster

/-- Meeting a cluster certifies that the specified particle line is indeed a
serial branch through the O-atom. -/
theorem OLineBranchMeetsCluster.toOLineBranch {M : RawIncidence}
    {hpath : M.LinePathWellFormed} {atom : M.OAtom} {line : M.Line}
    {cluster : M.CSkeletonCluster hpath}
    (h : M.OLineBranchMeetsCluster hpath atom line cluster) :
    M.OLineBranch atom line := by
  rcases h with ⟨_, ⟨lower, upper, hserial, hline, _⟩, _⟩
  exact ⟨lower, upper, hserial, hline⟩

/-- A fixed serial branch meets at most one cluster.  Segment uniqueness and
the fact that all retained endpoints of one segment lie in one component are
both essential here. -/
theorem oLineBranchMeetsCluster_unique {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (atom : M.OAtom) (line : M.Line)
    {cluster₁ cluster₂ : M.CSkeletonCluster hpath}
    (h₁ : M.OLineBranchMeetsCluster hpath atom line cluster₁)
    (h₂ : M.OLineBranchMeetsCluster hpath atom line cluster₂) :
    cluster₁ = cluster₂ := by
  rcases h₁ with ⟨segment₁, hsegment₁, cAtom₁, hc₁, hcluster₁⟩
  rcases h₂ with ⟨segment₂, hsegment₂, cAtom₂, hc₂, hcluster₂⟩
  have hsegments : segment₁ = segment₂ :=
    M.oLineBranchSegment_unique hpath atom line hsegment₁ hsegment₂
  subst segment₂
  have hclusters := M.cSkeletonClusterOf_eq_of_mem_endpoints
    hpath segment₁ hc₁ hc₂
  exact hcluster₁.symm.trans (hclusters.trans hcluster₂)

/-- Definition 3.11: an O-atom joins two clusters when its two distinct
serial particle-line branches connect C-atoms in those clusters.  The final
clause says these are exactly the two branches at the atom; it is a property,
not extra pairing data.  The clusters may coincide, allowing graph loops. -/
def OAtomJoinsClusters {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (atom : M.OAtom)
    (cluster₁ cluster₂ : M.CSkeletonCluster hpath) : Prop :=
  ∃ line₁ line₂ : M.Line,
    line₁ ≠ line₂ ∧
      M.OLineBranchMeetsCluster hpath atom line₁ cluster₁ ∧
      M.OLineBranchMeetsCluster hpath atom line₂ cluster₂ ∧
      ∀ line : M.Line, M.OLineBranch atom line →
        line = line₁ ∨ line = line₂

/-- Joining is symmetric in the two cluster endpoints. -/
theorem oAtomJoinsClusters_symm {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (atom : M.OAtom)
    {cluster₁ cluster₂ : M.CSkeletonCluster hpath}
    (h : M.OAtomJoinsClusters hpath atom cluster₁ cluster₂) :
    M.OAtomJoinsClusters hpath atom cluster₂ cluster₁ := by
  rcases h with ⟨line₁, line₂, hne, h₁, h₂, hall⟩
  refine ⟨line₂, line₁, hne.symm, h₂, h₁, ?_⟩
  intro line hline
  rcases hall line hline with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- The unordered cluster pair joined by an O-atom is unique.  Exactness of
the two branch lists reduces two presentations to either the same ordering or
the swapped ordering, while each fixed branch meets a unique cluster. -/
theorem oAtomJoinsClusters_pair_unique {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (atom : M.OAtom)
    {cluster₁ cluster₂ cluster₃ cluster₄ : M.CSkeletonCluster hpath}
    (h₁₂ : M.OAtomJoinsClusters hpath atom cluster₁ cluster₂)
    (h₃₄ : M.OAtomJoinsClusters hpath atom cluster₃ cluster₄) :
    Sym2.mk cluster₁ cluster₂ = Sym2.mk cluster₃ cluster₄ := by
  rcases h₁₂ with ⟨line₁, line₂, hne₁₂, hbranch₁, hbranch₂, hall₁₂⟩
  rcases h₃₄ with ⟨line₃, line₄, hne₃₄, hbranch₃, hbranch₄, _⟩
  have hline₃ := hall₁₂ line₃ hbranch₃.toOLineBranch
  have hline₄ := hall₁₂ line₄ hbranch₄.toOLineBranch
  rcases hline₃ with h₃₁ | h₃₂
  · subst line₃
    rcases hline₄ with h₄₁ | h₄₂
    · exact False.elim (hne₃₄ h₄₁.symm)
    · subst line₄
      have hc₁₃ := M.oLineBranchMeetsCluster_unique hpath atom line₁
        hbranch₁ hbranch₃
      have hc₂₄ := M.oLineBranchMeetsCluster_unique hpath atom line₂
        hbranch₂ hbranch₄
      subst cluster₃
      subst cluster₄
      rfl
  · subst line₃
    rcases hline₄ with h₄₁ | h₄₂
    · subst line₄
      have hc₂₃ := M.oLineBranchMeetsCluster_unique hpath atom line₂
        hbranch₂ hbranch₃
      have hc₁₄ := M.oLineBranchMeetsCluster_unique hpath atom line₁
        hbranch₁ hbranch₄
      subst cluster₃
      subst cluster₄
      exact Sym2.eq_swap
    · exact False.elim (hne₃₄ h₄₂.symm)

/-- A deleted O-atom supplies an auxiliary graph edge exactly when it joins
some ordered pair of clusters. -/
def IsAuxiliaryClusterEdge {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (atom : M.OAtom) : Prop :=
  ∃ cluster₁ cluster₂ : M.CSkeletonCluster hpath,
    M.OAtomJoinsClusters hpath atom cluster₁ cluster₂

/-- The edge carrier of the auxiliary cluster multigraph.  The underlying
identity is literally the joining O-atom identity. -/
abbrev AuxiliaryClusterEdge {M : RawIncidence}
    (hpath : M.LinePathWellFormed) :=
  {atom : M.OAtom // M.IsAuxiliaryClusterEdge hpath atom}

/-- Forgetting the auxiliary edge certificate is injective, which expresses
that no second edge identity is introduced for one joining O-atom. -/
theorem auxiliaryClusterEdge_coe_injective {M : RawIncidence}
    (hpath : M.LinePathWellFormed) :
    Function.Injective
      (fun edge : M.AuxiliaryClusterEdge hpath => edge.1) :=
  Subtype.coe_injective

/-- Every auxiliary edge has a unique unordered endpoint pair. -/
theorem existsUnique_auxiliaryClusterEndpoints {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.AuxiliaryClusterEdge hpath) :
    ∃! endpoints : Sym2 (M.CSkeletonCluster hpath),
      ∃ cluster₁ cluster₂ : M.CSkeletonCluster hpath,
        M.OAtomJoinsClusters hpath edge.1 cluster₁ cluster₂ ∧
          endpoints = Sym2.mk cluster₁ cluster₂ := by
  rcases edge.2 with ⟨cluster₁, cluster₂, hjoins⟩
  refine ⟨Sym2.mk cluster₁ cluster₂,
    ⟨cluster₁, cluster₂, hjoins, rfl⟩, ?_⟩
  intro endpoints hendpoint
  rcases hendpoint with ⟨cluster₃, cluster₄, hjoins', rfl⟩
  exact M.oAtomJoinsClusters_pair_unique hpath edge.1 hjoins' hjoins

/-- The well-defined unordered endpoint pair of one auxiliary cluster edge. -/
noncomputable def auxiliaryClusterEndpoints {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.AuxiliaryClusterEdge hpath) :
    Sym2 (M.CSkeletonCluster hpath) :=
  Classical.choose (M.existsUnique_auxiliaryClusterEndpoints hpath edge)

/-- The selected endpoint pair has a joining presentation. -/
theorem auxiliaryClusterEndpoints_spec {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.AuxiliaryClusterEdge hpath) :
    ∃ cluster₁ cluster₂ : M.CSkeletonCluster hpath,
      M.OAtomJoinsClusters hpath edge.1 cluster₁ cluster₂ ∧
        M.auxiliaryClusterEndpoints hpath edge =
          Sym2.mk cluster₁ cluster₂ :=
  (Classical.choose_spec
    (M.existsUnique_auxiliaryClusterEndpoints hpath edge)).1

/-- Exact endpoint specification: an unordered pair is the auxiliary edge's
endpoint pair precisely when that O-atom joins the displayed clusters. -/
theorem auxiliaryClusterEndpoints_eq_iff {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (edge : M.AuxiliaryClusterEdge hpath)
    (cluster₁ cluster₂ : M.CSkeletonCluster hpath) :
    M.auxiliaryClusterEndpoints hpath edge = Sym2.mk cluster₁ cluster₂ ↔
      M.OAtomJoinsClusters hpath edge.1 cluster₁ cluster₂ := by
  rcases M.auxiliaryClusterEndpoints_spec hpath edge with
    ⟨cluster₃, cluster₄, hjoins₃₄, hendpoints⟩
  constructor
  · intro hpair
    have hpairs : Sym2.mk cluster₃ cluster₄ =
        Sym2.mk cluster₁ cluster₂ := hendpoints.symm.trans hpair
    rcases Sym2.eq_iff.mp hpairs with hsame | hswap
    · rcases hsame with ⟨rfl, rfl⟩
      exact hjoins₃₄
    · rcases hswap with ⟨rfl, rfl⟩
      exact M.oAtomJoinsClusters_symm hpath edge.1 hjoins₃₄
  · intro hjoins₁₂
    exact hendpoints.trans
      (M.oAtomJoinsClusters_pair_unique hpath edge.1
        hjoins₃₄ hjoins₁₂)

/-- The auxiliary cluster multigraph edge set.  Its elements are O-atom
identities themselves, so there is exactly one edge identity per joining
O-atom and parallel edges are retained. -/
def auxiliaryClusterEdgeFinset {M : RawIncidence}
    (hpath : M.LinePathWellFormed) : Finset M.OAtom := by
  classical
  exact Finset.univ.filter (M.IsAuxiliaryClusterEdge hpath)

@[simp]
theorem mem_auxiliaryClusterEdgeFinset {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (atom : M.OAtom) :
    atom ∈ M.auxiliaryClusterEdgeFinset hpath ↔
      ∃ cluster₁ cluster₂ : M.CSkeletonCluster hpath,
        M.OAtomJoinsClusters hpath atom cluster₁ cluster₂ := by
  simp [auxiliaryClusterEdgeFinset, IsAuxiliaryClusterEdge]

/-- The finite auxiliary edge carrier is derived from the filtered set of
joining O-atom identities. -/
noncomputable instance auxiliaryClusterEdgeFintype {M : RawIncidence}
    (hpath : M.LinePathWellFormed) :
    Fintype (M.AuxiliaryClusterEdge hpath) := by
  classical
  apply Fintype.subtype (M.auxiliaryClusterEdgeFinset hpath)
  intro atom
  exact M.mem_auxiliaryClusterEdgeFinset hpath atom

/-- Auxiliary edges between a specified pair of clusters.  Filtering O-atom
identities, rather than endpoint pairs, preserves parallel multiplicity. -/
def auxiliaryClusterEdgesBetween {M : RawIncidence}
    (hpath : M.LinePathWellFormed)
    (cluster₁ cluster₂ : M.CSkeletonCluster hpath) :
    Finset M.OAtom := by
  classical
  exact (M.auxiliaryClusterEdgeFinset hpath).filter fun atom =>
    M.OAtomJoinsClusters hpath atom cluster₁ cluster₂

@[simp]
theorem mem_auxiliaryClusterEdgesBetween {M : RawIncidence}
    (hpath : M.LinePathWellFormed)
    (cluster₁ cluster₂ : M.CSkeletonCluster hpath) (atom : M.OAtom) :
    atom ∈ M.auxiliaryClusterEdgesBetween hpath cluster₁ cluster₂ ↔
      M.OAtomJoinsClusters hpath atom cluster₁ cluster₂ := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    exact ⟨(M.mem_auxiliaryClusterEdgeFinset hpath atom).mpr
      ⟨cluster₁, cluster₂, h⟩, h⟩

/-- Reversing the endpoints does not change the finite set of auxiliary
edge identities. -/
theorem auxiliaryClusterEdgesBetween_comm {M : RawIncidence}
    (hpath : M.LinePathWellFormed)
    (cluster₁ cluster₂ : M.CSkeletonCluster hpath) :
    M.auxiliaryClusterEdgesBetween hpath cluster₁ cluster₂ =
      M.auxiliaryClusterEdgesBetween hpath cluster₂ cluster₁ := by
  ext atom
  simp only [M.mem_auxiliaryClusterEdgesBetween]
  constructor
  · exact M.oAtomJoinsClusters_symm hpath atom
  · exact M.oAtomJoinsClusters_symm hpath atom

/-- Number of auxiliary cluster-graph edges, with parallel joining O-atoms
counted separately. -/
def auxiliaryClusterEdgeNumber {M : RawIncidence}
    (hpath : M.LinePathWellFormed) : ℕ :=
  (M.auxiliaryClusterEdgeFinset hpath).card

/-- The auxiliary edge carrier and the filtered set of joining O-atoms have
the same cardinality. -/
theorem card_auxiliaryClusterEdge_eq_edgeNumber {M : RawIncidence}
    (hpath : M.LinePathWellFormed) :
    Fintype.card (M.AuxiliaryClusterEdge hpath) =
      M.auxiliaryClusterEdgeNumber hpath := by
  classical
  let edgeEquiv : M.AuxiliaryClusterEdge hpath ≃
      ↑(M.auxiliaryClusterEdgeFinset hpath) :=
    { toFun := fun edge => ⟨edge.1,
        (M.mem_auxiliaryClusterEdgeFinset hpath edge.1).mpr edge.2⟩
      invFun := fun atom => ⟨atom.1,
        (M.mem_auxiliaryClusterEdgeFinset hpath atom.1).mp atom.2⟩
      left_inv := by intro edge; cases edge; rfl
      right_inv := by intro atom; cases atom; rfl }
  calc
    Fintype.card (M.AuxiliaryClusterEdge hpath) =
        Fintype.card ↑(M.auxiliaryClusterEdgeFinset hpath) :=
      Fintype.card_congr edgeEquiv
    _ = (M.auxiliaryClusterEdgeFinset hpath).card :=
      Fintype.card_coe _
    _ = M.auxiliaryClusterEdgeNumber hpath := rfl

/-- If the original molecule has only C-atoms, the auxiliary graph has no
edges because there is no O-atom identity to contribute one. -/
theorem auxiliaryClusterEdgeFinset_eq_empty_of_isCMolecule
    (M : RawIncidence) (hC : M.IsCMolecule)
    (hpath : M.LinePathWellFormed) :
    M.auxiliaryClusterEdgeFinset hpath = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨atom, _⟩
  have hkind := hC atom.1
  simp [atom.2] at hkind

/-- If every original atom is an O-atom, then no retained C-atom and hence no
cluster exists.  This covers the empty/all-O boundary case explicitly. -/
theorem cSkeletonClusterNumber_eq_zero_of_all_O {M : RawIncidence}
    (hpath : M.LinePathWellFormed)
    (hO : ∀ atom : M.Atom, M.atomKind atom = .O) :
    M.cSkeletonClusterNumber hpath = 0 := by
  classical
  rw [cSkeletonClusterNumber]
  apply Finset.card_eq_zero.mpr
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨cluster, _⟩
  refine Quotient.inductionOn cluster ?_
  intro atom
  have hkind := atom.2
  rw [hO atom.1] at hkind
  simp at hkind

/-- In the all-O case the auxiliary cluster graph is empty as well: a joining
edge would have to name clusters, but there are none. -/
theorem auxiliaryClusterEdgeFinset_eq_empty_of_all_O {M : RawIncidence}
    (hpath : M.LinePathWellFormed)
    (hO : ∀ atom : M.Atom, M.atomKind atom = .O) :
    M.auxiliaryClusterEdgeFinset hpath = ∅ := by
  classical
  have hclusters := M.cSkeletonClusterNumber_eq_zero_of_all_O hpath hO
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨atom, hmem⟩
  rcases (M.mem_auxiliaryClusterEdgeFinset hpath atom).mp hmem with
    ⟨cluster, _, _⟩
  have hclusterMem : cluster ∈ M.cSkeletonClusterFinset hpath := by
    simp [cSkeletonClusterFinset]
  have : (M.cSkeletonClusterFinset hpath).card ≠ 0 :=
    Finset.card_ne_zero.mpr ⟨cluster, hclusterMem⟩
  exact this hclusters

end

end RawIncidence

end Boltzmann.Molecule
