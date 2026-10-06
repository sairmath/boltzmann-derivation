module

public import Boltzmann.Molecule.Connections
public import Boltzmann.Molecule.Cutting.RefinedLayers
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# Section 11 support: Definition 11.1, Lemma 11.6, Proposition 11.24

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma).

This file carries the part of Section 11 (the toy model section) that
Sections 12--13 actually reuse: the two-layer model of Definition 11.1, the
forest separation lemma (Lemma 11.6) that every greedy step in `M_D` relies
on, and the layer-selection statement of Definition 11.23 and Proposition
11.24 that reduces the multi-layer case to the two-layer case.

## Section 11.1, printed page 99, verbatim

> "Throughout this section, we will make the following two simplifications
> (and more later):
>  (1) `M` has no O-atoms, all `{33}` molecules are good, and `H0 = 0` (see
>      Proposition 10.4 (6));
>  (2) Each layer `M_l'` of `M` is a forest."

> "Definition 11.1.  We say `M` is a 2-layer model, if it satisfies (1)-(2),
> and that
>  (3) `M` can be written as `M = M_U u M_D`, such that no atom in `M_D` is
>      parent of an atom in `M_U`;
>  (4) Each of `M_U` and `M_D` is a tree, has no fixed end, and the number of
>      bonds connecting `M_U` and `M_D` is at least `rho`.
> Note that in practice, the `rho` in (4) may be replaced by some different
> quantity, but they will always be comparable, so this will not affect the
> proof."

The classification paragraph that follows Definition 11.1, printed page 100,
verbatim:

> "For convenience, in this section we will refer to the atoms in `M_U` that
> are adjacent to two atoms in `M_D` as 2-connections, and denote their number
> by `#2conn`.  We also define the set of atoms in `M_U` that are adjacent to
> at least one atom in `M_D` by `X` (note that `|X| >~ rho`), and define the
> number of connected components of `X` (with `X` viewed by itself, without
> passing through atoms in `M_U \ X`) by `#comp(X)`."

## Lemma 11.6, printed page 103, verbatim

> "Lemma 11.6.  Suppose `M` is a forest and we cut a connected subset
> `S subset M` as free (for example, when `S` contains a single atom, or 2
> atoms connected by a bond, or 3 atoms connected by 2 bonds, etc.).  Then,
> for each atom `q in M \ S` that is connected to an atom in `S` by a
> (pre-cutting) bond `e`, the post-cutting molecule `M_D \ S` has exactly one
> component `X_q ni q`, which is in bijection with `q` (and `q` is the unique
> atom in `X_q` that is adjacent to `S` pre-cutting, via the bond `e`).  When
> viewed in `X_q`, the bond `e` is viewed as a free end at `q` before cutting,
> and is turned into a fixed end after cutting."

Its proof, printed page 104, verbatim:

> "Proof.  This follows from the property of forests.  In fact, any `q1` and
> `q2` (with corresponding bonds `e1` and `e2`) must belong to different
> components of `M_D` after cutting `S`; if not, then (pre-cutting) they can
> be connected by a path involving atoms in `M_D \ S`, but they can also be
> connected by a path with all intermediate atoms being in `S` (using the
> bonds `e1` and `e2` and the connectivity of `S` by itself), which produces a
> cycle and contradicts the forest assumption.  Thus, for each `q` we get a
> unique post-cutting component `X_q`, such that `e` is the only pre-cutting
> bond between `X_q` and `S`.  Clearly, when viewed in `X_q`, the effect of
> cutting `S` as free is equivalent to turning one and only one free end at
> `q` (the one corresponding to `e`) into a fixed end."

## Definition 11.23 and Proposition 11.24, printed page 121

Quoted verbatim in the docstrings of `Definition1123LayerSelection` and
`Prop1124Conclusion` below.

## What is NOT formalized here

Recorded in full in the docstrings of the individual declarations, and
summarized here: the toy models I, I plus, II and III of Definitions 11.2,
11.9, 11.15 and 11.19 and their algorithms, Proposition 11.7, Lemma 11.8, the
UP algorithm of Definition 11.10 and Proposition 11.12 (all of which are
reworked in Sections 12--13 and belong to those files), the existence of the
layer indices in Definition 11.23 (1)--(2), which is an asymptotic selection
statement about the sequences `s_l'` and `v*_l''` rather than a combinatorial
one, and the three quantitative clauses of Proposition 11.24 (that `M_U` is a
forest, that it has few components, and that at least `rho''` bonds between
`M_U` and `M_D` are each joined to another one of them inside `M_D`), whose
printed proofs use Proposition 10.4 (5), (7) and (9), which this development
does not carry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Trees, fixed ends and crossing bonds -/

/-- Definition 11.1 (4)'s "tree": a connected forest.

A forest is `IsForestIn`, i.e. circuit rank zero in the sense of Definition
3.13; connectedness of a nonempty atom set is the statement that the induced
bond graph has exactly one component. -/
def toyIsTreeIn (M : RawIncidence) (hbond : M.BondOrientationWellFormed)
    (A : Finset M.Atom) : Prop :=
  M.IsForestIn hbond A ∧ M.bondComponentNumber A = 1

/-- A tree is a forest. -/
theorem toyIsForestIn_of_toyIsTreeIn {hbond : M.BondOrientationWellFormed}
    {A : Finset M.Atom} (h : M.toyIsTreeIn hbond A) : M.IsForestIn hbond A :=
  h.1

/-- Definition 11.1 (4)'s "has no fixed end", localized at an atom set. -/
def toyNoFixedEndIn (M : RawIncidence) (A : Finset M.Atom) : Prop :=
  ∀ a ∈ A, M.fixedEdgesAtAtom a = ∅

/-- A molecule with no fixed end at all has no fixed end on any subset. -/
theorem toyNoFixedEndIn_of_isFull (M : RawIncidence) (hfull : M.IsFull)
    (A : Finset M.Atom) : M.toyNoFixedEndIn A := by
  classical
  intro a _
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e hmem
  have hfixed := (M.mem_fixedEdgesAtAtom a e).mp hmem
  have hmem' : e ∈ M.fixedEndEdges := (M.mem_fixedEndEdges e).mpr hfixed.2
  rw [hfull] at hmem'
  exact Finset.notMem_empty e hmem'

/-- Definition 11.1 (4)'s "bonds connecting `M_U` and `M_D`": the bond
identities with one endpoint in each of the two atom sets. -/
noncomputable def toyCrossingBonds (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (U D : Finset M.Atom) :
    Finset M.BondEdge := by
  classical
  exact Finset.univ.filter fun bond =>
    (hbond.parentAtom bond ∈ U ∧ hbond.childAtom bond ∈ D) ∨
      (hbond.parentAtom bond ∈ D ∧ hbond.childAtom bond ∈ U)

@[simp] theorem toy_mem_toyCrossingBonds (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (U D : Finset M.Atom)
    (bond : M.BondEdge) :
    bond ∈ M.toyCrossingBonds hbond U D ↔
      (hbond.parentAtom bond ∈ U ∧ hbond.childAtom bond ∈ D) ∨
        (hbond.parentAtom bond ∈ D ∧ hbond.childAtom bond ∈ U) := by
  classical
  simp [toyCrossingBonds]

/-- The crossing bonds do not depend on which side is named first. -/
theorem toy_toyCrossingBonds_comm (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (U D : Finset M.Atom) :
    M.toyCrossingBonds hbond U D = M.toyCrossingBonds hbond D U := by
  classical
  ext bond
  simp only [toy_mem_toyCrossingBonds]
  exact or_comm

/-- Section 11.1's set `X`: the atoms of `M_U` adjacent to at least one atom
of `M_D`. -/
noncomputable def toyXSet (M : RawIncidence) (U D : Finset M.Atom) :
    Finset M.Atom := by
  classical
  exact U.filter fun a => ∃ b ∈ D, M.BondAdjacent a b

@[simp] theorem toy_mem_toyXSet (M : RawIncidence) (U D : Finset M.Atom)
    (a : M.Atom) :
    a ∈ M.toyXSet U D ↔ a ∈ U ∧ ∃ b ∈ D, M.BondAdjacent a b := by
  classical
  simp [toyXSet]

/-- Section 11.1's 2-connections: the atoms of `M_U` that are adjacent to two
distinct atoms of `M_D`.

The printed text says "adjacent to two atoms in `M_D` by two bonds"; the two
bonds are then distinct because they have distinct lower endpoints. -/
noncomputable def toyTwoConnectionAtoms (M : RawIncidence)
    (U D : Finset M.Atom) : Finset M.Atom := by
  classical
  exact U.filter fun a =>
    ∃ b ∈ D, ∃ c ∈ D, b ≠ c ∧ M.BondAdjacent a b ∧ M.BondAdjacent a c

@[simp] theorem toy_mem_toyTwoConnectionAtoms (M : RawIncidence)
    (U D : Finset M.Atom) (a : M.Atom) :
    a ∈ M.toyTwoConnectionAtoms U D ↔
      a ∈ U ∧ ∃ b ∈ D, ∃ c ∈ D, b ≠ c ∧
        M.BondAdjacent a b ∧ M.BondAdjacent a c := by
  classical
  simp [toyTwoConnectionAtoms]

/-- Every 2-connection belongs to `X`. -/
theorem toy_toyTwoConnectionAtoms_subset (M : RawIncidence)
    (U D : Finset M.Atom) : M.toyTwoConnectionAtoms U D ⊆ M.toyXSet U D := by
  classical
  intro a ha
  rw [toy_mem_toyTwoConnectionAtoms] at ha
  obtain ⟨hU, b, hb, _, _, _, hadj, _⟩ := ha
  exact (M.toy_mem_toyXSet U D a).mpr ⟨hU, b, hb, hadj⟩

/-- Section 11.1's `#comp(X)`, taken with `X` viewed by itself. -/
noncomputable def toyComponentNumberOfX (M : RawIncidence)
    (U D : Finset M.Atom) : ℕ :=
  M.bondComponentNumber (M.toyXSet U D)

/-! ## Definition 11.1: the 2-layer model -/

/-- Simplification (1)'s clause "all `{33}` molecules are good", read through
Definition 8.11 (4) and Definition 9.4 (3). -/
def toyAllThirtyThreeGood (M : RawIncidence) {d : ℕ}
    (D : M.SplittingData d) : Prop :=
  ∀ S A : Finset M.Atom, M.PieceIsThirtyThree S A → M.IsGoodPiece S A D

/-- **Definition 11.1**, printed page 99, together with the simplifications
(1)-(2) of Section 11.1 that it refers to.

> "Definition 11.1.  We say `M` is a 2-layer model, if it satisfies (1)-(2),
> and that
>  (3) `M` can be written as `M = M_U u M_D`, such that no atom in `M_D` is
>      parent of an atom in `M_U`;
>  (4) Each of `M_U` and `M_D` is a tree, has no fixed end, and the number of
>      bonds connecting `M_U` and `M_D` is at least `rho`."

Two readings are recorded here.  First, `H0 = 0` is the statement that there
are no initial (time `t = 0`) cumulants, i.e. no initial links at all; the
carrier of initial links in this development is `M.Link`, so the clause is
`M.linkCount = 0`.  Second, the printed union `M = M_U u M_D` is a
decomposition: the whole point of the classification that follows is to count
atoms of `M_U` adjacent to atoms of `M_D`, so the two parts are disjoint. -/
structure Definition111TwoLayerModel (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M) {d : ℕ}
    (D : M.SplittingData d) (rho : ℕ) where
  /-- The upper part `M_U` of Definition 11.1 (3). -/
  up : Finset M.Atom
  /-- The lower part `M_D` of Definition 11.1 (3). -/
  down : Finset M.Atom
  /-- Simplification (1): `M` has no O-atoms. -/
  noOverlapAtoms : M.overlapAtoms = ∅
  /-- Simplification (1): all `{33}` molecules are good. -/
  allThirtyThreeGood : M.toyAllThirtyThreeGood D
  /-- Simplification (1): `H0 = 0`, i.e. there are no initial links. -/
  noInitialLinks : M.linkCount = 0
  /-- Simplification (2): each layer of `M` is a forest. -/
  layersAreForests : ∀ layer : AtomLayer data.bounds,
    M.IsForestIn hbond (data.atomsAt layer)
  /-- Definition 11.1 (3): `M = M_U u M_D`. -/
  union_eq : up ∪ down = M.atomFinset
  /-- Definition 11.1 (3): the union is a decomposition. -/
  disjoint_up_down : Disjoint up down
  /-- Definition 11.1 (3): no atom in `M_D` is parent of an atom in `M_U`. -/
  no_down_parent_of_up : ∀ b ∈ down, ∀ a ∈ up, ¬ M.Parent b a
  /-- Definition 11.1 (4): `M_U` is a tree. -/
  up_isTree : M.toyIsTreeIn hbond up
  /-- Definition 11.1 (4): `M_D` is a tree. -/
  down_isTree : M.toyIsTreeIn hbond down
  /-- Definition 11.1 (4): `M_U` has no fixed end. -/
  up_noFixedEnd : M.toyNoFixedEndIn up
  /-- Definition 11.1 (4): `M_D` has no fixed end. -/
  down_noFixedEnd : M.toyNoFixedEndIn down
  /-- Definition 11.1 (4): at least `rho` bonds connect `M_U` and `M_D`. -/
  rho_le_crossing : rho ≤ (M.toyCrossingBonds hbond up down).card

namespace Definition111TwoLayerModel

variable {hbond : M.BondOrientationWellFormed} {data : LayerData M} {d : ℕ}
  {D : M.SplittingData d} {rho : ℕ}

/-- Every atom of the molecule lies in `M_U` or in `M_D`. -/
theorem mem_up_or_down (T : M.Definition111TwoLayerModel hbond data D rho)
    (a : M.Atom) : a ∈ T.up ∨ a ∈ T.down := by
  have hmem : a ∈ T.up ∪ T.down := by
    rw [T.union_eq]
    exact M.mem_atomFinset a
  exact Finset.mem_union.mp hmem

/-- No atom lies in both parts. -/
theorem not_mem_down_of_mem_up
    (T : M.Definition111TwoLayerModel hbond data D rho) {a : M.Atom}
    (ha : a ∈ T.up) : a ∉ T.down :=
  Finset.disjoint_left.mp T.disjoint_up_down ha

/-- `M_D` is the exact complement of `M_U`. -/
theorem down_eq_compl (T : M.Definition111TwoLayerModel hbond data D rho) :
    T.down = M.atomFinset \ T.up := by
  classical
  ext a
  constructor
  · intro ha
    refine Finset.mem_sdiff.mpr ⟨M.mem_atomFinset a, ?_⟩
    exact fun hup => T.not_mem_down_of_mem_up hup ha
  · intro ha
    rcases T.mem_up_or_down a with hup | hdown
    · exact absurd hup (Finset.mem_sdiff.mp ha).2
    · exact hdown

/-- Definition 11.1 (4) makes `M_U` a forest. -/
theorem up_isForest (T : M.Definition111TwoLayerModel hbond data D rho) :
    M.IsForestIn hbond T.up :=
  T.up_isTree.1

/-- Definition 11.1 (4) makes `M_D` a forest. -/
theorem down_isForest (T : M.Definition111TwoLayerModel hbond data D rho) :
    M.IsForestIn hbond T.down :=
  T.down_isTree.1

/-- Simplification (1) makes every atom a C-atom. -/
theorem atomKind_eq_c (T : M.Definition111TwoLayerModel hbond data D rho)
    (a : M.Atom) : M.atomKind a = .C := by
  cases hkind : M.atomKind a with
  | C => rfl
  | O =>
      exfalso
      have hmem : a ∈ M.overlapAtoms := (M.mem_overlapAtoms a).mpr hkind
      rw [T.noOverlapAtoms] at hmem
      exact Finset.notMem_empty a hmem

/-- Definition 11.1 (4) gives at least `rho` crossing bonds, in either
printed order of the two parts. -/
theorem rho_le_crossing_symm
    (T : M.Definition111TwoLayerModel hbond data D rho) :
    rho ≤ (M.toyCrossingBonds hbond T.down T.up).card := by
  rw [← M.toy_toyCrossingBonds_comm hbond T.up T.down]
  exact T.rho_le_crossing

end Definition111TwoLayerModel


/-! ## The induced bond multigraph of a selected atom set -/

open Boltzmann.Combinatorics

/-- The bond multigraph induced by a selected atom set: the vertices are the
selected atoms and the edges are the literal bond identities with both
endpoints selected, so parallel bonds are not collapsed. -/
noncomputable def toyBondGraph (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    FiniteUndirectedMultigraph (M.AtomIn A) (M.BondIn hbond A) where
  endpoints bond :=
    Sym2.mk
      ⟨hbond.parentAtom bond.1,
        ((M.mem_bondsWithin hbond A bond.1).mp bond.2).1⟩
      ⟨hbond.childAtom bond.1,
        ((M.mem_bondsWithin hbond A bond.1).mp bond.2).2⟩

/-- An edge of the induced bond multigraph connects exactly the endpoint pair
recorded by Definition 3.13. -/
theorem toy_toyBondGraph_connects_iff (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (bond : M.BondIn hbond A) (a b : M.AtomIn A) :
    (M.toyBondGraph hbond A).Connects bond a b ↔
      M.BondConnectsWithin hbond A bond a b := by
  obtain ⟨hp, hc⟩ := (M.mem_bondsWithin hbond A bond.1).mp bond.2
  constructor
  · intro h
    have h' : (Sym2.mk (⟨hbond.parentAtom bond.1, hp⟩ : M.AtomIn A)
        ⟨hbond.childAtom bond.1, hc⟩) = Sym2.mk a b := h
    rcases Sym2.eq_iff.mp h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
    · exact Or.inr ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
  · intro h
    show (Sym2.mk (⟨hbond.parentAtom bond.1, hp⟩ : M.AtomIn A)
        ⟨hbond.childAtom bond.1, hc⟩) = Sym2.mk a b
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h₁, Subtype.ext h₂⟩)

/-- Adjacency in the induced bond multigraph is Definition 3.13's induced
bond adjacency. -/
theorem toy_toyBondGraph_adjacent_iff (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (a b : M.AtomIn A) :
    (M.toyBondGraph hbond A).Adjacent a b ↔ M.BondAdjacent a.1 b.1 := by
  rw [M.bondAdjacent_iff_exists_bondIn_connects hbond A a b]
  constructor
  · rintro ⟨bond, h⟩
    exact ⟨bond, (M.toy_toyBondGraph_connects_iff hbond A bond a b).mp h⟩
  · rintro ⟨bond, h⟩
    exact ⟨bond, (M.toy_toyBondGraph_connects_iff hbond A bond a b).mpr h⟩

/-- Connectivity in the induced bond multigraph is Definition 3.13's induced
bond connectivity. -/
theorem toy_toyBondGraph_sameComponent_iff (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (a b : M.AtomIn A) :
    (M.toyBondGraph hbond A).SameComponent a b ↔
      M.SameBondComponentWithin A a b := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
        exact Relation.EqvGen.rel _ _
          ((M.toy_toyBondGraph_adjacent_iff hbond A x y).mp hxy)
    | refl x => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel x y hxy =>
        exact Relation.EqvGen.rel _ _
          ((M.toy_toyBondGraph_adjacent_iff hbond A x y).mpr hxy)
    | refl x => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The induced bond multigraph has Definition 3.13's component count. -/
theorem toy_toyBondGraph_card_component (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    Fintype.card (M.toyBondGraph hbond A).Component =
      M.bondComponentNumber A := by
  classical
  have hequiv : (M.toyBondGraph hbond A).Component ≃ M.BondComponent A :=
    Quotient.congrRight fun x y =>
      M.toy_toyBondGraph_sameComponent_iff hbond A x y
  have hcard := Fintype.card_congr hequiv
  unfold bondComponentNumber
  exact hcard

/-- The circuit rank of the induced bond multigraph is Definition 3.13's
recollision number. -/
theorem toy_toyBondGraph_circuitRank_eq (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    (M.toyBondGraph hbond A).circuitRank = M.recollisionNumber hbond A := by
  classical
  unfold FiniteUndirectedMultigraph.circuitRank recollisionNumber
  rw [M.card_bondIn hbond A, M.card_atomIn A,
    M.toy_toyBondGraph_card_component hbond A]

/-! ## Connectivity that avoids one bond identity -/

/-- Induced bond adjacency realized by some bond identity other than the
excluded one. -/
def ToyAdjacentAvoiding (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (excluded : M.BondEdge) (a b : M.AtomIn A) : Prop :=
  ∃ bond : M.BondIn hbond A, bond.1 ≠ excluded ∧
    M.BondConnectsWithin hbond A bond a b

/-- Induced bond connectivity that never uses the excluded bond identity. -/
def ToyConnectedAvoiding (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (excluded : M.BondEdge) (a b : M.AtomIn A) : Prop :=
  Relation.EqvGen (M.ToyAdjacentAvoiding hbond A excluded) a b

/-- Connectivity inside a subset that misses an endpoint of the excluded bond
is connectivity of the ambient set avoiding that bond. -/
theorem toy_connectedAvoiding_of_sameBondComponentWithin (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A C : Finset M.Atom}
    (hsub : C ⊆ A) {excluded : M.BondEdge}
    (hexcl : hbond.parentAtom excluded ∉ C ∨ hbond.childAtom excluded ∉ C)
    {x y : M.AtomIn C} (h : M.SameBondComponentWithin C x y) :
    M.ToyConnectedAvoiding hbond A excluded
      ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ := by
  induction h with
  | rel u v huv =>
      obtain ⟨bond, hconn⟩ :=
        (M.bondAdjacent_iff_exists_bondIn_connects hbond C u v).mp huv
      obtain ⟨hp, hc⟩ := (M.mem_bondsWithin hbond C bond.1).mp bond.2
      have hmemA : bond.1 ∈ M.bondsWithin hbond A :=
        (M.mem_bondsWithin hbond A bond.1).mpr ⟨hsub hp, hsub hc⟩
      refine Relation.EqvGen.rel _ _ ⟨⟨bond.1, hmemA⟩, ?_, ?_⟩
      · intro hEq
        rcases hexcl with hexcl | hexcl
        · exact hexcl (hEq ▸ hp)
        · exact hexcl (hEq ▸ hc)
      · rcases hconn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁, h₂⟩
        · exact Or.inr ⟨h₁, h₂⟩
  | refl u => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **Deleting one connectivity-redundant edge.**  If every connection of a
finite multigraph survives the deletion of one edge identity, then the graph
has positive circuit rank.  The hypothesis `hcard` says that exactly one edge
identity has been dropped. -/
theorem toy_one_le_circuitRank_of_redundant_edge {V : Type*} {E : Type*}
    [Fintype V] [Fintype E] (G : FiniteUndirectedMultigraph V E)
    (kept : Finset E) (hcard : kept.card + 1 = Fintype.card E)
    (hsame : ∀ x y : V, G.SameComponent x y →
      (G.edgeSubgraph kept).SameComponent x y) :
    1 ≤ G.circuitRank := by
  have hcomponent : Fintype.card (G.edgeSubgraph kept).Component =
      Fintype.card G.Component :=
    Fintype.card_congr (Quotient.congrRight fun x y =>
      ⟨fun h => G.sameComponent_of_edgeSubgraph kept h, hsame x y⟩)
  have hedge : Fintype.card {edge : E // edge ∈ kept} = kept.card :=
    Fintype.card_coe kept
  have hnonneg := (G.edgeSubgraph kept).circuitRank_nonneg
  unfold FiniteUndirectedMultigraph.circuitRank at hnonneg ⊢
  rw [hedge, hcomponent] at hnonneg
  have hcardInt : (kept.card : ℤ) + 1 = (Fintype.card E : ℤ) := by
    exact_mod_cast hcard
  omega

/-- **The cycle criterion behind Lemma 11.6.**  If a bond of `A` still joins
its two endpoints after that bond identity itself is forbidden, then `A` has
positive recollision number, that is, `A` is not a forest. -/
theorem toy_one_le_recollisionNumber_of_redundant_bond (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (bond : M.BondIn hbond A) {a b : M.AtomIn A}
    (hconnects : M.BondConnectsWithin hbond A bond a b)
    (havoid : M.ToyConnectedAvoiding hbond A bond.1 a b) :
    1 ≤ M.recollisionNumber hbond A := by
  classical
  have hkeptMem : ∀ e : M.BondIn hbond A, e.1 ≠ bond.1 →
      e ∈ Finset.univ.erase bond := by
    intro e hne
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ e⟩
    intro hEq
    exact hne (congrArg Subtype.val hEq)
  have hsurvive : ∀ x y : M.AtomIn A,
      M.ToyConnectedAvoiding hbond A bond.1 x y →
      ((M.toyBondGraph hbond A).edgeSubgraph
        (Finset.univ.erase bond)).SameComponent x y := by
    intro x y h
    induction h with
    | rel u v huv =>
        obtain ⟨e, hne, hconn⟩ := huv
        refine Relation.EqvGen.rel _ _ ⟨⟨e, hkeptMem e hne⟩, ?_⟩
        exact (M.toy_toyBondGraph_connects_iff hbond A e u v).mpr hconn
    | refl u => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hkey : ∀ x y : M.AtomIn A,
      (M.toyBondGraph hbond A).SameComponent x y →
      ((M.toyBondGraph hbond A).edgeSubgraph
        (Finset.univ.erase bond)).SameComponent x y := by
    intro x y h
    induction h with
    | rel u v huv =>
        obtain ⟨e, hconn⟩ := huv
        by_cases hne : e.1 = bond.1
        · have hEq : e = bond := Subtype.ext hne
          have huv' : M.BondConnectsWithin hbond A bond u v := by
            rw [hEq] at hconn
            exact (M.toy_toyBondGraph_connects_iff hbond A bond u v).mp hconn
          rcases huv'.order_eq_or_swap hconnects with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · rw [h₁, h₂]
            exact hsurvive a b havoid
          · rw [h₁, h₂]
            exact Relation.EqvGen.symm _ _ (hsurvive a b havoid)
        · exact Relation.EqvGen.rel _ _ ⟨⟨e, hkeptMem e hne⟩, hconn⟩
    | refl u => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hkeptCard : (Finset.univ.erase bond).card + 1 =
      Fintype.card (M.BondIn hbond A) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ bond), Finset.card_univ]
    have hpos : 0 < Fintype.card (M.BondIn hbond A) :=
      Fintype.card_pos_iff.mpr ⟨bond⟩
    omega
  have hrank := toy_one_le_circuitRank_of_redundant_edge
    (M.toyBondGraph hbond A) (Finset.univ.erase bond) hkeptCard hkey
  rw [M.toy_toyBondGraph_circuitRank_eq hbond A] at hrank
  exact hrank


/-! ## Lemma 11.6 -/

/-- Lemma 11.6's "connected subset": every two of its atoms are joined by
bonds internal to it. -/
def ToyIsConnectedIn (M : RawIncidence) (S : Finset M.Atom) : Prop :=
  ∀ x y : M.AtomIn S, M.SameBondComponentWithin S x y

/-- Lemma 11.6's hypothesis on `q` and `e`: "`q` is connected to an atom in
`S` by a (pre-cutting) bond `e`". -/
def Lemma116IsCrossingBond (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (S : Finset M.Atom)
    (q : M.Atom) (e : M.BondEdge) : Prop :=
  (hbond.parentAtom e = q ∧ hbond.childAtom e ∈ S) ∨
    (hbond.childAtom e = q ∧ hbond.parentAtom e ∈ S)

/-- The named endpoint of a crossing bond, presented as an oriented bond of
the ambient atom set. -/
theorem lemma116_exists_endpoint (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A S : Finset M.Atom}
    (hsub : S ⊆ A) {q : M.Atom} (hq : q ∈ A) {e : M.BondEdge}
    (hcross : M.Lemma116IsCrossingBond hbond S q e) :
    ∃ (s : M.Atom) (hs : s ∈ S) (hmem : e ∈ M.bondsWithin hbond A),
      M.BondConnectsWithin hbond A ⟨e, hmem⟩ ⟨q, hq⟩ ⟨s, hsub hs⟩ := by
  rcases hcross with ⟨hpar, hchild⟩ | ⟨hchild, hpar⟩
  · refine ⟨hbond.childAtom e, hchild, ?_, ?_⟩
    · refine (M.mem_bondsWithin hbond A e).mpr ⟨?_, hsub hchild⟩
      rw [hpar]
      exact hq
    · exact Or.inl ⟨hpar, rfl⟩
  · refine ⟨hbond.parentAtom e, hpar, ?_, ?_⟩
    · refine (M.mem_bondsWithin hbond A e).mpr ⟨hsub hpar, ?_⟩
      rw [hchild]
      exact hq
    · exact Or.inr ⟨rfl, hchild⟩

/-- **The forest obstruction of Lemma 11.6.**  In a forest `A`, a crossing
bond `e` at `q` cannot be bypassed: there is no second crossing bond `e'`, at
an atom `q'` of `A \ S` joined to `q` inside `A \ S`.

This is the printed argument "they can be connected by a path involving atoms
in `M_D \ S`, but they can also be connected by a path with all intermediate
atoms being in `S` ..., which produces a cycle and contradicts the forest
assumption". -/
theorem lemma116_no_bypass (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A S : Finset M.Atom}
    (hsub : S ⊆ A) (hforest : M.IsForestIn hbond A)
    (hconn : M.ToyIsConnectedIn S) {q q' : M.Atom}
    (hq : q ∈ A \ S) (hq' : q' ∈ A \ S) {e e' : M.BondEdge} (hne : e' ≠ e)
    (hcross : M.Lemma116IsCrossingBond hbond S q e)
    (hcross' : M.Lemma116IsCrossingBond hbond S q' e')
    (hsame : M.SameBondComponentWithin (A \ S) ⟨q, hq⟩ ⟨q', hq'⟩) : False := by
  have hqA : q ∈ A := (Finset.mem_sdiff.mp hq).1
  have hqS : q ∉ S := (Finset.mem_sdiff.mp hq).2
  have hq'A : q' ∈ A := (Finset.mem_sdiff.mp hq').1
  obtain ⟨s, hs, hmem, hconne⟩ :=
    M.lemma116_exists_endpoint hbond hsub hqA hcross
  obtain ⟨s', hs', hmem', hconne'⟩ :=
    M.lemma116_exists_endpoint hbond hsub hq'A hcross'
  have hexcl : (hbond.parentAtom e ∉ A \ S ∨ hbond.childAtom e ∉ A \ S) ∧
      (hbond.parentAtom e ∉ S ∨ hbond.childAtom e ∉ S) := by
    have hsnot : s ∉ A \ S := by
      intro hcon
      exact (Finset.mem_sdiff.mp hcon).2 hs
    rcases hconne with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine ⟨Or.inr ?_, Or.inl ?_⟩
      · rw [show hbond.childAtom e = s from h₂]
        exact hsnot
      · rw [show hbond.parentAtom e = q from h₁]
        exact hqS
    · refine ⟨Or.inl ?_, Or.inr ?_⟩
      · rw [show hbond.parentAtom e = s from h₁]
        exact hsnot
      · rw [show hbond.childAtom e = q from h₂]
        exact hqS
  have hstepA : M.ToyConnectedAvoiding hbond A e ⟨q, hqA⟩ ⟨q', hq'A⟩ :=
    M.toy_connectedAvoiding_of_sameBondComponentWithin hbond
      Finset.sdiff_subset hexcl.1 hsame
  have hstepB : M.ToyConnectedAvoiding hbond A e ⟨q', hq'A⟩ ⟨s', hsub hs'⟩ :=
    Relation.EqvGen.rel _ _ ⟨⟨e', hmem'⟩, hne, hconne'⟩
  have hstepC : M.ToyConnectedAvoiding hbond A e ⟨s', hsub hs'⟩ ⟨s, hsub hs⟩ :=
    M.toy_connectedAvoiding_of_sameBondComponentWithin hbond hsub hexcl.2
      (hconn ⟨s', hs'⟩ ⟨s, hs⟩)
  have havoid : M.ToyConnectedAvoiding hbond A e ⟨q, hqA⟩ ⟨s, hsub hs⟩ :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.trans _ _ _ hstepA hstepB) hstepC
  have hpos := M.toy_one_le_recollisionNumber_of_redundant_bond hbond A
    ⟨e, hmem⟩ hconne havoid
  unfold IsForestIn at hforest
  omega

/-- **Lemma 11.6, the separation statement.**  Distinct atoms of `A \ S` that
are joined to the connected set `S` by pre-cutting bonds lie in distinct
components of `A \ S`. -/
theorem lemma116_not_sameBondComponent (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A S : Finset M.Atom}
    (hsub : S ⊆ A) (hforest : M.IsForestIn hbond A)
    (hconn : M.ToyIsConnectedIn S) {q q' : M.Atom}
    (hq : q ∈ A \ S) (hq' : q' ∈ A \ S) (hqne : q ≠ q')
    {e e' : M.BondEdge}
    (hcross : M.Lemma116IsCrossingBond hbond S q e)
    (hcross' : M.Lemma116IsCrossingBond hbond S q' e') :
    ¬ M.SameBondComponentWithin (A \ S) ⟨q, hq⟩ ⟨q', hq'⟩ := by
  intro hsame
  have hqA : q ∈ A := (Finset.mem_sdiff.mp hq).1
  have hqS : q ∉ S := (Finset.mem_sdiff.mp hq).2
  have hq'A : q' ∈ A := (Finset.mem_sdiff.mp hq').1
  obtain ⟨s, hs, hmem, hconne⟩ :=
    M.lemma116_exists_endpoint hbond hsub hqA hcross
  obtain ⟨s', hs', hmem', hconne'⟩ :=
    M.lemma116_exists_endpoint hbond hsub hq'A hcross'
  have hne : e' ≠ e := by
    intro hEq
    have hconn2 : M.BondConnectsWithin hbond A ⟨e, hmem⟩ ⟨q', hq'A⟩
        ⟨s', hsub hs'⟩ := by
      have hplain : (hbond.parentAtom e' = q' ∧ hbond.childAtom e' = s') ∨
          (hbond.parentAtom e' = s' ∧ hbond.childAtom e' = q') := hconne'
      rw [hEq] at hplain
      exact hplain
    rcases hconne.order_eq_or_swap hconn2 with ⟨h₁, _⟩ | ⟨h₁, _⟩
    · exact hqne (congrArg Subtype.val h₁)
    · refine hqS ?_
      rw [show q = s' from congrArg Subtype.val h₁]
      exact hs'
  exact M.lemma116_no_bypass hbond hsub hforest hconn hq hq' hne hcross
    hcross' hsame

/-- **Lemma 11.6, the uniqueness statement.**  "`q` is the unique atom in
`X_q` that is adjacent to `S` pre-cutting". -/
theorem lemma116_unique_crossing_atom (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A S : Finset M.Atom}
    (hsub : S ⊆ A) (hforest : M.IsForestIn hbond A)
    (hconn : M.ToyIsConnectedIn S) {q q' : M.Atom}
    (hq : q ∈ A \ S) (hq' : q' ∈ A \ S) {e e' : M.BondEdge}
    (hcross : M.Lemma116IsCrossingBond hbond S q e)
    (hcross' : M.Lemma116IsCrossingBond hbond S q' e')
    (hsame : M.SameBondComponentWithin (A \ S) ⟨q, hq⟩ ⟨q', hq'⟩) :
    q = q' := by
  by_contra hqne
  exact M.lemma116_not_sameBondComponent hbond hsub hforest hconn hq hq'
    hqne hcross hcross' hsame

/-- **Lemma 11.6, the bijection statement.**  Distinct crossing atoms have
distinct post-cutting components, so `q` and `X_q` are in bijection. -/
theorem lemma116_componentOfAtomIn_injective (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A S : Finset M.Atom}
    (hsub : S ⊆ A) (hforest : M.IsForestIn hbond A)
    (hconn : M.ToyIsConnectedIn S) {q q' : M.Atom}
    (hq : q ∈ A \ S) (hq' : q' ∈ A \ S) {e e' : M.BondEdge}
    (hcross : M.Lemma116IsCrossingBond hbond S q e)
    (hcross' : M.Lemma116IsCrossingBond hbond S q' e')
    (hcomp : M.componentOfAtomIn (A \ S) ⟨q, hq⟩ =
      M.componentOfAtomIn (A \ S) ⟨q', hq'⟩) :
    q = q' := by
  have hmem : q' ∈ M.componentOfAtomIn (A \ S) ⟨q, hq⟩ := by
    rw [hcomp]
    exact M.mem_componentOfAtomIn_self (A \ S) ⟨q', hq'⟩
  obtain ⟨_, hsame⟩ := (M.mem_componentOfAtomIn (A \ S) ⟨q, hq⟩ q').mp hmem
  exact M.lemma116_unique_crossing_atom hbond hsub hforest hconn hq hq'
    hcross hcross' (Relation.EqvGen.symm _ _ hsame)

/-- **Lemma 11.6, the single-bond statement.**  "`e` is the only pre-cutting
bond between `X_q` and `S`", read at the atom `q` itself. -/
theorem lemma116_crossing_bond_unique (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {A S : Finset M.Atom}
    (hsub : S ⊆ A) (hforest : M.IsForestIn hbond A)
    (hconn : M.ToyIsConnectedIn S) {q : M.Atom} (hq : q ∈ A \ S)
    {e e' : M.BondEdge}
    (hcross : M.Lemma116IsCrossingBond hbond S q e)
    (hcross' : M.Lemma116IsCrossingBond hbond S q e') : e' = e := by
  by_contra hne
  exact M.lemma116_no_bypass hbond hsub hforest hconn hq hq hne hcross
    hcross' (Relation.EqvGen.refl _)

/-! ## Lemma 11.6, last sentence: the end created at `q` -/

/-- A port whose maximal ov-segment meets the atoms cut away as free carries
a fixed end at its C-atom afterwards.  This is Definition 8.3(2b). -/
theorem lemma116_portForm_fixed_after_cut (M : RawIncidence)
    {S : Finset M.Atom} {p : M.Port} {a : M.Atom}
    (hC : M.atomKind (M.portAtom p) = .C)
    (ha : a ∈ M.segmentAtoms (M.portEdge p)) (haS : a ∈ S) :
    M.portForm (M.atomFinset \ S) p = .nonemptyEnd .fixed := by
  refine M.portForm_of_broken_cAtom ?_ hC
  intro hintact
  exact (Finset.mem_sdiff.mp (hintact ha)).2 haS

/-- **Lemma 11.6, last sentence, after cutting.**  The crossing bond `e` has
become a fixed end at `q` once `S` has been cut away as free. -/
theorem lemma116_crossing_portForm_fixed (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) {S : Finset M.Atom} {q : M.Atom}
    {e : M.BondEdge} (hC : M.atomKind q = .C)
    (hcross : M.Lemma116IsCrossingBond hbond S q e) {p : M.Port}
    (hp : M.portAtom p = q) (hpe : M.portEdge p = e.1) :
    M.portForm (M.atomFinset \ S) p = .nonemptyEnd .fixed := by
  have hCp : M.atomKind (M.portAtom p) = .C := by
    rw [hp]
    exact hC
  rcases hcross with ⟨_, hs⟩ | ⟨_, hs⟩
  · refine M.lemma116_portForm_fixed_after_cut hCp ?_ hs
    have hmem := M.portAtom_mem_segmentAtoms (hbond.portOnSide e .top)
    rw [hbond.portEdge_portOnSide e .top] at hmem
    rw [hpe]
    exact hmem
  · refine M.lemma116_portForm_fixed_after_cut hCp ?_ hs
    have hmem := M.portAtom_mem_segmentAtoms (hbond.portOnSide e .bottom)
    rw [hbond.portEdge_portOnSide e .bottom] at hmem
    rw [hpe]
    exact hmem

/-- **Lemma 11.6, last sentence, before cutting.**  Viewed inside a component
`X` that contains the atom of `p` but no other atom of the maximal ov-segment
of `p`, the bond at `p` is a free end.  This is Definition 8.3(2a) applied to
the uncut molecule. -/
theorem lemma116_piecePortForm_free_before_cut (M : RawIncidence)
    {X : Finset M.Atom} {p : M.Port} {a : M.Atom}
    (ha : a ∈ M.segmentAtoms (M.portEdge p)) (haX : a ∉ X)
    (hother : ∀ target ∈ M.segmentAtoms (M.portEdge p),
      target ≠ M.portAtom p → target ∉ X) :
    M.piecePortForm M.atomFinset X p = .nonemptyEnd .free := by
  refine M.piecePortForm_eq_free (M.segmentIntact_univ _) ?_ ?_
  · intro hintact
    exact haX (hintact ha)
  · rintro ⟨target, htarget, hne, hsees⟩
    exact hother target (M.mem_segmentAtoms_of_seesAtom hsees) hne htarget


/-! ## Definition 11.23: layer selection -/

/-- The half-open layer interval `M_(lo : hi]` of Definition 10.3's "etc.",
used by Definition 11.23 (4) to name `M_U`. -/
def toyAtomsIoc (M : RawIncidence) (data : LayerData M) (lo hi : ℕ) :
    Finset M.Atom :=
  M.atomFinset.filter fun atom =>
    lo < (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 ≤ hi

@[simp] theorem toy_mem_toyAtomsIoc (M : RawIncidence) (data : LayerData M)
    (lo hi : ℕ) (atom : M.Atom) :
    atom ∈ M.toyAtomsIoc data lo hi ↔
      lo < (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 ≤ hi := by
  simp [toyAtomsIoc]

/-- The half-open layer interval `M_[lo : hi)` of Definition 10.3's "etc.",
used by Definition 11.23 (2). -/
def toyAtomsIco (M : RawIncidence) (data : LayerData M) (lo hi : ℕ) :
    Finset M.Atom :=
  M.atomFinset.filter fun atom =>
    lo ≤ (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 < hi

@[simp] theorem toy_mem_toyAtomsIco (M : RawIncidence) (data : LayerData M)
    (lo hi : ℕ) (atom : M.Atom) :
    atom ∈ M.toyAtomsIco data lo hi ↔
      lo ≤ (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 < hi := by
  simp [toyAtomsIco]

/-- The single layer with the given numerical index, allowing an index
outside the printed layer bounds, where it selects no atom. -/
def toyAtomsAtIndex (M : RawIncidence) (data : LayerData M) (l : ℕ) :
    Finset M.Atom :=
  M.atomFinset.filter fun atom => (data.atomLayer atom).1 = l

@[simp] theorem toy_mem_toyAtomsAtIndex (M : RawIncidence)
    (data : LayerData M) (l : ℕ) (atom : M.Atom) :
    atom ∈ M.toyAtomsAtIndex data l ↔ (data.atomLayer atom).1 = l := by
  simp [toyAtomsAtIndex]

/-- An index inside the printed bounds selects exactly the physical layer. -/
theorem toy_toyAtomsAtIndex_eq_atomsAt (M : RawIncidence)
    (data : LayerData M) (layer : AtomLayer data.bounds) :
    M.toyAtomsAtIndex data layer.1 = data.atomsAt layer := by
  ext atom
  rw [M.toy_mem_toyAtomsAtIndex data layer.1 atom, data.mem_atomsAt]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- An index outside the printed bounds selects no atom. -/
theorem toy_toyAtomsAtIndex_eq_empty (M : RawIncidence) (data : LayerData M)
    {l : ℕ} (h : l < data.bounds.ellLo ∨ data.bounds.ellHi < l) :
    M.toyAtomsAtIndex data l = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro atom hatom
  rw [M.toy_mem_toyAtomsAtIndex data l atom] at hatom
  have hlo := AtomLayer.lower_le (data.atomLayer atom)
  have hhi := AtomLayer.le_upper (data.atomLayer atom)
  omega

/-- An atom set with no atom is a forest. -/
theorem toy_isForestIn_empty (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) :
    M.IsForestIn hbond (∅ : Finset M.Atom) := by
  classical
  have hatom : IsEmpty (M.AtomIn (∅ : Finset M.Atom)) :=
    ⟨fun a => Finset.notMem_empty a.1 a.2⟩
  have hbondEmpty : M.bondsWithin hbond (∅ : Finset M.Atom) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro bond hmem
    exact Finset.notMem_empty _
      ((M.mem_bondsWithin hbond (∅ : Finset M.Atom) bond).mp hmem).1
  have hcomp : M.bondComponentNumber (∅ : Finset M.Atom) = 0 := by
    unfold bondComponentNumber
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun c => Finset.notMem_empty _ (Quotient.out c).2⟩
  unfold IsForestIn recollisionNumber bondNumberWithin
  rw [hbondEmpty, hcomp]
  simp

/-- The particle lines crossing into the layer with the given numerical
index, in the sense of equation (3.6).  This is Definition 3.18's
`r(M_l)` presented so that an index outside the printed bounds is allowed. -/
noncomputable def toyLinesCrossingAtIndex (M : RawIncidence)
    (data : LayerData M) (l : ℕ) : Finset M.Line := by
  classical
  exact M.lineFinset.filter fun line =>
    (data.startLayer line).1 ≤ l ∧
      l + 1 ≤ (data.finishLayer line).endpointIndex

@[simp] theorem toy_mem_toyLinesCrossingAtIndex (M : RawIncidence)
    (data : LayerData M) (l : ℕ) (line : M.Line) :
    line ∈ M.toyLinesCrossingAtIndex data l ↔
      (data.startLayer line).1 ≤ l ∧
        l + 1 ≤ (data.finishLayer line).endpointIndex := by
  classical
  simp [toyLinesCrossingAtIndex]

/-- On a physical layer the index presentation is Definition 3.18's set. -/
theorem toy_toyLinesCrossingAtIndex_eq (M : RawIncidence)
    (data : LayerData M) (layer : AtomLayer data.bounds) :
    M.toyLinesCrossingAtIndex data layer.1 = data.linesCrossingAt layer := by
  ext line
  rw [M.toy_mem_toyLinesCrossingAtIndex data layer.1 line,
    data.mem_linesCrossingAt, data.lineCrossesAt_iff_endpointIndex]

/-- Definition 11.23's `s_l = |r(M_l)|`. -/
noncomputable def toyCrossingCount (M : RawIncidence) (data : LayerData M)
    (l : ℕ) : ℕ :=
  (M.toyLinesCrossingAtIndex data l).card

/-- **Definition 11.23 (2)**, printed page 121, verbatim:

> "Consider each of the `s_{l_U - 1}` particle lines in `r(M_{l_U - 1})`.  For
> `l_D < l_U`, define `v*_{l_D}` to be the number of particle lines in
> `r(M_{l_U - 1})` that are connected to either a particle line in
> `r(M_{l_U - 1})` or to a cycle within `M_[l_D : l_U)`; in other words, we
> start from layer `l_U - 1` and move down, keeping track of the number of
> crossings that are connected to other crossings or to a cycle at each
> layer."

"Connected to a particle line" and "connected to a cycle" are Definition 3.19,
which this development carries as `LinesConnectedVia` and
`LineConnectedToCycleWithin`.  The first alternative is read as connection to
a *different* crossing line, since every line is trivially connected to
itself.

This predicate is the printed condition on a single crossing line; the
counter itself is `definition1123VStar` below. -/
def Definition1123VStarCondition (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M)
    (lU lD : ℕ) (line : M.Line) : Prop :=
  (∃ other ∈ M.toyLinesCrossingAtIndex data (lU - 1), other ≠ line ∧
      M.LinesConnectedVia (M.toyAtomsIco data lD lU) line other) ∨
    M.LineConnectedToCycleWithin hbond (M.toyAtomsIco data lD lU) line

/-- Definition 11.23 (2)'s counter `v*_{l_D}`. -/
noncomputable def definition1123VStar (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M)
    (lU lD : ℕ) : ℕ := by
  classical
  exact ((M.toyLinesCrossingAtIndex data (lU - 1)).filter
    (M.Definition1123VStarCondition hbond data lU lD)).card

/-- `v*_{l_D}` never exceeds `s_{l_U - 1}`. -/
theorem toy_definition1123VStar_le (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M) (lU lD : ℕ) :
    M.definition1123VStar hbond data lU lD ≤
      M.toyCrossingCount data (lU - 1) := by
  classical
  unfold definition1123VStar toyCrossingCount
  exact Finset.card_filter_le _ _

/-- **Definition 11.23 (3)**: an exceptional component of `M_(l_D : l_U)` is
one that "intersects at least two particle lines in `r(M_{l_U - 1})` or
contains a cycle". -/
def Definition1123IsExceptional (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M)
    (lU : ℕ) (Z : Finset M.Atom) : Prop :=
  (∃ line ∈ M.toyLinesCrossingAtIndex data (lU - 1),
      ∃ other ∈ M.toyLinesCrossingAtIndex data (lU - 1), line ≠ other ∧
        M.LineIntersectsAtomSet Z line ∧
          M.LineIntersectsAtomSet Z other) ∨
    M.IsCyclic hbond Z

/-- **Definition 11.23**, printed page 121, the layer selection process.

> "(1) Choose `l_U` such that
>      `rho' := s_{l_U - 1} ~ max_{l'} s_{l'} ~ rho`,
>      `rho' >> max_{l' >= l_U} s_{l'}`;                             (11.18)
>  here the first condition in (11.18) states that the majority of crossings
>  happen between layers `l_U` and `l_U - 1`, and the second condition states
>  that the crossings in layers above `l_U` are negligible."

> "(2) ... now as in (1), we choose `l_D` such that
>      `rho'' := v*_{l_D} ~ s_{l_U - 1} = rho'`,
>      `rho'' >> max_{l'' > l_D} v*_{l''}`.                          (11.19)"

> "(3) ... Consider each component `Z` of the set `M_(l_D : l_U)`.  If `Z`
>  intersects at least two particle lines in `r(M_{l_U - 1})` or contains a
>  cycle, then ... the number of such exceptional components is
>  `<= v*_{l_D + 1} << rho''` which is negligible.  We will assume this number
>  is zero."

The two printed relations `~` and `>>` are asymptotic.  They are recorded
here through one explicit natural-number factor `bigConstant`, which is the
constant `C` of the printed proof's equation (11.20): a quantity `a` is
negligible against `b` when `bigConstant * a <= b`, and two quantities are
comparable when each is at most `bigConstant` times the other.  The printed
side condition `|H| << rho` of Proposition 11.24 belongs to the caller and is
not a field here. -/
structure Definition1123LayerSelection (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M)
    (bigConstant : ℕ) where
  /-- The index `l_U` of Definition 11.23 (1). -/
  upIndex : ℕ
  /-- The index `l_D` of Definition 11.23 (2). -/
  downIndex : ℕ
  /-- Definition 11.23 (1) names the layer `l_U - 1` below `l_U`. -/
  one_le_upIndex : 1 ≤ upIndex
  /-- Definition 11.23 (2): `l_D < l_U`. -/
  downIndex_lt_upIndex : downIndex < upIndex
  /-- (11.18), first half: `s_{l_U - 1}` is the largest crossing count. -/
  crossing_maximal : ∀ l : ℕ,
    M.toyCrossingCount data l ≤ M.toyCrossingCount data (upIndex - 1)
  /-- (11.18), second half: crossings at or above `l_U` are negligible. -/
  crossing_above_negligible : ∀ l : ℕ, upIndex ≤ l →
    bigConstant * M.toyCrossingCount data l ≤
      M.toyCrossingCount data (upIndex - 1)
  /-- (11.19), first half: `rho''` is comparable to `rho'`. -/
  vStar_comparable : M.toyCrossingCount data (upIndex - 1) ≤
    bigConstant * M.definition1123VStar hbond data upIndex downIndex
  /-- (11.19), second half: the values above `l_D` are negligible. -/
  vStar_above_negligible : ∀ l : ℕ, downIndex < l →
    bigConstant * M.definition1123VStar hbond data upIndex l ≤
      M.definition1123VStar hbond data upIndex downIndex
  /-- Definition 11.23 (3): there is no exceptional component. -/
  no_exceptional_component :
    ∀ component : M.BondComponent (data.atomsIoo downIndex upIndex),
      ¬ M.Definition1123IsExceptional hbond data upIndex
        (M.componentOfClass (data.atomsIoo downIndex upIndex) component)

namespace Definition1123LayerSelection

variable {hbond : M.BondOrientationWellFormed} {data : LayerData M}
  {bigConstant : ℕ}

/-- Definition 11.23 (4): `M_U := M_(l_D : l_U]`. -/
def up (L : M.Definition1123LayerSelection hbond data bigConstant) :
    Finset M.Atom :=
  M.toyAtomsIoc data L.downIndex L.upIndex

/-- Definition 11.23 (4): `M_D := M_{l_D}`. -/
def down (L : M.Definition1123LayerSelection hbond data bigConstant) :
    Finset M.Atom :=
  M.toyAtomsAtIndex data L.downIndex

/-- Definition 11.23 (4): `M_UD := M_U u M_D`. -/
def upDown (L : M.Definition1123LayerSelection hbond data bigConstant) :
    Finset M.Atom :=
  L.up ∪ L.down

/-- Definition 11.23 (2)'s `rho'' = v*_{l_D}`. -/
noncomputable def rhoSecond
    (L : M.Definition1123LayerSelection hbond data bigConstant) : ℕ :=
  M.definition1123VStar hbond data L.upIndex L.downIndex

/-- Every atom of `M_U` lies strictly above layer `l_D`. -/
theorem downIndex_lt_of_mem_up
    (L : M.Definition1123LayerSelection hbond data bigConstant) {a : M.Atom}
    (ha : a ∈ L.up) : L.downIndex < (data.atomLayer a).1 :=
  ((M.toy_mem_toyAtomsIoc data L.downIndex L.upIndex a).mp ha).1

/-- Every atom of `M_D` lies exactly at layer `l_D`. -/
theorem atomLayer_of_mem_down
    (L : M.Definition1123LayerSelection hbond data bigConstant) {a : M.Atom}
    (ha : a ∈ L.down) : (data.atomLayer a).1 = L.downIndex :=
  (M.toy_mem_toyAtomsAtIndex data L.downIndex a).mp ha

/-- **Proposition 11.24, the decomposition clause.**  The two selected parts
are disjoint, so the printed union is a decomposition. -/
theorem prop1124_disjoint_up_down
    (L : M.Definition1123LayerSelection hbond data bigConstant) :
    Disjoint L.up L.down := by
  refine Finset.disjoint_left.mpr ?_
  intro a hup hdown
  have h₁ := L.downIndex_lt_of_mem_up hup
  have h₂ := L.atomLayer_of_mem_down hdown
  omega

/-- **Proposition 11.24, the parent clause.**  "No atom in `M_D` is a parent
of an atom in `M_U`", because parenthood cannot raise the layer index while
`M_U` lies strictly above `M_D`. -/
theorem prop1124_no_down_parent_of_up
    (L : M.Definition1123LayerSelection hbond data bigConstant)
    (hmono : data.ParentLayersMonotone) :
    ∀ b ∈ L.down, ∀ a ∈ L.up, ¬ M.Parent b a := by
  intro b hb a ha hparent
  have hlayer := hmono hparent
  have h₁ := L.downIndex_lt_of_mem_up ha
  have h₂ := L.atomLayer_of_mem_down hb
  omega

/-- **Proposition 11.24, the lower forest clause.**  `M_D` is a single layer,
so simplification (2) of Section 11.1 makes it a forest outright. -/
theorem prop1124_down_isForest
    (L : M.Definition1123LayerSelection hbond data bigConstant)
    (hlayers : ∀ layer : AtomLayer data.bounds,
      M.IsForestIn hbond (data.atomsAt layer)) :
    M.IsForestIn hbond L.down := by
  by_cases hrange : data.bounds.ellLo ≤ L.downIndex ∧
      L.downIndex ≤ data.bounds.ellHi
  · have hmem : L.downIndex ∈ Finset.Icc data.bounds.ellLo data.bounds.ellHi :=
      Finset.mem_Icc.mpr hrange
    have hEq : L.down =
        data.atomsAt (⟨L.downIndex, hmem⟩ : AtomLayer data.bounds) :=
      M.toy_toyAtomsAtIndex_eq_atomsAt data ⟨L.downIndex, hmem⟩
    rw [hEq]
    exact hlayers _
  · have hEq : L.down = (∅ : Finset M.Atom) := by
      refine M.toy_toyAtomsAtIndex_eq_empty data ?_
      omega
    rw [hEq]
    exact M.toy_isForestIn_empty hbond

/-- **Proposition 11.24, the fixed-end clause.**  Nothing has been cut inside
`M_UD`, so neither part carries a fixed end. -/
theorem prop1124_noFixedEnd
    (L : M.Definition1123LayerSelection hbond data bigConstant)
    (hfull : M.IsFull) :
    M.toyNoFixedEndIn L.up ∧ M.toyNoFixedEndIn L.down :=
  ⟨M.toyNoFixedEndIn_of_isFull hfull L.up,
    M.toyNoFixedEndIn_of_isFull hfull L.down⟩

end Definition1123LayerSelection

/-! ## Proposition 11.24 -/

/-- The lower endpoint of a bond between the two parts. -/
def ToyCrossingDownEnd (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (down : Finset M.Atom)
    (e : M.BondEdge) (a : M.Atom) : Prop :=
  a ∈ down ∧ (hbond.parentAtom e = a ∨ hbond.childAtom e = a)

/-- **Proposition 11.24, printed page 121, second bullet, read on a family of
bonds.**

> "There exist at least `rho''` bonds between `M_U` and `M_D`, and each such
> bond is connected to another bond between `M_U` and `M_D`, by a path within
> `M_D`."

The printed "each such bond" ranges over the `rho''` bonds just asserted to
exist, not over every bond between `M_U` and `M_D`: the printed proof
produces those bonds only for the `rho'' = v*_{l_D}` selected particle lines.
The clause is therefore a statement about one family `E` of bonds, namely
that every bond of `E` is joined to another bond of `E` by a path inside
`M_D`.  The printed "path within `M_D`" is Definition 3.13's connectivity
inside `M_D`, taken between the lower endpoints of the two bonds. -/
def c2bCrossingJoinedFamily (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (down : Finset M.Atom)
    (E : Finset M.BondEdge) : Prop :=
  ∀ e ∈ E, ∀ (a : M.Atom) (ha : M.ToyCrossingDownEnd hbond down e a),
    ∃ e' ∈ E, e' ≠ e ∧ ∃ (a' : M.Atom)
      (ha' : M.ToyCrossingDownEnd hbond down e' a'),
        M.SameBondComponentWithin down ⟨a, ha.1⟩ ⟨a', ha'.1⟩

/-- **Proposition 11.24**, printed page 121, verbatim:

> "Proposition 11.24.  Assume `M` satisfies Proposition 10.4 and
> simplifications (1)-(2) in Section 11.1, and `|H| << rho`, and assume that
> the number of exceptional components is zero in Definition 11.23 (3).  Then
> the process in Definition 11.23 is well-defined, and for
> `M_UD = M_U u M_D` in Definition 11.23 (4), we have that
>  - Each of `M_U` and `M_D` is a forest with no fixed end, the number of
>    components of `M_U` being `<< rho''`, and no atom in `M_D` is a parent of
>    an atom in `M_U`;
>  - There exist at least `rho''` bonds between `M_U` and `M_D`, and each such
>    bond is connected to another bond between `M_U` and `M_D`, by a path
>    within `M_D`."

The conclusion is recorded here as a predicate with one field per printed
clause; `bigConstant` plays the same role as in
`Definition1123LayerSelection`, so "`#comp(M_U) << rho''`" is the explicit
inequality `bigConstant * #comp(M_U) <= rho''`. -/
structure Prop1124Conclusion (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (up down : Finset M.Atom)
    (rhoSecond bigConstant : ℕ) : Prop where
  /-- `M_U` is a forest. -/
  up_isForest : M.IsForestIn hbond up
  /-- `M_D` is a forest. -/
  down_isForest : M.IsForestIn hbond down
  /-- `M_U` has no fixed end. -/
  up_noFixedEnd : M.toyNoFixedEndIn up
  /-- `M_D` has no fixed end. -/
  down_noFixedEnd : M.toyNoFixedEndIn down
  /-- The number of components of `M_U` is negligible against `rho''`. -/
  up_componentNumber_negligible :
    bigConstant * M.bondComponentNumber up ≤ rhoSecond
  /-- No atom in `M_D` is a parent of an atom in `M_U`. -/
  no_down_parent_of_up : ∀ b ∈ down, ∀ a ∈ up, ¬ M.Parent b a
  /-- The printed second bullet: "There exist at least `rho''` bonds between
  `M_U` and `M_D`, and each such bond is connected to another bond between
  `M_U` and `M_D`, by a path within `M_D`."  The printed "each such bond"
  ranges over the `rho''` bonds just asserted to exist, so the clause is the
  existence of a family of at least `rho''` bonds between the two parts, each
  joined inside `M_D` to another bond of that family. -/
  crossing_joined_within_down :
    ∃ E ⊆ M.toyCrossingBonds hbond up down, rhoSecond ≤ E.card ∧
      M.c2bCrossingJoinedFamily hbond down E

/-- **The printed count of Proposition 11.24.**  "There exist at least
`rho''` bonds between `M_U` and `M_D`": the joined family of the second
bullet consists of that many bonds between the two parts. -/
theorem c2b_rhoSecond_le_crossing (M : RawIncidence)
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    {rhoSecond bigConstant : ℕ}
    (H : M.Prop1124Conclusion hbond up down rhoSecond bigConstant) :
    rhoSecond ≤ (M.toyCrossingBonds hbond up down).card := by
  obtain ⟨E, hsub, hcard, _⟩ := H.crossing_joined_within_down
  exact le_trans hcard (Finset.card_le_card hsub)


/-! ## Lemma 11.6 inside a 2-layer model -/

/-- Lemma 11.6 applies verbatim inside the lower part of a 2-layer model:
`M_D` is a tree by Definition 11.1 (4), hence a forest, so cutting a connected
subset `S` of `M_D` as free separates the atoms of `M_D \ S` that are joined
to `S`. -/
theorem definition111_lemma116_in_down (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M) {d : ℕ}
    (D : M.SplittingData d) {rho : ℕ}
    (T : M.Definition111TwoLayerModel hbond data D rho)
    {S : Finset M.Atom} (hsub : S ⊆ T.down) (hconn : M.ToyIsConnectedIn S)
    {q q' : M.Atom} (hq : q ∈ T.down \ S) (hq' : q' ∈ T.down \ S)
    (hqne : q ≠ q') {e e' : M.BondEdge}
    (hcross : M.Lemma116IsCrossingBond hbond S q e)
    (hcross' : M.Lemma116IsCrossingBond hbond S q' e') :
    ¬ M.SameBondComponentWithin (T.down \ S) ⟨q, hq⟩ ⟨q', hq'⟩ :=
  M.lemma116_not_sameBondComponent hbond hsub T.down_isForest hconn hq hq'
    hqne hcross hcross'

/-- The same instantiation inside the upper part of a 2-layer model. -/
theorem definition111_lemma116_in_up (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (data : LayerData M) {d : ℕ}
    (D : M.SplittingData d) {rho : ℕ}
    (T : M.Definition111TwoLayerModel hbond data D rho)
    {S : Finset M.Atom} (hsub : S ⊆ T.up) (hconn : M.ToyIsConnectedIn S)
    {q q' : M.Atom} (hq : q ∈ T.up \ S) (hq' : q' ∈ T.up \ S)
    (hqne : q ≠ q') {e e' : M.BondEdge}
    (hcross : M.Lemma116IsCrossingBond hbond S q e)
    (hcross' : M.Lemma116IsCrossingBond hbond S q' e') :
    ¬ M.SameBondComponentWithin (T.up \ S) ⟨q, hq⟩ ⟨q', hq'⟩ :=
  M.lemma116_not_sameBondComponent hbond hsub T.up_isForest hconn hq hq'
    hqne hcross hcross'

end RawIncidence

end Boltzmann.Molecule
