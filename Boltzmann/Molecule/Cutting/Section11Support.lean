import Boltzmann.Molecule.Cutting.RefinedLayers
import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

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
forest, that it has few components, and that every bond between `M_U` and
`M_D` is joined to another one inside `M_D`), whose printed proofs use
Proposition 10.4 (5), (7) and (9), which this development does not carry.
-/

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

end RawIncidence

end Boltzmann.Molecule
