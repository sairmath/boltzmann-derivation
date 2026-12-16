module

public import Boltzmann.Molecule.Cutting.SigmaCount
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The tree and cycle input of Proposition 12.2(3)

Locked source: arXiv:2408.07818v3, proof of Proposition 12.2(3), printed page
129:

> "Since `M` is connected, we know `|M| − #bond ≤ 1`, with equality if and only
> if `M` is a tree."

Here `|M|` is the number of atoms of the molecule and `#bond` the number of its
bonds, both read in the initial state, that is with the whole atom set still
present.  So `|M|` is `(Finset.univ : Finset M.Atom).card` and `#bond` is
`M.stateBondCount Finset.univ` of `SigmaCount.lean`.  The paper's inequality
`|M| − #bond ≤ 1` is stated over the integers; the natural-number form proved
here, `|M| ≤ #bond + 1`, is the same statement.

## What "connected" and "cycle" mean here

Bonds are edge identities of the molecule, so two atoms may be joined by
several distinct bonds and (a priori) a bond may have both of its ports at one
atom.  Two counts therefore have to be kept apart.

* `M.stateBondCount Finset.univ` counts BOND IDENTITIES.  This is the paper's
  `#bond`.
* `Nat.card M.bondGraph.edgeSet` counts the edges of the SIMPLE GRAPH
  `M.bondGraph`, whose vertices are the atoms and in which two distinct atoms
  are adjacent exactly when at least one bond joins them.  Parallel bonds
  collapse to one simple-graph edge here.

Always `Nat.card M.bondGraph.edgeSet ≤ M.stateBondCount Finset.univ`
(`card_edgeSet_le_bondCount`), because every simple-graph edge is carried by at
least one bond and a bond determines the atom pair it carries.  The reverse
inequality holds exactly when no bond is a loop and no two distinct bonds join
the same pair (`bondCount_le_card_edgeSet`).

The task of defining a cycle is settled by the second, simple-graph, reading:
`NoBondCycle` is `SimpleGraph.IsAcyclic` of `M.bondGraph` together with the two
multigraph clauses `NoLoopBond` and `NoParallelBonds`.  Informally, in the bond
multigraph a closed walk with no repeated bond and at least one bond has length
one (a loop bond), length two (two distinct parallel bonds) or length at least
three (a cycle of the simple graph), and the three clauses of `NoBondCycle`
exclude the three cases.  That informal equivalence with the closed-walk
formulation is NOT proved in this file; `NoBondCycle` is the definition used,
and the counting theorems below are proved from it.

Connectivity is Definition 8.4(2) ov-connectedness of the whole atom set,
`M.IsOvConnected Finset.univ`.  Under the particle-line certificate it agrees
with connectedness of `M.bondGraph`: an ov-segment is a chain of bonds, so
ov-adjacent atoms are joined by bonds (`bondGraph_connected`), and conversely
bond adjacency is a special case of ov-adjacency
(`isOvConnected_of_bondGraph_connected`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Bonds as unordered atom pairs -/

/-- The bond `e` joins the atoms `a` and `b`, in either orientation: it is a
bond at the bottom of one of them and at the top of the other. -/
def BondBetween (M : RawIncidence) (e : M.Edge) (a b : M.Atom) : Prop :=
  M.ParentVia e a b ∨ M.ParentVia e b a

/-- Joining is symmetric in the two atoms. -/
theorem bondBetween_symm {e : M.Edge} {a b : M.Atom}
    (h : M.BondBetween e a b) : M.BondBetween e b a :=
  h.symm

/-- An edge that joins two atoms is a bond. -/
theorem edgeForm_eq_bond_of_bondBetween {e : M.Edge} {a b : M.Atom}
    (h : M.BondBetween e a b) : M.edgeForm e = .bond := by
  rcases h with h | h
  · exact h.1
  · exact h.1

/-- Two atoms joined by a bond are bond-adjacent in the sense of
Definition 3.1(1c). -/
theorem bondAdjacent_of_bondBetween {e : M.Edge} {a b : M.Atom}
    (h : M.BondBetween e a b) : M.BondAdjacent a b := by
  rcases h with h | h
  · exact Or.inl ⟨e, h⟩
  · exact Or.inr ⟨e, h⟩

/-! ## The simple graph of the molecule -/

/-- The bond graph of the molecule: the atoms are the vertices, and two
distinct atoms are adjacent exactly when at least one bond joins them.

This is a simple graph, so it forgets bond multiplicities; the bond identities
are kept by `M.stateBondCount`. -/
def bondGraph (M : RawIncidence) : SimpleGraph M.Atom where
  Adj a b := a ≠ b ∧ ∃ e : M.Edge, M.BondBetween e a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hh => M.bondBetween_symm hh⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency in the bond graph, unfolded. -/
theorem bondGraph_adj_iff (M : RawIncidence) (a b : M.Atom) :
    M.bondGraph.Adj a b ↔ a ≠ b ∧ ∃ e : M.Edge, M.BondBetween e a b :=
  Iff.rfl

/-- Adjacent atoms of the bond graph are bond-adjacent. -/
theorem bondAdjacent_of_bondGraph_adj {a b : M.Atom}
    (h : M.bondGraph.Adj a b) : M.BondAdjacent a b := by
  obtain ⟨_, e, he⟩ := (M.bondGraph_adj_iff a b).mp h
  exact M.bondAdjacent_of_bondBetween (e := e) he

/-! ## From ov-connectedness to connectedness of the bond graph -/

/-- An edge incident at the bottom of one atom and at the top of another is a
bond: an end carries at most one port, so it cannot be on two sides. -/
theorem edgeForm_eq_bond_of_bottom_top (hpath : M.LinePathWellFormed)
    {e : M.Edge} {a b : M.Atom} (hb : M.EdgeAtAtomOnSide a .bottom e)
    (ht : M.EdgeAtAtomOnSide b .top e) : M.edgeForm e = .bond := by
  cases hform : M.edgeForm e with
  | bond => rfl
  | nonemptyEnd status =>
      exfalso
      obtain ⟨p, _, hpside, hpedge⟩ :=
        (M.edgeAtAtomOnSide_iff a .bottom e).mp hb
      obtain ⟨q, _, hqside, hqedge⟩ :=
        (M.edgeAtAtomOnSide_iff b .top e).mp ht
      have hcard : (M.portsOfEdge e).card = 1 :=
        hpath.nonemptyEndArity e status hform
      have hpmem : p ∈ M.portsOfEdge e := (M.mem_portsOfEdge e p).mpr hpedge
      have hqmem : q ∈ M.portsOfEdge e := (M.mem_portsOfEdge e q).mpr hqedge
      have hpq : p = q :=
        (Finset.card_eq_one_iff_existsUnique.mp hcard).unique hpmem hqmem
      rw [hpq, hqside] at hpside
      exact Side.noConfusion hpside
  | emptyEnd =>
      exact absurd hb
        (hpath.not_edgeAtAtomOnSide_of_emptyEnd hform a .bottom)

/-- An edge at the bottom of `a` and at the top of `b` is the bond that makes
`a` a parent of `b`. -/
theorem parentVia_of_bottom_top (hpath : M.LinePathWellFormed) {e : M.Edge}
    {a b : M.Atom} (hb : M.EdgeAtAtomOnSide a .bottom e)
    (ht : M.EdgeAtAtomOnSide b .top e) : M.ParentVia e a b :=
  ⟨M.edgeForm_eq_bond_of_bottom_top hpath hb ht, hb, ht⟩

/-- Two atoms sharing one edge, one at its bottom and one at its top, are
joined in the bond graph. -/
theorem reachable_of_bottom_top (hpath : M.LinePathWellFormed) {e : M.Edge}
    {a b : M.Atom} (hb : M.EdgeAtAtomOnSide a .bottom e)
    (ht : M.EdgeAtAtomOnSide b .top e) : M.bondGraph.Reachable a b := by
  by_cases hab : a = b
  · rw [hab]
  · exact SimpleGraph.Adj.reachable
      ((M.bondGraph_adj_iff a b).mpr
        ⟨hab, e, Or.inl (M.parentVia_of_bottom_top hpath hb ht)⟩)

/-- The two ends of a chain of serial passages through O-atoms are joined in
the bond graph: every step of the chain is a bond, and consecutive bonds share
the O-atom they pass through. -/
theorem reachable_of_reflTransGen_oSerialNext (hpath : M.LinePathWellFormed)
    {lower upper : M.Edge}
    (hchain : Relation.ReflTransGen M.OSerialNext lower upper) :
    ∀ a b : M.Atom, M.EdgeAtAtomOnSide a .bottom upper →
      M.EdgeAtAtomOnSide b .top lower → M.bondGraph.Reachable a b := by
  induction hchain with
  | refl =>
      intro a b ha hb
      exact M.reachable_of_bottom_top hpath ha hb
  | tail _ hstep ih =>
      intro a b ha hb
      obtain ⟨n, _, hnbottom, hntop, _⟩ := hstep
      exact (M.reachable_of_bottom_top hpath ha hntop).trans
        (ih n b hnbottom hb)

/-- Definition 8.4(1): an ov-parent is joined to its ov-child in the bond
graph. -/
theorem reachable_of_ovParent (hpath : M.LinePathWellFormed)
    {parent child : M.Atom} (h : M.OvParent parent child) :
    M.bondGraph.Reachable parent child := by
  obtain ⟨upper, lower, hupper, hlower, hchain⟩ := h
  exact M.reachable_of_reflTransGen_oSerialNext hpath hchain parent child
    hupper hlower

/-- Definition 8.4(1): ov-adjacent atoms are joined in the bond graph. -/
theorem reachable_of_ovAdjacent (hpath : M.LinePathWellFormed)
    {a b : M.Atom} (h : M.OvAdjacent a b) : M.bondGraph.Reachable a b := by
  rcases h with h | h
  · exact M.reachable_of_ovParent hpath h
  · exact (M.reachable_of_ovParent hpath h).symm

/-- Definition 8.4(2): ov-connected atoms are joined in the bond graph. -/
theorem reachable_of_ovConnected (hpath : M.LinePathWellFormed)
    {a b : M.Atom} (h : M.OvConnected a b) : M.bondGraph.Reachable a b := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl a
  | tail _ hstep ih => exact ih.trans (M.reachable_of_ovAdjacent hpath hstep)

/-- The paper's hypothesis "`M` is connected": a nonempty ov-connected
molecule has a connected bond graph. -/
theorem bondGraph_connected (hpath : M.LinePathWellFormed)
    (hne : Nonempty M.Atom) (h : M.IsOvConnected Finset.univ) :
    M.bondGraph.Connected := by
  haveI := hne
  exact ⟨fun a b => M.reachable_of_ovConnected hpath
    (h a (Finset.mem_univ a) b (Finset.mem_univ b))⟩

/-- A bond is the zero-passage case of an ov-segment, so atoms joined in the
bond graph are ov-connected. -/
theorem ovConnected_of_bondGraph_reachable {a b : M.Atom}
    (h : M.bondGraph.Reachable a b) : M.OvConnected a b := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => exact M.ovConnected_refl _
  | cons hadj _ ih =>
      exact M.ovConnected_trans
        (M.ovConnected_of_ovAdjacent
          (M.ovAdjacent_of_bondAdjacent
            (M.bondAdjacent_of_bondGraph_adj hadj))) ih

/-- The converse transfer: a connected bond graph is an ov-connected
molecule. -/
theorem isOvConnected_of_bondGraph_connected
    (h : M.bondGraph.Connected) : M.IsOvConnected Finset.univ :=
  fun a _ b _ => M.ovConnected_of_bondGraph_reachable (h.preconnected a b)

/-! ## `#bond` as the number of bond identities -/

/-- In the initial state every maximal ov-segment is intact, so `#bond` is the
number of bond identities. -/
theorem bondCount_univ_eq_card_bondEdges (M : RawIncidence) :
    M.stateBondCount Finset.univ = M.bondEdges.card := by
  classical
  unfold stateBondCount
  congr 1
  ext e
  simp [M.segmentIntact_univ e]

/-- `#bond` is the cardinality of the type `M.BondEdge` of bonds of
Definition 3.1(1b). -/
theorem treeCountCardBondEdge (M : RawIncidence) :
    Nat.card M.BondEdge = M.stateBondCount Finset.univ := by
  classical
  rw [M.bondCount_univ_eq_card_bondEdges, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1

/-! ## Every simple-graph edge is carried by a bond -/

/-- The bond `e` carries the unordered atom pair `z`: whichever way `z` is
written as a pair, `e` joins the two entries. -/
def CarriesPair (M : RawIncidence) (e : M.Edge) (z : Sym2 M.Atom) : Prop :=
  ∀ a b : M.Atom, z = s(a, b) → M.BondBetween e a b

/-- A bond carries the unordered pair of the atoms it joins. -/
theorem carriesPair_of_bondBetween {e : M.Edge} {a b : M.Atom}
    (h : M.BondBetween e a b) : M.CarriesPair e s(a, b) := by
  intro x y hxy
  rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact M.bondBetween_symm h

/-- A bond carries at most one unordered atom pair, because an edge has at
most one incident atom on each of its two sides. -/
theorem eq_of_carriesPair (hpath : M.LinePathWellFormed) {e : M.Edge}
    (z w : Sym2 M.Atom) :
    M.CarriesPair e z → M.CarriesPair e w → z = w := by
  induction z using Sym2.ind with
  | _ a b =>
      induction w using Sym2.ind with
      | _ c d =>
          intro hz hw
          have hab : M.BondBetween e a b := hz a b rfl
          have hcd : M.BondBetween e c d := hw c d rfl
          rcases hab with hab | hab <;> rcases hcd with hcd | hcd
          · rw [hpath.eq_atom_of_edgeAtAtomOnSide hab.2.1 hcd.2.1,
              hpath.eq_atom_of_edgeAtAtomOnSide hab.2.2 hcd.2.2]
          · rw [hpath.eq_atom_of_edgeAtAtomOnSide hab.2.1 hcd.2.1,
              hpath.eq_atom_of_edgeAtAtomOnSide hab.2.2 hcd.2.2]
            exact Sym2.eq_swap
          · rw [hpath.eq_atom_of_edgeAtAtomOnSide hab.2.2 hcd.2.2,
              hpath.eq_atom_of_edgeAtAtomOnSide hab.2.1 hcd.2.1]
            exact Sym2.eq_swap
          · rw [hpath.eq_atom_of_edgeAtAtomOnSide hab.2.2 hcd.2.2,
              hpath.eq_atom_of_edgeAtAtomOnSide hab.2.1 hcd.2.1]

/-- Every edge of the bond graph is carried by at least one bond. -/
theorem exists_carriesPair (M : RawIncidence) (z : Sym2 M.Atom) :
    z ∈ M.bondGraph.edgeSet →
      ∃ e : M.Edge, M.edgeForm e = .bond ∧ M.CarriesPair e z := by
  induction z using Sym2.ind with
  | _ x y =>
      intro hz
      obtain ⟨_, e, he⟩ :=
        (M.bondGraph_adj_iff x y).mp (M.bondGraph.mem_edgeSet.mp hz)
      exact ⟨e, M.edgeForm_eq_bond_of_bondBetween he,
        M.carriesPair_of_bondBetween he⟩

/-- A bond chosen to carry each edge of the bond graph. -/
noncomputable def bondOfGraphEdge (M : RawIncidence)
    (z : M.bondGraph.edgeSet) : M.BondEdge :=
  ⟨(M.exists_carriesPair z.1 z.2).choose,
    (M.exists_carriesPair z.1 z.2).choose_spec.1⟩

/-- The chosen bond of a simple-graph edge carries that edge. -/
theorem carriesPair_bondOfGraphEdge (M : RawIncidence)
    (z : M.bondGraph.edgeSet) :
    M.CarriesPair (M.bondOfGraphEdge z).1 z.1 :=
  (M.exists_carriesPair z.1 z.2).choose_spec.2

/-- Distinct edges of the bond graph get distinct chosen bonds. -/
theorem bondOfGraphEdge_injective (hpath : M.LinePathWellFormed) :
    Function.Injective M.bondOfGraphEdge := by
  intro z w hzw
  have hz := M.carriesPair_bondOfGraphEdge z
  have hw := M.carriesPair_bondOfGraphEdge w
  rw [hzw] at hz
  exact Subtype.ext (M.eq_of_carriesPair hpath z.1 w.1 hz hw)

/-- The bond graph has no more edges than the molecule has bonds. -/
theorem card_edgeSet_le_bondCount (hpath : M.LinePathWellFormed) :
    Nat.card M.bondGraph.edgeSet ≤ M.stateBondCount Finset.univ := by
  rw [← M.treeCountCardBondEdge]
  exact Nat.card_le_card_of_injective _ (M.bondOfGraphEdge_injective hpath)

/-! ## The paper's inequality -/

/-- **Proposition 12.2(3), the tree input, first half.**  "Since `M` is
connected, we know `|M| − #bond ≤ 1`."  Here `|M|` is the number of atoms and
`#bond` the number of bonds of the initial state. -/
theorem card_le_bondCount_add_one (hpath : M.LinePathWellFormed)
    (hconn : M.IsOvConnected Finset.univ) :
    (Finset.univ : Finset M.Atom).card ≤ M.stateBondCount Finset.univ + 1 := by
  rcases isEmpty_or_nonempty M.Atom with hempty | hne
  · haveI := hempty
    simp
  · have hvert :=
      (M.bondGraph_connected hpath hne hconn).card_vert_le_card_edgeSet_add_one
    have hedges := M.card_edgeSet_le_bondCount hpath
    rw [Nat.card_eq_fintype_card] at hvert
    rw [Finset.card_univ]
    omega

/-! ## Trees -/

/-- No bond joins an atom to itself. -/
def NoLoopBond (M : RawIncidence) : Prop :=
  ∀ (e : M.Edge) (a : M.Atom), ¬ M.BondBetween e a a

/-- No two distinct bonds join the same pair of atoms. -/
def NoParallelBonds (M : RawIncidence) : Prop :=
  ∀ (e f : M.Edge) (a b : M.Atom),
    M.BondBetween e a b → M.BondBetween f a b → e = f

/-- The bond multigraph of the molecule has no cycle.

The simple-graph clause excludes the closed walks of length at least three,
`NoParallelBonds` the closed walks of length two, and `NoLoopBond` the closed
walks of length one; see the module docstring. -/
def NoBondCycle (M : RawIncidence) : Prop :=
  M.bondGraph.IsAcyclic ∧ M.NoLoopBond ∧ M.NoParallelBonds

/-- The molecule is a tree: it is nonempty, ov-connected, and has no cycle.

Nonemptiness is part of being a tree, exactly as in `SimpleGraph.IsTree`; the
molecule with no atom at all is not a tree, and indeed has `#bond + 1 = 1 > 0 =
|M|`. -/
def IsTreeMolecule (M : RawIncidence) : Prop :=
  Nonempty M.Atom ∧ M.IsOvConnected Finset.univ ∧ M.NoBondCycle

/-- Being a tree molecule is being a tree in the bond graph together with the
two multigraph clauses. -/
theorem isTreeMolecule_iff (hpath : M.LinePathWellFormed) :
    M.IsTreeMolecule ↔
      M.bondGraph.IsTree ∧ M.NoLoopBond ∧ M.NoParallelBonds := by
  constructor
  · rintro ⟨hne, hconn, hacyclic, hloop, hpar⟩
    exact ⟨⟨M.bondGraph_connected hpath hne hconn, hacyclic⟩, hloop, hpar⟩
  · rintro ⟨htree, hloop, hpar⟩
    exact ⟨htree.connected.nonempty,
      M.isOvConnected_of_bondGraph_connected htree.connected,
      htree.isAcyclic, hloop, hpar⟩

/-! ## Counting the bonds of a tree -/

/-- A bond is oriented from the atom at its bottom-side port to the atom at
its top-side port. -/
theorem parentVia_bondAtoms (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (e : M.BondEdge) :
    M.ParentVia e.1 (M.portAtom (M.bondPortOnSide hpath e.2 .bottom))
      (M.portAtom (M.bondPortOnSide hpath e.2 .top)) := by
  refine ⟨e.2, ?_, ?_⟩
  · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨M.bondPortOnSide hpath e.2 .bottom, rfl,
        (M.bondPortOnSide_spec hpath e.2 .bottom).2,
        (M.bondPortOnSide_spec hpath e.2 .bottom).1⟩
  · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨M.bondPortOnSide hpath e.2 .top, rfl,
        (M.bondPortOnSide_spec hpath e.2 .top).2,
        (M.bondPortOnSide_spec hpath e.2 .top).1⟩

/-- Without loop bonds the two atoms of a bond are distinct. -/
theorem bondAtoms_ne (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hloop : M.NoLoopBond) (e : M.BondEdge) :
    M.portAtom (M.bondPortOnSide hpath e.2 .bottom) ≠
      M.portAtom (M.bondPortOnSide hpath e.2 .top) := by
  intro hEq
  refine hloop e.1 (M.portAtom (M.bondPortOnSide hpath e.2 .bottom))
    (Or.inl ?_)
  have hvia := M.parentVia_bondAtoms hpath e
  rw [← hEq] at hvia
  exact hvia

/-- The edge of the bond graph carried by a bond. -/
noncomputable def graphEdgeOfBond (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hloop : M.NoLoopBond) (e : M.BondEdge) :
    M.bondGraph.edgeSet :=
  ⟨s(M.portAtom (M.bondPortOnSide hpath e.2 .bottom),
      M.portAtom (M.bondPortOnSide hpath e.2 .top)),
    M.bondGraph.mem_edgeSet.mpr
      ((M.bondGraph_adj_iff _ _).mpr
        ⟨M.bondAtoms_ne hpath hloop e, e.1,
          Or.inl (M.parentVia_bondAtoms hpath e)⟩)⟩

/-- Without loop or parallel bonds, distinct bonds carry distinct edges of the
bond graph. -/
theorem graphEdgeOfBond_injective (hpath : M.LinePathWellFormed)
    (hloop : M.NoLoopBond) (hpar : M.NoParallelBonds) :
    Function.Injective (M.graphEdgeOfBond hpath hloop) := by
  intro e f hef
  have hpair : s(M.portAtom (M.bondPortOnSide hpath e.2 .bottom),
      M.portAtom (M.bondPortOnSide hpath e.2 .top)) =
    s(M.portAtom (M.bondPortOnSide hpath f.2 .bottom),
      M.portAtom (M.bondPortOnSide hpath f.2 .top)) := congrArg Subtype.val hef
  refine Subtype.ext (hpar e.1 f.1 _ _
    (Or.inl (M.parentVia_bondAtoms hpath e)) ?_)
  rcases Sym2.eq_iff.mp hpair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
    exact Or.inl (M.parentVia_bondAtoms hpath f)
  · rw [h₁, h₂]
    exact Or.inr (M.parentVia_bondAtoms hpath f)

/-- Without loop or parallel bonds the molecule has no more bonds than its
bond graph has edges. -/
theorem bondCount_le_card_edgeSet (hpath : M.LinePathWellFormed)
    (hloop : M.NoLoopBond) (hpar : M.NoParallelBonds) :
    M.stateBondCount Finset.univ ≤ Nat.card M.bondGraph.edgeSet := by
  rw [← M.treeCountCardBondEdge]
  exact Nat.card_le_card_of_injective _
    (M.graphEdgeOfBond_injective hpath hloop hpar)

/-! ## Equality holds exactly for a tree -/

/-- If the molecule has as many bonds as its bond graph has edges, then every
bond is the chosen bond of a simple-graph edge. -/
theorem bondOfGraphEdge_surjective (hpath : M.LinePathWellFormed)
    (hcount : M.stateBondCount Finset.univ ≤ Nat.card M.bondGraph.edgeSet) :
    Function.Surjective M.bondOfGraphEdge := by
  refine (Function.Injective.bijective_of_nat_card_le
    (M.bondOfGraphEdge_injective hpath) ?_).2
  rw [M.treeCountCardBondEdge]
  exact hcount

/-- **Proposition 12.2(3), the tree input.**  For an ov-connected molecule
`|M| ≤ #bond + 1`, with equality exactly when the molecule is a tree. -/
theorem bondCount_add_one_eq_card_iff_isTree (hpath : M.LinePathWellFormed)
    (hconn : M.IsOvConnected Finset.univ) :
    M.stateBondCount Finset.univ + 1 = (Finset.univ : Finset M.Atom).card ↔
      M.IsTreeMolecule := by
  constructor
  · intro hEq
    have hcardAtom :
        Nat.card M.Atom = (Finset.univ : Finset M.Atom).card := by
      rw [Nat.card_eq_fintype_card, Finset.card_univ]
    have hpos : 0 < (Finset.univ : Finset M.Atom).card := by omega
    obtain ⟨a, _⟩ := Finset.card_pos.mp hpos
    have hne : Nonempty M.Atom := ⟨a⟩
    have hconnG := M.bondGraph_connected hpath hne hconn
    have hvert := hconnG.card_vert_le_card_edgeSet_add_one
    have hedges := M.card_edgeSet_le_bondCount hpath
    rw [hcardAtom] at hvert
    have hEdgeCard :
        Nat.card M.bondGraph.edgeSet + 1 = Nat.card M.Atom := by
      rw [hcardAtom]
      omega
    have htree : M.bondGraph.IsTree :=
      SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconnG, hEdgeCard⟩
    have hcount : M.stateBondCount Finset.univ ≤
        Nat.card M.bondGraph.edgeSet := by
      omega
    have hsurj := M.bondOfGraphEdge_surjective hpath hcount
    have hloop : M.NoLoopBond := by
      intro e a hloopBond
      obtain ⟨z, hz⟩ := hsurj ⟨e, M.edgeForm_eq_bond_of_bondBetween hloopBond⟩
      have hcarry := M.carriesPair_bondOfGraphEdge z
      rw [hz] at hcarry
      have hzpair : z.1 = s(a, a) :=
        M.eq_of_carriesPair hpath z.1 s(a, a) hcarry
          (M.carriesPair_of_bondBetween hloopBond)
      have hmem : M.bondGraph.Adj a a :=
        M.bondGraph.mem_edgeSet.mp (hzpair ▸ z.2)
      exact ((M.bondGraph_adj_iff a a).mp hmem).1 rfl
    have hpar : M.NoParallelBonds := by
      intro e f a b he hf
      obtain ⟨z, hz⟩ := hsurj ⟨e, M.edgeForm_eq_bond_of_bondBetween he⟩
      obtain ⟨w, hw⟩ := hsurj ⟨f, M.edgeForm_eq_bond_of_bondBetween hf⟩
      have hcarryz := M.carriesPair_bondOfGraphEdge z
      have hcarryw := M.carriesPair_bondOfGraphEdge w
      rw [hz] at hcarryz
      rw [hw] at hcarryw
      have hzpair : z.1 = s(a, b) :=
        M.eq_of_carriesPair hpath z.1 s(a, b) hcarryz
          (M.carriesPair_of_bondBetween he)
      have hwpair : w.1 = s(a, b) :=
        M.eq_of_carriesPair hpath w.1 s(a, b) hcarryw
          (M.carriesPair_of_bondBetween hf)
      have hzw : z = w := Subtype.ext (hzpair.trans hwpair.symm)
      have := hz.symm.trans (hzw ▸ hw)
      exact congrArg Subtype.val this
    exact ⟨hne, hconn, htree.isAcyclic, hloop, hpar⟩
  · rintro ⟨hne, _, hacyclic, hloop, hpar⟩
    have hconnG := M.bondGraph_connected hpath hne hconn
    have htree : M.bondGraph.IsTree := ⟨hconnG, hacyclic⟩
    have hEdgeCard :=
      (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    have hle := M.card_edgeSet_le_bondCount hpath
    have hge := M.bondCount_le_card_edgeSet hpath hloop hpar
    have hcardAtom :
        Nat.card M.Atom = (Finset.univ : Finset M.Atom).card := by
      rw [Nat.card_eq_fintype_card, Finset.card_univ]
    omega

/-! ## The paper's own phrasing -/

/-- **Proposition 12.2(3), the tree input, as printed.**  "Since `M` is
connected, we know `|M| − #bond ≤ 1`", over the integers. -/
theorem card_sub_bondCount_le_one (hpath : M.LinePathWellFormed)
    (hconn : M.IsOvConnected Finset.univ) :
    ((Finset.univ : Finset M.Atom).card : ℤ) -
      (M.stateBondCount Finset.univ : ℤ) ≤ 1 := by
  have h := M.card_le_bondCount_add_one hpath hconn
  omega

/-- **Proposition 12.2(3), the tree input, as printed.**  "with equality if and
only if `M` is a tree", over the integers. -/
theorem card_sub_bondCount_eq_one_iff_isTree (hpath : M.LinePathWellFormed)
    (hconn : M.IsOvConnected Finset.univ) :
    ((Finset.univ : Finset M.Atom).card : ℤ) -
        (M.stateBondCount Finset.univ : ℤ) = 1 ↔ M.IsTreeMolecule := by
  rw [← M.bondCount_add_one_eq_card_iff_isTree hpath hconn]
  omega

end RawIncidence

end Boltzmann.Molecule
