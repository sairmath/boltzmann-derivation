module

public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction
public import Boltzmann.Molecule.ComponentRestrictionDeletedClusters
public import Boltzmann.Molecule.DeletedClusterGraphComponents

/-!
# The graph carrying Proposition 7.2's collision count

Proposition 7.2's Part 1 bounds the collisions of a cluster by its particle
lines plus its recollisions.  The source's argument runs on a graph this
development did not have: its vertices are the particle lines and its edges are
the collisions.  On that graph a collision structure free of recollisions is a
tree, so collisions number one fewer than lines, and each recollision adds one.

This file builds that graph.  The existing auxiliary multigraph of Definition
3.11 is a different one -- vertices the all-`O`-deleted clusters, edges the
`O`-atoms -- and the cluster multigraph used for the recollision number is a
third, with `C`-atoms as vertices and bonds as edges.  Definition 3.13's excess
identity is about the third, which is why it bounds collisions against bonds
rather than against lines.

## What makes the construction work

Every atom carries exactly two bottom ports, and the line-path condition forces
the two lines reached through them to be distinct.  Both facts are already in
the development, so an atom determines an unordered pair of distinct lines with
no further hypotheses, and that pair is the edge's endpoint pair.

The choice of bottom-port presentation is classical, exactly as in the
Definition-3.11 construction, and the endpoints are independent of it in the
same sense: the pair is unordered.

## What this does and does not give

The circuit rank of a finite multigraph is `#edges - #vertices + #components` by
definition, so on this graph it reads

```text
  #collisions = #lines - #components + (circuit rank).
```

That identity is proved below, together with the bound by `#lines - 1 + circuit
rank` that it gives when the graph has at least one component.  That is the
shape of the source's `Lambda + Gamma`.

What is *not* supplied is a bound on this graph's circuit rank.  The development
carries a recollision number, but it is the circuit rank of the bond multigraph,
a different graph, and no comparison between the two is proved here or
elsewhere.  Until that comparison exists, the collision count is bounded by the
line count only up to an unbounded quantity, and the chain to fibre finiteness
stays open at that point.

Nothing here claims Proposition 7.2 or any part of it.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

namespace RawIncidence

variable (M : RawIncidence)

/-- The unordered pair of particle lines joined by a collision.

The two bottom ports of the atom reach two lines, and the line-path condition
makes them distinct. -/
noncomputable def lineEndpoints (hbottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) : Sym2 M.Line :=
  s(M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom).first),
    M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom).second))

/-- **The line/collision multigraph.**

Vertices are the particle lines, edges are the atoms, and an atom joins the two
lines its bottom ports reach.  This is the graph on which the source's
collision count is a tree count. -/
noncomputable def lineCollisionGraph (hbottom : M.AtomsHaveTwoBottomPorts) :
    FiniteUndirectedMultigraph M.Line M.Atom where
  endpoints := M.lineEndpoints hbottom

/-- The graph has no loops: a collision joins two distinct lines. -/
theorem lineEndpoints_not_isDiag (hpath : M.LinePathWellFormed)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    ¬ (M.lineEndpoints hbottom atom).IsDiag := by
  simp only [lineEndpoints, Sym2.mk_isDiag_iff]
  exact BottomPortPair.lineOfPortEdge_ne hpath (M.bottomPortPair hbottom atom)

/-- **The collision count identity.**

On the line/collision graph the circuit rank is, by definition,
`#collisions - #lines + #components`.  Read the other way it expresses the
number of collisions. -/
theorem card_atom_eq_of_lineCollisionGraph
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    (Fintype.card M.Atom : ℤ) =
      (Fintype.card M.Line : ℤ) -
        (Fintype.card (M.lineCollisionGraph hbottom).Component : ℤ) +
        (M.lineCollisionGraph hbottom).circuitRank := by
  simp only [FiniteUndirectedMultigraph.circuitRank]
  ring

/-- **The shape of the source's `Lambda + Gamma`.**

With at least one component, the collisions number at most one fewer than the
lines, plus the circuit rank.

The circuit rank appearing here is that of *this* graph.
`card_atom_le_card_line_add_circuitRank` below rewrites it as the rank of the
raw atom/bond graph, with no extra hypothesis.  Neither rank is the
development's recollision number, which lives on the per-layer, per-cluster
`C`-skeleton bond multigraph. -/
theorem card_atom_le_of_lineCollisionGraph
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (hcomponent : 1 ≤ Fintype.card (M.lineCollisionGraph hbottom).Component) :
    (Fintype.card M.Atom : ℤ) ≤
      (Fintype.card M.Line : ℤ) - 1 +
        (M.lineCollisionGraph hbottom).circuitRank := by
  have hid := M.card_atom_eq_of_lineCollisionGraph hbottom
  have hcomp : (1 : ℤ) ≤
      (Fintype.card (M.lineCollisionGraph hbottom).Component : ℤ) := by
    exact_mod_cast hcomponent
  omega

/-! ## Comparing the two circuit ranks -/

/-- The counting relation between bonds, collisions and lines.

A bond is a `C`-skeleton edge: a segment of a particle line joining two
consecutive collisions on it.  So the bonds carried by a line are one fewer than
its collisions, and summing over lines gives `#bonds = (total incidences) -
#lines`.  Each collision lies on exactly two lines, so the total incidence count
is `2 * #collisions`.

Both halves are now theorems for the raw bond count, but the relation as stated
here is *false* in the presence of empty ends: a line whose bottom end is empty
carries no atom and no bond, yet still counts as a line.  The corrected identity
is `card_bondEdges_add_card_line`, which differs from this predicate by exactly
the number of empty ends; `bondLineCount_bondEdges` recovers this predicate when
there are none.

It is kept as a predicate because it is the shape the circuit-rank comparison
below consumes, and because a caller may supply a bond count other than the raw
one. -/
def BondLineCount (M : RawIncidence) (bondCount : ℕ) : Prop :=
  bondCount + Fintype.card M.Line = 2 * Fintype.card M.Atom

/-- **The two circuit ranks differ only by their component counts.**

The bond multigraph has the collisions as vertices and the bonds as edges; the
line/collision graph has the lines as vertices and the collisions as edges.
Under the counting relation, their circuit ranks differ by exactly the
difference of their component counts.

This is the comparison the collision bound was waiting on, reduced to its
arithmetic core.  What it shows is that the two ranks are *equal* whenever the
two graphs have equally many components -- so the remaining question is a
connectivity question, not a counting one.

The counting relation and the component comparison are both hypotheses.  Neither
is proved here, and this theorem asserts nothing about whether they hold for the
development's definitions. -/
theorem circuitRank_bond_sub_line (M : RawIncidence)
    (bondCount bondComponents lineComponents : ℕ)
    (hcount : M.BondLineCount bondCount) :
    ((bondCount : ℤ) - (Fintype.card M.Atom : ℤ) + (bondComponents : ℤ)) -
        ((Fintype.card M.Atom : ℤ) - (Fintype.card M.Line : ℤ) +
          (lineComponents : ℤ)) =
      (bondComponents : ℤ) - (lineComponents : ℤ) := by
  unfold RawIncidence.BondLineCount at hcount
  have hcast : (bondCount : ℤ) + (Fintype.card M.Line : ℤ) =
      2 * (Fintype.card M.Atom : ℤ) := by exact_mod_cast hcount
  omega

/-- The equality case, stated for use: equal component counts make the ranks
equal. -/
theorem circuitRank_bond_eq_line_of_components (M : RawIncidence)
    (bondCount components : ℕ) (hcount : M.BondLineCount bondCount) :
    (bondCount : ℤ) - (Fintype.card M.Atom : ℤ) + (components : ℤ) =
      (Fintype.card M.Atom : ℤ) - (Fintype.card M.Line : ℤ) +
        (components : ℤ) := by
  have h := M.circuitRank_bond_sub_line bondCount components components hcount
  omega

/-! ## A line carries one more edge than it carries atoms -/

/-- **Each line is a path, counted.**

The line-path certificate presents a nonempty line as a traversal with nodup
edges and nodup atoms whose edge set is exactly the line's.  A path with `k`
atoms has `k + 1` edges, which the development already proves for traversals, so
the line's edge count exceeds its atom count by one.

This is the raw-edge form of the second half behind `BondLineCount`, and it is
what `card_bondEdges_add_card_line` below turns into the raw bond count.  The
`C`-skeleton form, where the bonds join consecutive *retained* collisions after
the `O`-atoms are deleted, is a different statement and is not proved here. -/
theorem card_edgesOfLine_eq_card_atoms_add_one (M : RawIncidence)
    {line : M.Line} {bottom top : M.Edge} {startAtom : M.Atom}
    (walk : M.LineTraversal bottom startAtom top)
    (hedges : walk.edges.Nodup) (hatoms : walk.atoms.Nodup)
    (hfinset : walk.edges.toFinset = M.edgesOfLine line) :
    (M.edgesOfLine line).card = walk.atoms.toFinset.card + 1 := by
  rw [← hfinset, List.toFinset_card_of_nodup hedges,
    List.toFinset_card_of_nodup hatoms]
  exact LineTraversal.length_edges_eq_length_atoms_add_one walk

/-! ## A collision lies on exactly two lines -/

/-- The particle lines meeting an atom. -/
def linesAtAtom (M : RawIncidence) (atom : M.Atom) : Finset M.Line :=
  (M.portsAtAtom atom).image fun port => M.lineOfEdge (M.portEdge port)

/-- The lines reached through the bottom ports of an atom. -/
def bottomLinesAtAtom (M : RawIncidence) (atom : M.Atom) : Finset M.Line :=
  (M.bottomPortsAt atom).image fun port => M.lineOfEdge (M.portEdge port)

/-- The lines reached through the top ports of an atom. -/
def topLinesAtAtom (M : RawIncidence) (atom : M.Atom) : Finset M.Line :=
  (M.topPortsAt atom).image fun port => M.lineOfEdge (M.portEdge port)

theorem linesAtAtom_eq_union (M : RawIncidence) (atom : M.Atom) :
    M.linesAtAtom atom =
      M.bottomLinesAtAtom atom ∪ M.topLinesAtAtom atom := by
  classical
  unfold linesAtAtom bottomLinesAtAtom topLinesAtAtom
  rw [← Finset.image_union]
  congr 1
  ext port
  simp only [RawIncidence.mem_portsAtAtom, Finset.mem_union,
    RawIncidence.bottomPortsAt, RawIncidence.topPortsAt,
    RawIncidence.mem_portsAtAtomOnSide]
  constructor
  · intro hp
    cases hside : M.portSide port with
    | bottom => exact Or.inl ⟨hp, rfl⟩
    | top => exact Or.inr ⟨hp, rfl⟩
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp

/-- The two bottom ports reach two distinct lines. -/
theorem card_bottomLinesAtAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) : (M.bottomLinesAtAtom atom).card = 2 := by
  classical
  have hpair := M.bottomPortPair hbottom atom
  unfold bottomLinesAtAtom
  rw [hpair.exact_ports, Finset.image_insert, Finset.image_singleton,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  simp only [Finset.mem_singleton]
  exact BottomPortPair.lineOfPortEdge_ne hpath hpair

/-- Each bottom line is also reached from the top, because the line continues
through the atom. -/
theorem bottomLinesAtAtom_subset_topLinesAtAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (atom : M.Atom) :
    M.bottomLinesAtAtom atom ⊆ M.topLinesAtAtom atom := by
  classical
  intro line hline
  obtain ⟨port, hport, rfl⟩ := Finset.mem_image.mp hline
  obtain ⟨upper, hserial⟩ := hpath.exists_serialAt_portEdge hport
  obtain ⟨topPort, htopPort, htopEdge⟩ := hserial.2.1
  refine Finset.mem_image.mpr ⟨topPort, htopPort, ?_⟩
  rw [htopEdge]
  exact hserial.2.2.symm

/-- **A collision lies on exactly two particle lines.**

The two bottom ports reach two distinct lines, and each of them continues
through the atom to a top port, so the top ports reach no others.  This is the
first half behind `BondLineCount`. -/
theorem card_linesAtAtom (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) : (M.linesAtAtom atom).card = 2 := by
  classical
  have hbot : (M.bottomLinesAtAtom atom).card = 2 :=
    M.card_bottomLinesAtAtom hpath hbottom atom
  have hsub : M.bottomLinesAtAtom atom ⊆ M.topLinesAtAtom atom :=
    M.bottomLinesAtAtom_subset_topLinesAtAtom hpath atom
  have htopcard : (M.topLinesAtAtom atom).card ≤ 2 := by
    unfold topLinesAtAtom
    refine le_trans (Finset.card_image_le) ?_
    exact le_of_eq (htop atom)
  have heq : M.topLinesAtAtom atom = M.bottomLinesAtAtom atom :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rw [M.linesAtAtom_eq_union, heq, Finset.union_self]
  exact hbot

/-! ## Double counting the line/collision incidences -/

/-- The collisions lying on a particle line. -/
def atomsOnLine (M : RawIncidence) (line : M.Line) : Finset M.Atom :=
  Finset.univ.filter fun atom => line ∈ M.linesAtAtom atom

@[simp] theorem mem_atomsOnLine (M : RawIncidence) (line : M.Line)
    (atom : M.Atom) : atom ∈ M.atomsOnLine line ↔ M.AtomOnLine atom line := by
  simp only [atomsOnLine, Finset.mem_filter, Finset.mem_univ, true_and,
    linesAtAtom, Finset.mem_image, M.mem_portsAtAtom, RawIncidence.AtomOnLine]

/-- Counting the incidences by collision and by line agrees. -/
theorem sum_card_linesAtAtom (M : RawIncidence) :
    (∑ atom : M.Atom, (M.linesAtAtom atom).card) =
      ∑ line : M.Line, (M.atomsOnLine line).card := by
  classical
  have hleft : ∀ atom : M.Atom, (M.linesAtAtom atom).card =
      ∑ line : M.Line, if line ∈ M.linesAtAtom atom then 1 else 0 := by
    intro atom
    rw [Finset.sum_boole]
    congr 1
    simp
  have hright : ∀ line : M.Line, (M.atomsOnLine line).card =
      ∑ atom : M.Atom, if line ∈ M.linesAtAtom atom then 1 else 0 := by
    intro line
    rw [Finset.sum_boole]
    rfl
  simp only [hleft, hright]
  exact Finset.sum_comm

/-- **The incidence count.**

Every collision lies on exactly two lines, so the total number of
line/collision incidences is twice the number of collisions.

This is one of the two halves of `BondLineCount`, and it is now a theorem rather
than an assumption. -/
theorem sum_card_atomsOnLine_eq_two_mul (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    (∑ line : M.Line, (M.atomsOnLine line).card) =
      2 * Fintype.card M.Atom := by
  classical
  rw [← M.sum_card_linesAtAtom]
  rw [Finset.sum_congr rfl fun atom _ =>
    M.card_linesAtAtom hpath htop hbottom atom]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]


/-! ## Every atom on a line is visited by its traversal -/

/-- An end edge carries at most one port. -/
theorem card_portsOfEdge_le_one_of_mem_endEdges (M : RawIncidence)
    (h : M.LinePathWellFormed) {edge : M.Edge} (hend : edge ∈ M.endEdges) :
    (M.portsOfEdge edge).card ≤ 1 := by
  rcases (M.mem_endEdges edge).mp hend with hform | hform | hform
  · exact le_of_eq (h.nonemptyEndArity edge .free hform)
  · exact le_of_eq (h.nonemptyEndArity edge .fixed hform)
  · rw [h.emptyEndArity edge hform]
    omega

/-- Two distinct ports cannot sit on an edge that carries at most one. -/
theorem not_two_ports_of_card_le_one (M : RawIncidence) {edge : M.Edge}
    {p q : M.Port} (hcard : (M.portsOfEdge edge).card ≤ 1)
    (hp : M.portEdge p = edge) (hq : M.portEdge q = edge) (hne : p ≠ q) :
    False := by
  classical
  have hsub : ({p, q} : Finset M.Port) ⊆ M.portsOfEdge edge := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (M.mem_portsOfEdge edge _).mpr hp
    · exact (M.mem_portsOfEdge edge _).mpr hq
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hle
  omega

/-- Each edge carries at most one port on each side. -/
theorem card_portsOfEdgeOnSide_le_one (M : RawIncidence)
    (h : M.LinePathWellFormed) (edge : M.Edge) (side : Side) :
    (M.portsOfEdgeOnSide edge side).card ≤ 1 := by
  classical
  by_cases hbond : M.edgeForm edge = .bond
  · cases side with
    | bottom => exact le_of_eq (h.bondOrientation.bottomPort_card edge hbond)
    | top => exact le_of_eq (h.bondOrientation.topPort_card edge hbond)
  · have hsub : M.portsOfEdgeOnSide edge side ⊆ M.portsOfEdge edge := by
      intro x hx
      rw [M.mem_portsOfEdgeOnSide] at hx
      exact (M.mem_portsOfEdge edge x).mpr hx.1
    have hend : edge ∈ M.endEdges := by
      rw [M.mem_endEdges]
      cases hform : M.edgeForm edge with
      | bond => exact absurd hform hbond
      | nonemptyEnd status =>
          cases status with
          | free => exact Or.inl rfl
          | fixed => exact Or.inr (Or.inl rfl)
      | emptyEnd => exact Or.inr (Or.inr rfl)
    exact le_trans (Finset.card_le_card hsub)
      (M.card_portsOfEdge_le_one_of_mem_endEdges h hend)

/-- The port of an edge on a given side is unique when it exists. -/
theorem port_eq_of_portEdge_of_portSide (M : RawIncidence)
    (h : M.LinePathWellFormed) {edge : M.Edge} {side : Side} {p q : M.Port}
    (hp : M.portEdge p = edge) (hps : M.portSide p = side)
    (hq : M.portEdge q = edge) (hqs : M.portSide q = side) : p = q :=
  Finset.card_le_one.mp (M.card_portsOfEdgeOnSide_le_one h edge side) p
    ((M.mem_portsOfEdgeOnSide edge side p).mpr ⟨hp, hps⟩) q
    ((M.mem_portsOfEdgeOnSide edge side q).mpr ⟨hq, hqs⟩)

/-- A traversal begins with a bottom port of its first atom on its first edge. -/
theorem LineTraversal.exists_bottom_port {M : RawIncidence}
    {incoming top : M.Edge} {atom : M.Atom}
    (walk : M.LineTraversal incoming atom top) :
    ∃ p : M.Port, M.portAtom p = atom ∧ M.portSide p = .bottom ∧
      M.portEdge p = incoming := by
  cases walk with
  | finish serial => exact (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
  | step serial _ _ => exact (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1

/-- **A traversal visits every atom incident to one of its edges.**

The only exception is a port on the top side of the traversal's first edge:
that port sits at the atom immediately below the traversal, which the traversal
does not reach.  At the bottom end of a line no such port exists, so the
exception is empty there. -/
theorem LineTraversal.portAtom_mem_atoms {M : RawIncidence}
    (h : M.LinePathWellFormed) {incoming top : M.Edge} {startAtom : M.Atom}
    (walk : M.LineTraversal incoming startAtom top) :
    (M.portsOfEdge top).card ≤ 1 →
      ∀ port : M.Port, M.portEdge port ∈ walk.edges →
        (M.portSide port = .bottom ∨ M.portEdge port ≠ incoming) →
        M.portAtom port ∈ walk.atoms := by
  induction walk with
  | @finish incoming top atom serial =>
      intro htop port hedge hguard
      simp only [LineTraversal.edges, List.mem_cons, List.not_mem_nil,
        or_false] at hedge
      simp only [LineTraversal.atoms, List.mem_cons, List.not_mem_nil, or_false]
      obtain ⟨pb, hbAtom, hbSide, hbEdge⟩ :=
        (M.edgeAtAtomOnSide_iff atom .bottom incoming).mp serial.1
      obtain ⟨pt, htAtom, htSide, htEdge⟩ :=
        (M.edgeAtAtomOnSide_iff atom .top top).mp serial.2.1
      by_cases hinc : M.portEdge port = incoming
      · have hside : M.portSide port = Side.bottom := by
          rcases hguard with hs | hne
          · exact hs
          · exact absurd hinc hne
        have hEq : port = pb :=
          M.port_eq_of_portEdge_of_portSide h hinc hside hbEdge hbSide
        rw [hEq, hbAtom]
      · have htopEdge : M.portEdge port = top := by
          rcases hedge with hi | ht
          · exact absurd hi hinc
          · exact ht
        by_cases hside : M.portSide port = Side.bottom
        · exfalso
          refine M.not_two_ports_of_card_le_one htop htopEdge htEdge ?_
          intro hEq
          rw [hEq, htSide] at hside
          simp at hside
        · have hside' : M.portSide port = Side.top := by
            cases hs : M.portSide port with
            | bottom => exact absurd hs hside
            | top => rfl
          have hEq : port = pt :=
            M.port_eq_of_portEdge_of_portSide h htopEdge hside' htEdge htSide
          rw [hEq, htAtom]
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro htop port hedge hguard
      simp only [LineTraversal.edges, List.mem_cons] at hedge
      simp only [LineTraversal.atoms, List.mem_cons]
      obtain ⟨pb, hbAtom, hbSide, hbEdge⟩ :=
        (M.edgeAtAtomOnSide_iff child .bottom incoming).mp serial.1
      by_cases hinc : M.portEdge port = incoming
      · have hside : M.portSide port = Side.bottom := by
          rcases hguard with hs | hne
          · exact hs
          · exact absurd hinc hne
        have hEq : port = pb :=
          M.port_eq_of_portEdge_of_portSide h hinc hside hbEdge hbSide
        exact Or.inl (by rw [hEq, hbAtom])
      · have hrest : M.portEdge port ∈ rest.edges := by
          rcases hedge with hi | hr
          · exact absurd hi hinc
          · exact hr
        by_cases hside : M.portSide port = Side.bottom
        · exact Or.inr (ih htop port hrest (Or.inl hside))
        · have hside' : M.portSide port = Side.top := by
            cases hs : M.portSide port with
            | bottom => exact absurd hs hside
            | top => rfl
          by_cases hb : M.portEdge port = bond
          · obtain ⟨_, pt, _, _, _, htAtom, htSide, htEdge⟩ :=
              M.exists_ports_of_parentVia parentVia
            have hEq : port = pt :=
              M.port_eq_of_portEdge_of_portSide h hb hside' htEdge htSide
            exact Or.inl (by rw [hEq, htAtom])
          · exact Or.inr (ih htop port hrest (Or.inr hb))



/-- An empty line carries no atoms. -/
theorem atomsOnLine_eq_empty_of_bottom_emptyEnd (M : RawIncidence)
    (h : M.LinePathWellFormed) (line : M.Line)
    (hempty : M.edgeForm (h.lineEnds.bottomEndOf line).1 = .emptyEnd) :
    M.atomsOnLine line = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem fun atom hatom => ?_
  rw [M.mem_atomsOnLine] at hatom
  obtain ⟨port, _, hportLine⟩ := hatom
  have hmem : M.portEdge port ∈ M.edgesOfLine line :=
    (M.mem_edgesOfLine line _).mpr hportLine
  rw [h.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty,
    Finset.mem_singleton] at hmem
  have hport : port ∈ M.portsOfEdge (h.lineEnds.bottomEndOf line).1 :=
    (M.mem_portsOfEdge _ port).mpr hmem
  rw [M.portsOfEdge_eq_empty_of_emptyEnd h.emptyEndArity hempty] at hport
  simp at hport

/-- **A line's traversal reaches every atom on the line.**

This is the direction that bounds the atoms: it says the traversal misses
nothing, so the atoms on a line are no more numerous than its traversal's
atoms. -/
theorem atomsOnLine_subset_traversal_atoms (M : RawIncidence)
    (h : M.LinePathWellFormed) (line : M.Line) {startAtom : M.Atom}
    (walk : M.LineTraversal (h.lineEnds.bottomEndOf line).1 startAtom
      (h.lineEnds.topEndOf line).1)
    (hfinset : walk.edges.toFinset = M.edgesOfLine line) :
    M.atomsOnLine line ⊆ walk.atoms.toFinset := by
  classical
  have htop := M.card_portsOfEdge_le_one_of_mem_endEdges h
    (((M.isTopEnd_iff _).mp (h.lineEnds.topEndOf line).2).1)
  have hbot := M.card_portsOfEdge_le_one_of_mem_endEdges h
    (((M.isBottomEnd_iff _).mp (h.lineEnds.bottomEndOf line).2).1)
  obtain ⟨pb, _, hbSide, hbEdge⟩ := walk.exists_bottom_port
  intro atom hatom
  rw [M.mem_atomsOnLine] at hatom
  obtain ⟨port, hportAtom, hportLine⟩ := hatom
  have hmem : M.portEdge port ∈ walk.edges := by
    rw [← List.mem_toFinset, hfinset, M.mem_edgesOfLine]
    exact hportLine
  have hguard : M.portSide port = Side.bottom ∨
      M.portEdge port ≠ (h.lineEnds.bottomEndOf line).1 := by
    by_cases hside : M.portSide port = Side.bottom
    · exact Or.inl hside
    · refine Or.inr fun hEq => ?_
      have hside' : M.portSide port = Side.top := by
        cases hs : M.portSide port with
        | bottom => exact absurd hs hside
        | top => rfl
      refine M.not_two_ports_of_card_le_one hbot hEq hbEdge ?_
      intro hEq2
      rw [hEq2, hbSide] at hside'
      simp at hside'
  rw [List.mem_toFinset, ← hportAtom]
  exact walk.portAtom_mem_atoms h htop port hmem hguard

/-- **A line carries one more edge than it carries atoms.**

The inequality holds for every line, empty or not: an empty line owns exactly
its one empty end and no atom. -/
theorem card_atomsOnLine_add_one_le_card_edgesOfLine (M : RawIncidence)
    (h : M.LinePathWellFormed) (line : M.Line) :
    (M.atomsOnLine line).card + 1 ≤ (M.edgesOfLine line).card := by
  classical
  by_cases hempty : M.edgeForm (h.lineEnds.bottomEndOf line).1 = .emptyEnd
  · rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd h line hempty,
      h.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty]
    simp
  · obtain ⟨_, startAtom, walk, hedges, hatoms, hfinset⟩ :=
      h.exists_traversal_of_bottom_not_emptyEnd line hempty
    have hsub := Finset.card_le_card
      (M.atomsOnLine_subset_traversal_atoms h line walk hfinset)
    have hcard := M.card_edgesOfLine_eq_card_atoms_add_one walk hedges hatoms
      hfinset
    omega

/-- The edges are partitioned by the line that owns them. -/
theorem sum_card_edgesOfLine (M : RawIncidence) :
    (∑ line : M.Line, (M.edgesOfLine line).card) = Fintype.card M.Edge := by
  classical
  symm
  rw [← Finset.card_univ]
  exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _

/-- **Twice the atoms plus the lines is at most the edges.**

Each line owns one more edge than it carries atoms, and each atom lies on
exactly two lines.  Summing the first over all lines and using the second to
evaluate the total gives the bound.

This is the structural inequality the collision bound needs: it turns a count
of collisions into a count of edges. -/
theorem two_mul_card_atom_add_card_line_le_card_edge (M : RawIncidence)
    (h : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    2 * Fintype.card M.Atom + Fintype.card M.Line ≤ Fintype.card M.Edge := by
  classical
  have hsum : (∑ line : M.Line, ((M.atomsOnLine line).card + 1)) ≤
      ∑ line : M.Line, (M.edgesOfLine line).card :=
    Finset.sum_le_sum fun line _ =>
      M.card_atomsOnLine_add_one_le_card_edgesOfLine h line
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.mul_one, M.sum_card_atomsOnLine_eq_two_mul h htop hbottom,
    M.sum_card_edgesOfLine] at hsum
  exact hsum


/-! ## The exact edge count -/

/-- Every atom of a traversal carries a port on one of its edges. -/
theorem LineTraversal.exists_port_of_mem_atoms {M : RawIncidence}
    {incoming top : M.Edge} {startAtom : M.Atom}
    (walk : M.LineTraversal incoming startAtom top) :
    ∀ a ∈ walk.atoms, ∃ port : M.Port, M.portAtom port = a ∧
      M.portEdge port ∈ walk.edges := by
  induction walk with
  | @finish incoming top atom serial =>
      intro a ha
      simp only [LineTraversal.atoms, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      subst ha
      obtain ⟨pb, hbAtom, _, hbEdge⟩ :=
        (M.edgeAtAtomOnSide_iff a .bottom incoming).mp serial.1
      exact ⟨pb, hbAtom, by simp [hbEdge]⟩
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro a ha
      simp only [LineTraversal.atoms, List.mem_cons] at ha
      rcases ha with rfl | ha
      · obtain ⟨pb, hbAtom, _, hbEdge⟩ :=
          (M.edgeAtAtomOnSide_iff a .bottom incoming).mp serial.1
        exact ⟨pb, hbAtom, by simp [hbEdge]⟩
      · obtain ⟨port, hp, hpe⟩ := ih a ha
        refine ⟨port, hp, ?_⟩
        simp only [LineTraversal.edges, List.mem_cons]
        exact Or.inr hpe

/-- A traversal only visits atoms on its own line. -/
theorem traversal_atoms_subset_atomsOnLine (M : RawIncidence) (line : M.Line)
    {incoming top : M.Edge} {startAtom : M.Atom}
    (walk : M.LineTraversal incoming startAtom top)
    (hfinset : walk.edges.toFinset = M.edgesOfLine line) :
    walk.atoms.toFinset ⊆ M.atomsOnLine line := by
  intro a ha
  rw [List.mem_toFinset] at ha
  obtain ⟨port, hp, hpe⟩ := walk.exists_port_of_mem_atoms a ha
  rw [M.mem_atomsOnLine]
  refine ⟨port, hp, ?_⟩
  have hmem : M.portEdge port ∈ M.edgesOfLine line := by
    rw [← hfinset, List.mem_toFinset]
    exact hpe
  exact (M.mem_edgesOfLine line _).mp hmem

/-- **A line owns exactly one more edge than it carries atoms.** -/
theorem card_edgesOfLine_eq_card_atomsOnLine_add_one (M : RawIncidence)
    (h : M.LinePathWellFormed) (line : M.Line) :
    (M.edgesOfLine line).card = (M.atomsOnLine line).card + 1 := by
  classical
  by_cases hempty : M.edgeForm (h.lineEnds.bottomEndOf line).1 = .emptyEnd
  · rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd h line hempty,
      h.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty]
    simp
  · obtain ⟨_, startAtom, walk, hedges, hatoms, hfinset⟩ :=
      h.exists_traversal_of_bottom_not_emptyEnd line hempty
    have heq : M.atomsOnLine line = walk.atoms.toFinset :=
      Finset.Subset.antisymm
        (M.atomsOnLine_subset_traversal_atoms h line walk hfinset)
        (M.traversal_atoms_subset_atomsOnLine line walk hfinset)
    rw [heq]
    exact M.card_edgesOfLine_eq_card_atoms_add_one walk hedges hatoms hfinset

/-- **The edge count, exactly.**

Every edge belongs to exactly one line, a line owns one more edge than it
carries atoms, and every atom lies on exactly two lines. -/
theorem card_edge_eq_two_mul_card_atom_add_card_line (M : RawIncidence)
    (h : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    Fintype.card M.Edge = 2 * Fintype.card M.Atom + Fintype.card M.Line := by
  classical
  rw [← M.sum_card_edgesOfLine,
    Finset.sum_congr rfl fun line _ =>
      M.card_edgesOfLine_eq_card_atomsOnLine_add_one h line,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.mul_one, M.sum_card_atomsOnLine_eq_two_mul h htop hbottom]

/-- The edges split into the bonds and the ends. -/
theorem card_edge_eq_card_bondEdges_add_card_endEdges (M : RawIncidence) :
    Fintype.card M.Edge = M.bondEdges.card + M.endEdges.card := by
  classical
  have hdisj : Disjoint M.bondEdges M.endEdges := by
    refine Finset.disjoint_left.mpr fun e he hend => ?_
    rw [M.mem_bondEdges] at he
    rw [M.mem_endEdges] at hend
    rcases hend with hform | hform | hform <;> rw [he] at hform <;>
      exact absurd hform (by simp)
  have hunion : M.bondEdges ∪ M.endEdges = Finset.univ := by
    refine Finset.eq_univ_of_forall fun e => ?_
    rw [Finset.mem_union, M.mem_bondEdges, M.mem_endEdges]
    cases hform : M.edgeForm e with
    | bond => exact Or.inl rfl
    | nonemptyEnd status =>
        cases status with
        | free => exact Or.inr (Or.inl rfl)
        | fixed => exact Or.inr (Or.inr (Or.inl rfl))
    | emptyEnd => exact Or.inr (Or.inr (Or.inr rfl))
  rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]


/-! ## Counting the ends -/

/-- Each line owns exactly one bottom end, so the bottom ends number the
lines. -/
theorem card_bottomEndEdges (M : RawIncidence) (h : M.LineEndWellFormed) :
    M.bottomEndEdges.card = Fintype.card M.Line := by
  classical
  have hfiber : M.bottomEndEdges.card =
      ∑ line : M.Line, (M.bottomEndsOfLine line).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  rw [hfiber, Finset.sum_congr rfl fun line _ => h.bottomEnd_card line,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one]

/-- Each line owns exactly one top end, so the top ends number the lines. -/
theorem card_topEndEdges (M : RawIncidence) (h : M.LineEndWellFormed) :
    M.topEndEdges.card = Fintype.card M.Line := by
  classical
  have hfiber : M.topEndEdges.card =
      ∑ line : M.Line, (M.topEndsOfLine line).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  rw [hfiber, Finset.sum_congr rfl fun line _ => h.topEnd_card line,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one]

/-- Every end is a bottom end or a top end. -/
theorem bottomEndEdges_union_topEndEdges (M : RawIncidence)
    (h : M.LinePathWellFormed) :
    M.bottomEndEdges ∪ M.topEndEdges = M.endEdges := by
  classical
  have hb : ∀ x : M.Edge, x ∈ M.bottomEndEdges ↔ x ∈ M.endEdges ∧
      (M.edgeForm x = .emptyEnd ∨
        ∃ p ∈ M.portsOfEdge x, M.portSide p = Side.bottom) :=
    fun x => M.isBottomEnd_iff x
  have ht : ∀ x : M.Edge, x ∈ M.topEndEdges ↔ x ∈ M.endEdges ∧
      (M.edgeForm x = .emptyEnd ∨
        ∃ p ∈ M.portsOfEdge x, M.portSide p = Side.top) :=
    fun x => M.isTopEnd_iff x
  ext e
  simp only [Finset.mem_union, hb, ht]
  constructor
  · rintro (⟨hend, _⟩ | ⟨hend, _⟩) <;> exact hend
  · intro hend
    by_cases hform : M.edgeForm e = .emptyEnd
    · exact Or.inl ⟨hend, Or.inl hform⟩
    · have hcard : (M.portsOfEdge e).card = 1 := by
        rcases (M.mem_endEdges e).mp hend with hf | hf | hf
        · exact h.nonemptyEndArity e .free hf
        · exact h.nonemptyEndArity e .fixed hf
        · exact absurd hf hform
      obtain ⟨port, hports⟩ := Finset.card_eq_one.mp hcard
      have hport : port ∈ M.portsOfEdge e := by
        rw [hports]
        simp
      cases hside : M.portSide port with
      | bottom => exact Or.inl ⟨hend, Or.inr ⟨port, hport, hside⟩⟩
      | top => exact Or.inr ⟨hend, Or.inr ⟨port, hport, hside⟩⟩

/-- An edge is both a bottom end and a top end exactly when it is empty. -/
theorem bottomEndEdges_inter_topEndEdges (M : RawIncidence)
    (h : M.LinePathWellFormed) :
    M.bottomEndEdges ∩ M.topEndEdges = M.emptyEndEdges := by
  classical
  have hb : ∀ x : M.Edge, x ∈ M.bottomEndEdges ↔ x ∈ M.endEdges ∧
      (M.edgeForm x = .emptyEnd ∨
        ∃ p ∈ M.portsOfEdge x, M.portSide p = Side.bottom) :=
    fun x => M.isBottomEnd_iff x
  have ht : ∀ x : M.Edge, x ∈ M.topEndEdges ↔ x ∈ M.endEdges ∧
      (M.edgeForm x = .emptyEnd ∨
        ∃ p ∈ M.portsOfEdge x, M.portSide p = Side.top) :=
    fun x => M.isTopEnd_iff x
  ext e
  simp only [Finset.mem_inter, hb, ht, M.mem_emptyEndEdges]
  constructor
  · rintro ⟨⟨hend, hb⟩, ⟨_, ht⟩⟩
    rcases hb with hform | ⟨pb, hpb, hsb⟩
    · exact hform
    rcases ht with hform | ⟨pt, hpt, hst⟩
    · exact hform
    exfalso
    have hcard : (M.portsOfEdge e).card ≤ 1 :=
      M.card_portsOfEdge_le_one_of_mem_endEdges h hend
    refine M.not_two_ports_of_card_le_one hcard
      ((M.mem_portsOfEdge e pb).mp hpb) ((M.mem_portsOfEdge e pt).mp hpt) ?_
    intro hEq
    rw [hEq, hst] at hsb
    simp at hsb
  · intro hform
    have hend : e ∈ M.endEdges := by
      rw [M.mem_endEdges]
      exact Or.inr (Or.inr hform)
    exact ⟨⟨hend, Or.inl hform⟩, ⟨hend, Or.inl hform⟩⟩

/-- **The ends number twice the lines, less the empty ends.** -/
theorem card_endEdges_add_card_emptyEndEdges (M : RawIncidence)
    (h : M.LinePathWellFormed) :
    M.endEdges.card + M.emptyEndEdges.card = 2 * Fintype.card M.Line := by
  classical
  have hkey := Finset.card_union_add_card_inter M.bottomEndEdges M.topEndEdges
  rw [M.bottomEndEdges_union_topEndEdges h, M.bottomEndEdges_inter_topEndEdges h,
    M.card_bottomEndEdges h.lineEnds, M.card_topEndEdges h.lineEnds] at hkey
  omega

/-- **The bond count.**

This is the left half of `BondLineCount`, and it is now a theorem.  It differs
from that predicate by exactly the number of empty ends: a line whose bottom end
is empty carries no atom and no bond, yet still counts as a line. -/
theorem card_bondEdges_add_card_line (M : RawIncidence)
    (h : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    M.bondEdges.card + Fintype.card M.Line =
      2 * Fintype.card M.Atom + M.emptyEndEdges.card := by
  have h1 := M.card_edge_eq_card_bondEdges_add_card_endEdges
  have h2 := M.card_edge_eq_two_mul_card_atom_add_card_line h htop hbottom
  have h3 := M.card_endEdges_add_card_emptyEndEdges h
  omega

/-- Without empty ends, the bonds satisfy the counting relation exactly. -/
theorem bondLineCount_bondEdges (M : RawIncidence) (h : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hempty : M.emptyEndEdges = ∅) : M.BondLineCount M.bondEdges.card := by
  have h1 := M.card_bondEdges_add_card_line h htop hbottom
  rw [hempty, Finset.card_empty, Nat.add_zero] at h1
  exact h1


/-! ## The atom/bond multigraph -/

/-- **The bond multigraph on all atoms.**

Vertices are the atoms, edges are the bonds, and a bond joins the atoms of its
two ports.  This is the raw counterpart of the cluster bond multigraph that
carries the recollision number, and it is the graph the line/collision graph has
to be compared with.

It is *not* that cluster multigraph: this one is global, its vertices are all
atoms rather than the `C`-atoms of one layer, and its edges are the raw bonds
rather than the `C`-skeleton bonds left after the `O`-atoms are deleted. -/
noncomputable def atomBondMultigraph (h : M.BondOrientationWellFormed) :
    FiniteUndirectedMultigraph M.Atom M.BondEdge where
  endpoints := fun bond =>
    s(M.portAtom (h.portOnSide bond .bottom),
      M.portAtom (h.portOnSide bond .top))

theorem card_bondEdge (M : RawIncidence) :
    Fintype.card M.BondEdge = M.bondEdges.card := by
  classical
  rw [Fintype.card_subtype]
  rfl

/-- **The two circuit ranks differ by the empty ends and the component counts.**

Both counting inputs are theorems now, so this comparison is unconditional.
What it leaves is a purely connectivity question. -/
theorem circuitRank_atomBond_sub_lineCollision (M : RawIncidence)
    (h : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    (M.atomBondMultigraph h.bondOrientation).circuitRank -
        (M.lineCollisionGraph hbottom).circuitRank =
      (M.emptyEndEdges.card : ℤ) +
        (Fintype.card (M.atomBondMultigraph h.bondOrientation).Component : ℤ) -
        (Fintype.card (M.lineCollisionGraph hbottom).Component : ℤ) := by
  have hcount := M.card_bondEdges_add_card_line h htop hbottom
  have hcast : (M.bondEdges.card : ℤ) + (Fintype.card M.Line : ℤ) =
      2 * (Fintype.card M.Atom : ℤ) + (M.emptyEndEdges.card : ℤ) := by
    exact_mod_cast hcount
  simp only [FiniteUndirectedMultigraph.circuitRank, M.card_bondEdge]
  omega

/-- The two ranks agree exactly when the component counts match up to the
empty ends. -/
theorem circuitRank_atomBond_eq_lineCollision (M : RawIncidence)
    (h : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (hcomponents : Fintype.card (M.lineCollisionGraph hbottom).Component =
      Fintype.card (M.atomBondMultigraph h.bondOrientation).Component +
        M.emptyEndEdges.card) :
    (M.atomBondMultigraph h.bondOrientation).circuitRank =
      (M.lineCollisionGraph hbottom).circuitRank := by
  have hdiff := M.circuitRank_atomBond_sub_lineCollision h htop hbottom
  have hcast : (Fintype.card (M.lineCollisionGraph hbottom).Component : ℤ) =
      (Fintype.card (M.atomBondMultigraph h.bondOrientation).Component : ℤ) +
        (M.emptyEndEdges.card : ℤ) := by
    exact_mod_cast hcomponents
  omega

/-! ## Lines carrying no atom are isolated -/

/-- Adjacent lines both carry the collision that joins them. -/
theorem atomsOnLine_nonempty_of_adjacent (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) {u v : M.Line}
    (hadj : (M.lineCollisionGraph hbottom).Adjacent u v) :
    (M.atomsOnLine u).Nonempty ∧ (M.atomsOnLine v).Nonempty := by
  classical
  obtain ⟨atom, hconnects⟩ := hadj
  have hmem : ∀ p : M.Port, p ∈ M.bottomPortsAt atom →
      atom ∈ M.atomsOnLine (M.lineOfEdge (M.portEdge p)) := by
    intro p hp
    rw [M.mem_atomsOnLine]
    exact ⟨p, ((M.mem_bottomPortsAt atom p).mp hp).1, rfl⟩
  have hfirst := hmem (M.bottomPortPair hbottom atom).first
    (BottomPortPair.first_mem _)
  have hsecond := hmem (M.bottomPortPair hbottom atom).second
    (BottomPortPair.second_mem _)
  have hpair : (M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom).first)
        = u ∧
      M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom).second) = v) ∨
      (M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom).first) = v ∧
        M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom).second)
          = u) := by
    have := hconnects
    unfold FiniteUndirectedMultigraph.Connects lineCollisionGraph
      lineEndpoints at this
    exact Sym2.eq_iff.mp this
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨atom, h1 ▸ hfirst⟩, ⟨atom, h2 ▸ hsecond⟩⟩
  · exact ⟨⟨atom, h2 ▸ hsecond⟩, ⟨atom, h1 ▸ hfirst⟩⟩

/-- **A line carrying no atom is alone in its component.** -/
theorem eq_of_sameComponent_of_atomsOnLine_eq_empty (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) {u v : M.Line}
    (h : (M.lineCollisionGraph hbottom).SameComponent u v) :
    M.atomsOnLine u = ∅ ∨ M.atomsOnLine v = ∅ → u = v := by
  induction h with
  | rel x y hadj =>
      intro hempty
      exfalso
      obtain ⟨hx, hy⟩ := M.atomsOnLine_nonempty_of_adjacent hbottom hadj
      rcases hempty with he | he
      · exact absurd he (Finset.nonempty_iff_ne_empty.mp hx)
      · exact absurd he (Finset.nonempty_iff_ne_empty.mp hy)
  | refl x =>
      intro _
      rfl
  | symm x y _ ih =>
      intro hempty
      exact (ih hempty.symm).symm
  | trans x y z _ _ ih₁ ih₂ =>
      intro hempty
      rcases hempty with he | he
      · have hxy := ih₁ (Or.inl he)
        have hy : M.atomsOnLine y = ∅ := by
          rw [← hxy]
          exact he
        exact hxy.trans (ih₂ (Or.inl hy))
      · have hyz := ih₂ (Or.inr he)
        have hy : M.atomsOnLine y = ∅ := by
          rw [hyz]
          exact he
        exact (ih₁ (Or.inr hy)).trans hyz

/-- Distinct lines carrying no atom lie in distinct components. -/
theorem eq_of_componentOf_eq_of_atomsOnLine_eq_empty (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) {u v : M.Line}
    (hu : M.atomsOnLine u = ∅)
    (hcomp : (M.lineCollisionGraph hbottom).componentOf u =
      (M.lineCollisionGraph hbottom).componentOf v) : u = v :=
  M.eq_of_sameComponent_of_atomsOnLine_eq_empty hbottom
    (((M.lineCollisionGraph hbottom).componentOf_eq_iff u v).mp hcomp)
    (Or.inl hu)

/-! ## The lines carrying no atom are the empty ends -/

/-- A line carrying no atom has an empty bottom end. -/
theorem bottom_emptyEnd_of_atomsOnLine_eq_empty (M : RawIncidence)
    (h : M.LinePathWellFormed) (line : M.Line)
    (hempty : M.atomsOnLine line = ∅) :
    M.edgeForm (h.lineEnds.bottomEndOf line).1 = .emptyEnd := by
  classical
  have hcard : (M.edgesOfLine line).card = 1 := by
    rw [M.card_edgesOfLine_eq_card_atomsOnLine_add_one h line, hempty]
    simp
  have hbot : (h.lineEnds.bottomEndOf line).1 ∈ M.edgesOfLine line := by
    rw [M.mem_edgesOfLine]
    exact h.lineEnds.lineOfEdge_bottomEndOf line
  have htop : (h.lineEnds.topEndOf line).1 ∈ M.edgesOfLine line := by
    rw [M.mem_edgesOfLine]
    exact h.lineEnds.lineOfEdge_topEndOf line
  have heq : (h.lineEnds.bottomEndOf line).1 = (h.lineEnds.topEndOf line).1 :=
    Finset.card_le_one.mp (le_of_eq hcard) _ hbot _ htop
  have hinter : (h.lineEnds.bottomEndOf line).1 ∈
      M.bottomEndEdges ∩ M.topEndEdges := by
    refine Finset.mem_inter.mpr ⟨(h.lineEnds.bottomEndOf line).2, ?_⟩
    rw [heq]
    exact (h.lineEnds.topEndOf line).2
  rw [M.bottomEndEdges_inter_topEndEdges h, M.mem_emptyEndEdges] at hinter
  exact hinter


/-- The lines carrying no atom. -/
def atomlessLines (M : RawIncidence) : Finset M.Line :=
  Finset.univ.filter fun line => M.atomsOnLine line = ∅

@[simp] theorem mem_atomlessLines (M : RawIncidence) (line : M.Line) :
    line ∈ M.atomlessLines ↔ M.atomsOnLine line = ∅ := by
  simp [atomlessLines]

/-- **The lines carrying no atom are counted by the empty ends.**

Each such line owns exactly one edge, which is both its bottom and its top end
and therefore empty; conversely an empty end is the bottom end of its own line,
which then carries no atom. -/
theorem card_atomlessLines (M : RawIncidence) (h : M.LinePathWellFormed) :
    M.atomlessLines.card = M.emptyEndEdges.card := by
  classical
  refine Finset.card_bij (fun line _ => (h.lineEnds.bottomEndOf line).1)
    ?_ ?_ ?_
  · intro line hline
    rw [M.mem_atomlessLines] at hline
    rw [M.mem_emptyEndEdges]
    exact M.bottom_emptyEnd_of_atomsOnLine_eq_empty h line hline
  · intro a _ b _ hEq
    have hline := congrArg M.lineOfEdge hEq
    rwa [h.lineEnds.lineOfEdge_bottomEndOf,
      h.lineEnds.lineOfEdge_bottomEndOf] at hline
  · intro e he
    rw [M.mem_emptyEndEdges] at he
    have hbot : M.IsBottomEnd e := M.emptyEnd_mem_bottomEndEdges he
    have hkey : (h.lineEnds.bottomEndOf (M.lineOfEdge e)).1 = e :=
      congrArg Subtype.val
        (h.lineEnds.bottomEndOf_lineOfEdge (⟨e, hbot⟩ : M.BottomEnd))
    refine ⟨M.lineOfEdge e, ?_, hkey⟩
    rw [M.mem_atomlessLines]
    refine M.atomsOnLine_eq_empty_of_bottom_emptyEnd h _ ?_
    rw [hkey]
    exact he


/-- The empty ends contribute one line component each. -/
theorem card_emptyEndEdges_le_card_lineComponent (M : RawIncidence)
    (h : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts) :
    M.emptyEndEdges.card ≤
      Fintype.card (M.lineCollisionGraph hbottom).Component := by
  classical
  rw [← M.card_atomlessLines h, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun line => (M.lineCollisionGraph hbottom).componentOf line)
    (fun _ _ => Finset.mem_univ _) ?_
  intro a ha _ _ hEq
  exact M.eq_of_componentOf_eq_of_atomsOnLine_eq_empty hbottom
    ((M.mem_atomlessLines a).mp (Finset.mem_coe.mp ha)) hEq


/-! ## Every line component with a collision comes from a bond component -/

@[simp] theorem mem_linesAtAtom (M : RawIncidence) (atom : M.Atom)
    (line : M.Line) :
    line ∈ M.linesAtAtom atom ↔ M.AtomOnLine atom line := by
  simp only [linesAtAtom, Finset.mem_image, M.mem_portsAtAtom,
    RawIncidence.AtomOnLine]

theorem linesAtAtom_eq_bottomLinesAtAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    M.linesAtAtom atom = M.bottomLinesAtAtom atom := by
  classical
  have hsub := M.bottomLinesAtAtom_subset_topLinesAtAtom hpath atom
  have hbot := M.card_bottomLinesAtAtom hpath hbottom atom
  have htopcard : (M.topLinesAtAtom atom).card ≤ 2 := by
    unfold topLinesAtAtom
    exact le_trans Finset.card_image_le (le_of_eq (htop atom))
  have heq : M.bottomLinesAtAtom atom = M.topLinesAtAtom atom :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [M.linesAtAtom_eq_union, ← heq, Finset.union_self]

theorem bottomLinesAtAtom_eq_pair (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    M.bottomLinesAtAtom atom =
      {M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom).first),
        M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom).second)} := by
  classical
  unfold bottomLinesAtAtom
  rw [(M.bottomPortPair hbottom atom).exact_ports, Finset.image_insert,
    Finset.image_singleton]

/-- The two lines a collision joins are adjacent in the line/collision graph. -/
theorem adjacent_lineEndpoints (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    (M.lineCollisionGraph hbottom).Adjacent
      (M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom).first))
      (M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom).second)) :=
  ⟨atom, rfl⟩

/-- **All lines meeting one collision lie in one component.** -/
theorem sameComponent_of_mem_linesAtAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom)
    {u v : M.Line} (hu : u ∈ M.linesAtAtom atom)
    (hv : v ∈ M.linesAtAtom atom) :
    (M.lineCollisionGraph hbottom).SameComponent u v := by
  classical
  rw [M.linesAtAtom_eq_bottomLinesAtAtom hpath htop hbottom atom,
    M.bottomLinesAtAtom_eq_pair hbottom atom, Finset.mem_insert,
    Finset.mem_singleton] at hu hv
  have hadj := M.adjacent_lineEndpoints hbottom atom
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ hadj
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hadj)
  · exact Relation.EqvGen.refl _

/-- **The two atoms of a bond lie on the bond's own line.** -/
theorem atomOnLine_portOnSide (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (bond : M.BondEdge) (side : Side) :
    M.AtomOnLine (M.portAtom (h.portOnSide bond side))
      (M.lineOfEdge bond.1) :=
  ⟨h.portOnSide bond side, rfl, by rw [h.portEdge_portOnSide]⟩

/-- A chosen line through a collision. -/
noncomputable def lineOfAtom (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) : M.Line :=
  M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom).first)

theorem lineOfAtom_mem_linesAtAtom (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    M.lineOfAtom hbottom atom ∈ M.linesAtAtom atom := by
  classical
  refine Finset.mem_image.mpr ⟨(M.bottomPortPair hbottom atom).first, ?_, rfl⟩
  have hmem := BottomPortPair.first_mem (M.bottomPortPair hbottom atom)
  rw [M.mem_bottomPortsAt] at hmem
  rw [M.mem_portsAtAtom]
  exact hmem.1

/-- **Bond-connected collisions choose lines in one line component.** -/
theorem componentOf_lineOfAtom_congr (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {a b : M.Atom}
    (hab : (M.atomBondMultigraph hpath.bondOrientation).SameComponent a b) :
    (M.lineCollisionGraph hbottom).componentOf (M.lineOfAtom hbottom a) =
      (M.lineCollisionGraph hbottom).componentOf (M.lineOfAtom hbottom b) := by
  classical
  induction hab with
  | rel x y hadj =>
      obtain ⟨bond, hconnects⟩ := hadj
      have hpair :
          (M.portAtom (hpath.bondOrientation.portOnSide bond .bottom) = x ∧
            M.portAtom (hpath.bondOrientation.portOnSide bond .top) = y) ∨
          (M.portAtom (hpath.bondOrientation.portOnSide bond .bottom) = y ∧
            M.portAtom (hpath.bondOrientation.portOnSide bond .top) = x) := by
        have := hconnects
        unfold FiniteUndirectedMultigraph.Connects atomBondMultigraph at this
        exact Sym2.eq_iff.mp this
      have hstep : ∀ z : M.Atom, M.AtomOnLine z (M.lineOfEdge bond.1) →
          (M.lineCollisionGraph hbottom).componentOf (M.lineOfAtom hbottom z) =
            (M.lineCollisionGraph hbottom).componentOf
              (M.lineOfEdge bond.1) := by
        intro z hz
        refine ((M.lineCollisionGraph hbottom).componentOf_eq_iff _ _).mpr ?_
        exact M.sameComponent_of_mem_linesAtAtom hpath htop hbottom z
          (M.lineOfAtom_mem_linesAtAtom hbottom z)
          ((M.mem_linesAtAtom z _).mpr hz)
      have hbot := M.atomOnLine_portOnSide hpath.bondOrientation bond .bottom
      have htp := M.atomOnLine_portOnSide hpath.bondOrientation bond .top
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hstep x (h1 ▸ hbot), hstep y (h2 ▸ htp)]
      · rw [hstep x (h2 ▸ htp), hstep y (h1 ▸ hbot)]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂


/-- **Every line component comes from a bond component or from a line carrying
no collision.** -/
theorem surjective_lineComponentSource (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    Function.Surjective
      (fun x : (M.atomBondMultigraph hpath.bondOrientation).Component ⊕
          {line : M.Line // line ∈ M.atomlessLines} =>
        match x with
        | .inl c => (M.lineCollisionGraph hbottom).componentOf
            (M.lineOfAtom hbottom (Quotient.out c))
        | .inr line => (M.lineCollisionGraph hbottom).componentOf line.1) := by
  classical
  intro C
  have hLC : (M.lineCollisionGraph hbottom).componentOf (Quotient.out C) = C :=
    Quotient.out_eq C
  by_cases hempty : M.atomsOnLine (Quotient.out C) = ∅
  · exact ⟨.inr ⟨Quotient.out C, (M.mem_atomlessLines _).mpr hempty⟩, hLC⟩
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have haL : M.AtomOnLine a (Quotient.out C) :=
      (M.mem_atomsOnLine _ a).mp ha
    refine ⟨.inl ((M.atomBondMultigraph hpath.bondOrientation).componentOf a),
      ?_⟩
    have hsame : (M.atomBondMultigraph hpath.bondOrientation).SameComponent
        (Quotient.out
          ((M.atomBondMultigraph hpath.bondOrientation).componentOf a)) a :=
      (((M.atomBondMultigraph hpath.bondOrientation).componentOf_eq_iff _ _).mp
        (Quotient.out_eq _))
    have h2 : (M.lineCollisionGraph hbottom).componentOf
          (M.lineOfAtom hbottom a) =
        (M.lineCollisionGraph hbottom).componentOf (Quotient.out C) :=
      ((M.lineCollisionGraph hbottom).componentOf_eq_iff _ _).mpr
        (M.sameComponent_of_mem_linesAtAtom hpath htop hbottom a
          (M.lineOfAtom_mem_linesAtAtom hbottom a)
          ((M.mem_linesAtAtom a _).mpr haL))
    show (M.lineCollisionGraph hbottom).componentOf
      (M.lineOfAtom hbottom (Quotient.out
        ((M.atomBondMultigraph hpath.bondOrientation).componentOf a))) = C
    rw [M.componentOf_lineOfAtom_congr hpath htop hbottom hsame, h2, hLC]

/-- **The line components are at most the bond components plus the empty
ends.** -/
theorem card_lineComponent_le (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    Fintype.card (M.lineCollisionGraph hbottom).Component ≤
      Fintype.card (M.atomBondMultigraph hpath.bondOrientation).Component +
        M.emptyEndEdges.card := by
  classical
  have hle := Fintype.card_le_of_surjective _
    (M.surjective_lineComponentSource hpath htop hbottom)
  rw [Fintype.card_sum, Fintype.card_coe, M.card_atomlessLines hpath] at hle
  exact hle

/-- **The line/collision rank never exceeds the atom/bond rank.** -/
theorem circuitRank_lineCollision_le_atomBond (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    (M.lineCollisionGraph hbottom).circuitRank ≤
      (M.atomBondMultigraph hpath.bondOrientation).circuitRank := by
  have hdiff := M.circuitRank_atomBond_sub_lineCollision hpath htop hbottom
  have hcast :
      (Fintype.card (M.lineCollisionGraph hbottom).Component : ℤ) ≤
        (Fintype.card
            (M.atomBondMultigraph hpath.bondOrientation).Component : ℤ) +
          (M.emptyEndEdges.card : ℤ) := by
    exact_mod_cast M.card_lineComponent_le hpath htop hbottom
  omega

/-- One particle line already supplies one line component. -/
theorem one_le_card_lineComponent (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (line : M.Line) :
    1 ≤ Fintype.card (M.lineCollisionGraph hbottom).Component :=
  Fintype.card_pos_iff.mpr ⟨(M.lineCollisionGraph hbottom).componentOf line⟩

/-- **The collision bound.**

The collisions number at most one fewer than the lines, plus the circuit rank of
the atom/bond graph.  This is the shape of the source's `Lambda + Gamma`, and
the only hypotheses are the development's own well-formedness together with the
existence of one particle line.

The rank here is that of the *raw* atom/bond graph.  It is not the
development's recollision number, which lives on the per-layer, per-cluster
`C`-skeleton bond multigraph; crossing to that is a separate passage and is not
made here. -/
theorem card_atom_le_card_line_add_circuitRank (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (line : M.Line) :
    (Fintype.card M.Atom : ℤ) ≤ (Fintype.card M.Line : ℤ) - 1 +
      (M.atomBondMultigraph hpath.bondOrientation).circuitRank := by
  have hle := M.card_atom_le_of_lineCollisionGraph hbottom
    (M.one_le_card_lineComponent hbottom line)
  have hrank := M.circuitRank_lineCollision_le_atomBond hpath htop hbottom
  omega


/-- **The collision-atom bound the finiteness argument consumes.**

The fixed-particle-count finiteness argument in
`Remark513Equation532FixedCountRawCountReduction` needs only a bound on the
`C`-atoms, not the full `Lambda + Gamma` shape.  This supplies one, from a bound
on the atom/bond circuit rank.

What it does *not* supply is that rank bound.  The `F_Lambda^err` conditions
carry a recollision bound cluster by cluster, and the circuit rank here is
global, so the two are still separated by the cluster restriction. -/
theorem card_collisionAtoms_le_of_circuitRank_le (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (line : M.Line) (rankBound : ℕ)
    (hrank : (M.atomBondMultigraph hpath.bondOrientation).circuitRank ≤
      (rankBound : ℤ)) :
    M.collisionAtoms.card + 1 ≤ Fintype.card M.Line + rankBound := by
  classical
  have hbound :=
    M.card_atom_le_card_line_add_circuitRank hpath htop hbottom line
  have hsub : M.collisionAtoms.card ≤ Fintype.card M.Atom := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  have hcast : (M.collisionAtoms.card : ℤ) ≤ (Fintype.card M.Atom : ℤ) := by
    exact_mod_cast hsub
  omega


/-! ## Deleting the overlap atoms from the atom/bond graph -/

/-- Every atom carries exactly four ports. -/
theorem card_portsAtAtom (M : RawIncidence) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    (M.portsAtAtom atom).card = 4 := by
  classical
  rw [← M.topPortsAt_union_bottomPortsAt atom,
    Finset.card_union_of_disjoint (M.disjoint_topPortsAt_bottomPortsAt atom),
    htop atom, hbottom atom]

/-- **The bonds meeting a set of atoms number at most four per atom.** -/
theorem card_bondEdges_meeting_le (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (removed : Finset M.Atom) :
    (Finset.univ.filter fun bond : M.BondEdge =>
        ¬ (M.portAtom (h.portOnSide bond .bottom) ∉ removed ∧
            M.portAtom (h.portOnSide bond .top) ∉ removed)).card ≤
      4 * removed.card := by
  classical
  set chosen : M.BondEdge → M.Port := fun bond =>
    if M.portAtom (h.portOnSide bond .bottom) ∈ removed then
      h.portOnSide bond .bottom else h.portOnSide bond .top with hchosen
  have hedge : ∀ bond : M.BondEdge, M.portEdge (chosen bond) = bond.1 := by
    intro bond
    by_cases hb : M.portAtom (h.portOnSide bond .bottom) ∈ removed <;>
      simp [hchosen, hb, h.portEdge_portOnSide]
  have hatom : ∀ bond : M.BondEdge,
      ¬ (M.portAtom (h.portOnSide bond .bottom) ∉ removed ∧
          M.portAtom (h.portOnSide bond .top) ∉ removed) →
      M.portAtom (chosen bond) ∈ removed := by
    intro bond hbond
    by_cases hb : M.portAtom (h.portOnSide bond .bottom) ∈ removed
    · simp [hchosen, hb]
    · have htopmem : M.portAtom (h.portOnSide bond .top) ∈ removed := by
        by_contra htopnot
        exact hbond ⟨hb, htopnot⟩
      simpa [hchosen, hb] using htopmem
  have hinj : (Finset.univ.filter fun bond : M.BondEdge =>
      ¬ (M.portAtom (h.portOnSide bond .bottom) ∉ removed ∧
          M.portAtom (h.portOnSide bond .top) ∉ removed)).card ≤
      (removed.biUnion M.portsAtAtom).card := by
    refine Finset.card_le_card_of_injOn chosen ?_ ?_
    · intro bond hbond
      refine Finset.mem_biUnion.mpr ⟨M.portAtom (chosen bond), ?_, ?_⟩
      · exact hatom bond (Finset.mem_filter.mp (Finset.mem_coe.mp hbond)).2
      · exact (M.mem_portsAtAtom _ _).mpr rfl
    · intro b₁ _ b₂ _ heq
      exact Subtype.ext ((hedge b₁).symm.trans
        ((congrArg M.portEdge heq).trans (hedge b₂)))
  refine le_trans hinj (le_trans Finset.card_biUnion_le ?_)
  have hconst : ∀ atom ∈ removed, (M.portsAtAtom atom).card = 4 :=
    fun atom _ => M.card_portsAtAtom htop hbottom atom
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    Nat.mul_comm]


/-- **Deleting atoms from the atom/bond graph costs at most four bonds per
atom.**

Applied to the `O`-atoms this removes from the graph exactly the vertices that
belong to no cluster, at a cost controlled by their number. -/
theorem circuitRank_atomBond_le_vertexDeletion (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (removed : Finset M.Atom) :
    (M.atomBondMultigraph h).circuitRank ≤
      ((M.atomBondMultigraph h).vertexDeletion removed).circuitRank +
        4 * (removed.card : ℤ) := by
  classical
  have hpred : ∀ bond : M.BondEdge,
      (∀ w ∈ (M.atomBondMultigraph h).endpoints bond, w ∉ removed) ↔
        (M.portAtom (h.portOnSide bond .bottom) ∉ removed ∧
          M.portAtom (h.portOnSide bond .top) ∉ removed) := by
    intro bond
    show (∀ w ∈ Sym2.mk (M.portAtom (h.portOnSide bond .bottom))
        (M.portAtom (h.portOnSide bond .top)), w ∉ removed) ↔ _
    constructor
    · intro hall
      exact ⟨hall _ (Sym2.mem_mk_left _ _), hall _ (Sym2.mem_mk_right _ _)⟩
    · rintro ⟨h₁, h₂⟩ w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact h₁
      · exact h₂
  have hfilter : (Finset.univ.filter fun bond : M.BondEdge =>
      ∀ w ∈ (M.atomBondMultigraph h).endpoints bond, w ∉ removed) =
      (Finset.univ.filter fun bond : M.BondEdge =>
        M.portAtom (h.portOnSide bond .bottom) ∉ removed ∧
          M.portAtom (h.portOnSide bond .top) ∉ removed) := by
    ext bond
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hpred bond
  have hkept : Fintype.card ((M.atomBondMultigraph h).KeptEdge removed) =
      (Finset.univ.filter fun bond : M.BondEdge =>
        M.portAtom (h.portOnSide bond .bottom) ∉ removed ∧
          M.portAtom (h.portOnSide bond .top) ∉ removed).card := by
    rw [Fintype.card_subtype, hfilter]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset M.BondEdge))
    (p := fun bond : M.BondEdge =>
      M.portAtom (h.portOnSide bond .bottom) ∉ removed ∧
        M.portAtom (h.portOnSide bond .top) ∉ removed)
  have hmeet := M.card_bondEdges_meeting_le h htop hbottom removed
  have hcount : Fintype.card M.BondEdge ≤
      Fintype.card ((M.atomBondMultigraph h).KeptEdge removed) +
        4 * removed.card := by
    rw [hkept, ← Finset.card_univ]
    omega
  have hcountInt : (Fintype.card M.BondEdge : ℤ) ≤
      (Fintype.card ((M.atomBondMultigraph h).KeptEdge removed) : ℤ) +
        4 * (removed.card : ℤ) := by
    exact_mod_cast hcount
  have hbase := (M.atomBondMultigraph h).circuitRank_le_vertexDeletion_add
    removed
  omega


/-- **The atom/bond circuit rank is bounded by a raw count.**

Deleting a set of atoms costs at most four bonds apiece, and what is left has
circuit rank at most its own edge count.  So the rank is bounded by the number
of bonds avoiding the deleted atoms, plus four per deleted atom -- with no
circuit rank left on the right. -/
theorem circuitRank_atomBond_le_card_keptEdge (M : RawIncidence)
    (h : M.BondOrientationWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (removed : Finset M.Atom) :
    (M.atomBondMultigraph h).circuitRank ≤
      (Fintype.card ((M.atomBondMultigraph h).KeptEdge removed) : ℤ) +
        4 * (removed.card : ℤ) := by
  have hdelete := M.circuitRank_atomBond_le_vertexDeletion h htop hbottom removed
  have hrank :=
    ((M.atomBondMultigraph h).vertexDeletion removed).circuitRank_le_card_edge
  omega


/-! ## The cluster of an edge depends only on its line -/

/-- Serial passage through any atom keeps the deleted cluster. -/
theorem deletedClusterOfEdge_eq_of_serialAt (M : RawIncidence) {atom : M.Atom}
    {lower upper : M.Edge} (hserial : M.SerialAt atom lower upper) :
    M.deletedClusterOfEdge lower = M.deletedClusterOfEdge upper := by
  cases hkind : M.atomKind atom with
  | C =>
      rw [M.deletedClusterOfEdge_eq_iff]
      exact Relation.EqvGen.rel _ _
        (Or.inl ⟨atom, .bottom, .top, hkind, hserial.1, hserial.2.1⟩)
  | O => exact M.deletedClusterOfEdge_eq_of_oSerialAt ⟨atom, hkind⟩ hserial

/-- A traversal stays inside one deleted cluster. -/
theorem deletedClusterOfEdge_eq_of_mem_traversal (M : RawIncidence)
    {incoming top : M.Edge} {startAtom : M.Atom}
    (walk : M.LineTraversal incoming startAtom top) :
    ∀ edge ∈ walk.edges,
      M.deletedClusterOfEdge edge = M.deletedClusterOfEdge incoming := by
  induction walk with
  | @finish incoming top atom serial =>
      intro edge hedge
      simp only [LineTraversal.edges, List.mem_cons, List.not_mem_nil,
        or_false] at hedge
      rcases hedge with rfl | rfl
      · rfl
      · exact (M.deletedClusterOfEdge_eq_of_serialAt serial).symm
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro edge hedge
      simp only [LineTraversal.edges, List.mem_cons] at hedge
      rcases hedge with rfl | hrest
      · rfl
      · rw [ih edge hrest]
        exact (M.deletedClusterOfEdge_eq_of_serialAt serial).symm

/-- **Edges of one particle line lie in one deleted cluster.** -/
theorem deletedClusterOfEdge_eq_of_lineOfEdge_eq (M : RawIncidence)
    (h : M.LinePathWellFormed) {first second : M.Edge}
    (hline : M.lineOfEdge first = M.lineOfEdge second) :
    M.deletedClusterOfEdge first = M.deletedClusterOfEdge second := by
  classical
  set line := M.lineOfEdge first with hlinedef
  have hfirst : first ∈ M.edgesOfLine line := (M.mem_edgesOfLine line _).mpr rfl
  have hsecond : second ∈ M.edgesOfLine line :=
    (M.mem_edgesOfLine line _).mpr hline.symm
  by_cases hempty : M.edgeForm (h.lineEnds.bottomEndOf line).1 = .emptyEnd
  · rw [h.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty,
      Finset.mem_singleton] at hfirst hsecond
    rw [hfirst, hsecond]
  · obtain ⟨_, startAtom, walk, _, _, hfinset⟩ :=
      h.exists_traversal_of_bottom_not_emptyEnd line hempty
    have hmemFirst : first ∈ walk.edges := by
      rw [← List.mem_toFinset, hfinset]
      exact hfirst
    have hmemSecond : second ∈ walk.edges := by
      rw [← List.mem_toFinset, hfinset]
      exact hsecond
    rw [M.deletedClusterOfEdge_eq_of_mem_traversal walk first hmemFirst,
      M.deletedClusterOfEdge_eq_of_mem_traversal walk second hmemSecond]

/-- **Two edges meeting at one collision lie in one deleted cluster.**

With the previous lemma this says that the two particle lines of a collision
belong to the same cluster: the clusters are the components of the line graph
built from the `C`-atoms alone. -/
theorem deletedClusterOfEdge_eq_of_cAtom (M : RawIncidence) {atom : M.Atom}
    (hkind : M.atomKind atom = .C) {firstSide secondSide : Side}
    {first second : M.Edge}
    (hfirst : M.EdgeAtAtomOnSide atom firstSide first)
    (hsecond : M.EdgeAtAtomOnSide atom secondSide second) :
    M.deletedClusterOfEdge first = M.deletedClusterOfEdge second := by
  rw [M.deletedClusterOfEdge_eq_iff]
  exact Relation.EqvGen.rel _ _
    (Or.inl ⟨atom, firstSide, secondSide, hkind, hfirst, hsecond⟩)


/-! ## The line graph built from the collisions alone -/

/-- **The line graph whose edges are the collisions only.**

The full line/collision graph takes every atom as an edge.  This one takes only
the `C`-atoms, so overlaps do not join lines. -/
noncomputable def cCollisionLineGraph (hbottom : M.AtomsHaveTwoBottomPorts) :
    FiniteUndirectedMultigraph M.Line M.CAtom where
  endpoints := fun atom => M.lineEndpoints hbottom atom.1

/-- All lines meeting one collision lie in one component of the collision-only
line graph. -/
theorem sameComponent_cCollision_of_mem_linesAtAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.CAtom)
    {u v : M.Line} (hu : u ∈ M.linesAtAtom atom.1)
    (hv : v ∈ M.linesAtAtom atom.1) :
    (M.cCollisionLineGraph hbottom).SameComponent u v := by
  classical
  rw [M.linesAtAtom_eq_bottomLinesAtAtom hpath htop hbottom atom.1,
    M.bottomLinesAtAtom_eq_pair hbottom atom.1, Finset.mem_insert,
    Finset.mem_singleton] at hu hv
  have hadj : (M.cCollisionLineGraph hbottom).Adjacent
      (M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom.1).first))
      (M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom.1).second)) :=
    ⟨atom, rfl⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ hadj
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hadj)
  · exact Relation.EqvGen.refl _

/-- **Lines in one component of the collision-only graph lie in one cluster.** -/
theorem deletedClusterOfEdge_eq_of_sameComponent_cCollision (M : RawIncidence)
    (h : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    {u v : M.Line} (hsame : (M.cCollisionLineGraph hbottom).SameComponent u v) :
    ∀ first second : M.Edge, M.lineOfEdge first = u →
      M.lineOfEdge second = v →
      M.deletedClusterOfEdge first = M.deletedClusterOfEdge second := by
  induction hsame with
  | rel x y hadj =>
      intro first second hfirst hsecond
      obtain ⟨atom, hconnects⟩ := hadj
      have hmk : Sym2.mk
          (M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom.1).first))
          (M.lineOfEdge (M.portEdge (M.bottomPortPair hbottom atom.1).second))
          = Sym2.mk x y := hconnects
      have hport : ∀ port : M.Port, port ∈ M.bottomPortsAt atom.1 →
          M.EdgeAtAtomOnSide atom.1 .bottom (M.portEdge port) := by
        intro port hp
        exact ⟨port, hp, rfl⟩
      have hcluster : M.deletedClusterOfEdge
            (M.portEdge (M.bottomPortPair hbottom atom.1).first) =
          M.deletedClusterOfEdge
            (M.portEdge (M.bottomPortPair hbottom atom.1).second) :=
        M.deletedClusterOfEdge_eq_of_cAtom atom.2
          (hport _ (BottomPortPair.first_mem _))
          (hport _ (BottomPortPair.second_mem _))
      rcases Sym2.eq_iff.mp hmk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [M.deletedClusterOfEdge_eq_of_lineOfEdge_eq h
            (first := first)
            (second := M.portEdge (M.bottomPortPair hbottom atom.1).first)
            (by rw [hfirst, h₁]),
          hcluster]
        exact M.deletedClusterOfEdge_eq_of_lineOfEdge_eq h (by rw [h₂, hsecond])
      · rw [M.deletedClusterOfEdge_eq_of_lineOfEdge_eq h
            (first := first)
            (second := M.portEdge (M.bottomPortPair hbottom atom.1).second)
            (by rw [hfirst, h₂]),
          ← hcluster]
        exact M.deletedClusterOfEdge_eq_of_lineOfEdge_eq h (by rw [h₁, hsecond])
  | refl x =>
      intro first second hfirst hsecond
      exact M.deletedClusterOfEdge_eq_of_lineOfEdge_eq h
        (by rw [hfirst, hsecond])
  | symm x y _ ih =>
      intro first second hfirst hsecond
      exact (ih second first hsecond hfirst).symm
  | trans x y z _ _ ih₁ ih₂ =>
      intro first second hfirst hsecond
      exact (ih₁ first (h.lineEnds.bottomEndOf y).1 hfirst
          (h.lineEnds.lineOfEdge_bottomEndOf y)).trans
        (ih₂ (h.lineEnds.bottomEndOf y).1 second
          (h.lineEnds.lineOfEdge_bottomEndOf y) hsecond)

/-- **Lines in one cluster lie in one component of the collision-only graph.** -/
theorem sameComponent_cCollision_of_sameDeletedCluster (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {first second : M.Edge}
    (hsame : M.SameDeletedCluster first second) :
    (M.cCollisionLineGraph hbottom).SameComponent (M.lineOfEdge first)
      (M.lineOfEdge second) := by
  induction hsame with
  | rel x y hadj =>
      rcases hadj with ⟨atom, firstSide, secondSide, hkind, hx, hy⟩ | hO
      · refine M.sameComponent_cCollision_of_mem_linesAtAtom hpath htop hbottom
          ⟨atom, hkind⟩ ?_ ?_
        · obtain ⟨port, hport, hedge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hx
          exact (M.mem_linesAtAtom atom _).mpr ⟨port, hport, by rw [hedge.2]⟩
        · obtain ⟨port, hport, hedge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hy
          exact (M.mem_linesAtAtom atom _).mpr ⟨port, hport, by rw [hedge.2]⟩
      · rcases hO with ⟨o, _, hserial⟩ | ⟨o, _, hserial⟩
        · rw [hserial.2.2]
          exact Relation.EqvGen.refl _
        · rw [hserial.2.2]
          exact Relation.EqvGen.refl _
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂


/-! ## The per-cluster collision count -/

/-- **The collisions of one cluster, counted.**

A component subgraph has one component, so its circuit rank identity reads: the
collisions of a component number one fewer than its lines, plus its circuit
rank.  By the correspondence above the components are the clusters, so this is
the shape of the source's `Lambda + Gamma` for a single cluster.

The rank here is that of the collision-only line graph restricted to the
cluster.  It is not the development's recollision number, which is the circuit
rank of the cluster's *bond* multigraph; no comparison between the two is made
here. -/
theorem card_cAtom_eq_of_cCollisionComponent (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (component : (M.cCollisionLineGraph hbottom).Component) :
    (Fintype.card ((M.cCollisionLineGraph hbottom).ComponentEdge component) :
        ℤ) =
      (Fintype.card
          ((M.cCollisionLineGraph hbottom).ComponentVertex component) : ℤ) -
        1 + ((M.cCollisionLineGraph hbottom).componentSubgraph
          component).circuitRank := by
  have hone := (M.cCollisionLineGraph hbottom).card_component_componentSubgraph
    component
  simp only [FiniteUndirectedMultigraph.circuitRank, hone]
  push_cast
  ring

/-- **The collisions, assembled from the clusters.**

Every collision belongs to exactly one component, so the total is the sum of the
per-cluster counts. -/
theorem card_cAtom_eq_sum_of_cCollisionComponents (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    (Fintype.card M.CAtom : ℤ) =
      ∑ component : (M.cCollisionLineGraph hbottom).Component,
        ((Fintype.card
            ((M.cCollisionLineGraph hbottom).ComponentVertex component) : ℤ) -
          1 + ((M.cCollisionLineGraph hbottom).componentSubgraph
            component).circuitRank) := by
  classical
  have hsum := (M.cCollisionLineGraph hbottom).sum_card_componentEdge
  have hcast : (Fintype.card M.CAtom : ℤ) =
      ∑ component : (M.cCollisionLineGraph hbottom).Component,
        (Fintype.card
          ((M.cCollisionLineGraph hbottom).ComponentEdge component) : ℤ) := by
    rw [← hsum]
    push_cast
    ring
  rw [hcast]
  exact Finset.sum_congr rfl fun component _ =>
    M.card_cAtom_eq_of_cCollisionComponent hbottom component



/-- **The collision incidences, counted.**

Each collision joins two distinct lines, so the collision-only line graph has no
loops and the incidences number twice the collisions.

This is the `C`-atom analogue of the earlier count over all atoms: that one
included the overlaps, this one does not. -/
theorem sum_card_incidentEdges_cCollisionLineGraph (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts) :
    (∑ line : M.Line,
        ((M.cCollisionLineGraph hbottom).incidentEdges line).card) =
      2 * Fintype.card M.CAtom :=
  (M.cCollisionLineGraph hbottom).sum_card_incidentEdges
    fun atom => M.lineEndpoints_not_isDiag hpath hbottom atom.1


/-! ## Ov-segments stop at collisions -/

/-- **A collision above an edge blocks every O-serial successor.**

An `O`-serial step out of an edge passes through the atom above it, and that
atom is unique.  If it is a collision, there is no such step. -/
theorem not_oSerialNext_of_cAtom_above (M : RawIncidence)
    (h : M.LinePathWellFormed) {atom : M.Atom} (hkind : M.atomKind atom = .C)
    {lower upper : M.Edge} (hserial : M.SerialAt atom lower upper)
    (other : M.Edge) : ¬ M.OSerialNext lower other := by
  rintro ⟨overlap, hoverlap, hoSerial⟩
  have heq : overlap = atom :=
    h.eq_atom_of_edgeAtAtomOnSide hoSerial.1 hserial.1
  rw [heq, hkind] at hoverlap
  exact absurd hoverlap (by simp)

/-- **A collision below an edge blocks every O-serial predecessor.** -/
theorem not_oSerialNext_of_cAtom_below (M : RawIncidence)
    (h : M.LinePathWellFormed) {atom : M.Atom} (hkind : M.atomKind atom = .C)
    {lower upper : M.Edge} (hserial : M.SerialAt atom lower upper)
    (other : M.Edge) : ¬ M.OSerialNext other upper := by
  rintro ⟨overlap, hoverlap, hoSerial⟩
  have heq : overlap = atom :=
    h.eq_atom_of_edgeAtAtomOnSide hoSerial.2.1 hserial.2.1
  rw [heq, hkind] at hoverlap
  exact absurd hoverlap (by simp)


/-- **A chain member with no successor is the last one.**

In a chain every element but the last is related to the next, so an element the
relation does not leave must be the last. -/
theorem eq_getLast_of_isChain_of_no_next {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α) (hne : l ≠ []), l.IsChain R → ∀ a ∈ l,
      (∀ b : α, ¬ R a b) → a = l.getLast hne := by
  intro l
  induction l with
  | nil =>
      intro hne _ _ _ _
      exact absurd rfl hne
  | cons x rest ih =>
      intro hne hchain a ha hno
      cases rest with
      | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          simpa [List.getLast] using ha
      | cons y tail =>
          cases hchain with
          | cons_cons hxy hrest =>
              simp only [List.mem_cons] at ha
              rcases ha with rfl | ha
              · exact absurd hxy (hno y)
              · rw [List.getLast_cons (by simp)]
                exact ih (by simp) hrest a (List.mem_cons.mpr ha) hno


/-- **The edge below a collision ends its ov-segment.**

Since a collision blocks every `O`-serial successor, the edge below it cannot be
followed inside its chain, so it is the chain's last edge.  A chain has one last
edge, so distinct collisions on one line sit below edges in distinct
segments. -/
theorem eq_lastEdge_of_cAtom_above (M : RawIncidence)
    (h : M.LinePathWellFormed) {atom : M.Atom} (hkind : M.atomKind atom = .C)
    {lower upper : M.Edge} (hserial : M.SerialAt atom lower upper)
    {segment : M.OvSegment} (hmem : lower ∈ segment.edges) :
    lower = segment.lastEdge :=
  eq_getLast_of_isChain_of_no_next segment.edges segment.nonempty
    segment.chain lower hmem
    (M.not_oSerialNext_of_cAtom_above h hkind hserial)


/-- **An ov-segment has one edge with no successor.**

Two edges the `O`-serial relation does not leave, lying in one maximal
ov-segment, are equal: realise the segment by a maximal chain, and both are its
last edge.

This is the injectivity the count needs, in the form that avoids naming an edge
below a collision. -/
theorem eq_of_sameMaximalOvSegment_of_no_next (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {first second : M.Edge}
    (hfirst : ∀ other : M.Edge, ¬ M.OSerialNext first other)
    (hsecond : ∀ other : M.Edge, ¬ M.OSerialNext second other)
    (hsame : M.SameMaximalOvSegment first second) : first = second := by
  obtain ⟨segment, _, hmem, hedges⟩ :=
    OvSegment.LinePathWellFormed.exists_isMaximal_ovSegment_containing hpath
      first
  have hsecondMem : second ∈ segment.edges := by
    rw [← List.mem_toFinset, hedges, M.mem_maximalOvSegmentEdges]
    exact hsame
  have hfirstLast : first = segment.lastEdge :=
    eq_getLast_of_isChain_of_no_next segment.edges segment.nonempty
      segment.chain first hmem hfirst
  have hsecondLast : second = segment.lastEdge :=
    eq_getLast_of_isChain_of_no_next segment.edges segment.nonempty
      segment.chain second hsecondMem hsecond
  rw [hfirstLast, hsecondLast]

/-- **Distinct collisions sit below edges in distinct ov-segments.** -/
theorem eq_of_cAtom_above_of_sameMaximalOvSegment (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {firstAtom secondAtom : M.Atom}
    (hfirstKind : M.atomKind firstAtom = .C)
    (hsecondKind : M.atomKind secondAtom = .C)
    {firstLower firstUpper secondLower secondUpper : M.Edge}
    (hfirstSerial : M.SerialAt firstAtom firstLower firstUpper)
    (hsecondSerial : M.SerialAt secondAtom secondLower secondUpper)
    (hsame : M.SameMaximalOvSegment firstLower secondLower) :
    firstLower = secondLower :=
  M.eq_of_sameMaximalOvSegment_of_no_next hpath
    (M.not_oSerialNext_of_cAtom_above hpath hfirstKind hfirstSerial)
    (M.not_oSerialNext_of_cAtom_above hpath hsecondKind hsecondSerial) hsame


/-! ## Counting a line's collisions against its ov-segments -/

/-- The bottom ports of collisions whose edge lies on a given line. -/
def collisionBottomPortsOnLine (M : RawIncidence) (line : M.Line) :
    Finset M.Port := by
  classical
  exact M.portFinset.filter fun port =>
    M.portSide port = .bottom ∧ M.atomKind (M.portAtom port) = .C ∧
      M.lineOfEdge (M.portEdge port) = line

/-- The maximal ov-segments meeting a given line. -/
noncomputable def ovSegmentsOfLine (M : RawIncidence) (line : M.Line) :
    Finset M.MaximalOvSegment := by
  classical
  exact (M.edgesOfLine line).image M.maximalOvSegmentOf

/-- The edge below a collision has no `O`-serial successor. -/
theorem not_oSerialNext_of_collision_bottomPort (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {port : M.Port}
    (hside : M.portSide port = .bottom)
    (hkind : M.atomKind (M.portAtom port) = .C) (other : M.Edge) :
    ¬ M.OSerialNext (M.portEdge port) other := by
  obtain ⟨upper, hserial⟩ := hpath.exists_serialAt_portEdge
    (atom := M.portAtom port)
    ((M.mem_bottomPortsAt _ port).mpr ⟨rfl, hside⟩)
  exact M.not_oSerialNext_of_cAtom_above hpath hkind hserial other

/-- Membership in the collision bottom ports of a line. -/
@[simp] theorem mem_collisionBottomPortsOnLine (M : RawIncidence)
    (line : M.Line) (port : M.Port) :
    port ∈ M.collisionBottomPortsOnLine line ↔
      M.portSide port = .bottom ∧ M.atomKind (M.portAtom port) = .C ∧
        M.lineOfEdge (M.portEdge port) = line := by
  classical
  simp [collisionBottomPortsOnLine]

/-- **A line has at least as many ov-segments as collisions.**

Send a collision's bottom port on the line to the ov-segment of the edge below
it.  That edge has no `O`-serial successor, and a segment has only one such
edge, so the edge is determined; a port is determined by its edge and side, so
the port is too. -/
theorem injOn_maximalOvSegmentOf_portEdge (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (line : M.Line) :
    Set.InjOn (fun port => M.maximalOvSegmentOf (M.portEdge port))
      (M.collisionBottomPortsOnLine line) := by
  intro first hfirst second hsecond heq
  obtain ⟨hfirstSide, hfirstKind, _⟩ :=
    (M.mem_collisionBottomPortsOnLine line first).mp (Finset.mem_coe.mp hfirst)
  obtain ⟨hsecondSide, hsecondKind, _⟩ :=
    (M.mem_collisionBottomPortsOnLine line second).mp
      (Finset.mem_coe.mp hsecond)
  have hclass :
      M.SameMaximalOvSegment (M.portEdge first) (M.portEdge second) :=
    (M.maximalOvSegmentEdges_eq_iff _ _).mp (congrArg Subtype.val heq)
  have hedge : M.portEdge first = M.portEdge second :=
    M.eq_of_sameMaximalOvSegment_of_no_next hpath
      (M.not_oSerialNext_of_collision_bottomPort hpath hfirstSide hfirstKind)
      (M.not_oSerialNext_of_collision_bottomPort hpath hsecondSide hsecondKind)
      hclass
  exact M.port_eq_of_portEdge_of_portSide hpath rfl hfirstSide hedge.symm
    hsecondSide

theorem mapsTo_maximalOvSegmentOf_portEdge (M : RawIncidence) (line : M.Line)
    {port : M.Port} (hport : port ∈ M.collisionBottomPortsOnLine line) :
    M.maximalOvSegmentOf (M.portEdge port) ∈ M.ovSegmentsOfLine line := by
  classical
  obtain ⟨_, _, hline⟩ := (M.mem_collisionBottomPortsOnLine line port).mp hport
  show M.maximalOvSegmentOf (M.portEdge port) ∈
    (M.edgesOfLine line).image M.maximalOvSegmentOf
  exact Finset.mem_image.mpr
    ⟨M.portEdge port, (M.mem_edgesOfLine line _).mpr hline, rfl⟩

theorem card_collisionBottomPortsOnLine_le (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (line : M.Line) :
    (M.collisionBottomPortsOnLine line).card ≤
      (M.ovSegmentsOfLine line).card :=
  Finset.card_le_card_of_injOn _
    (fun _ hport => Finset.mem_coe.mpr
      (M.mapsTo_maximalOvSegmentOf_portEdge line (Finset.mem_coe.mp hport)))
    (M.injOn_maximalOvSegmentOf_portEdge hpath line)


/-- The collisions lying on a given line. -/
def collisionsOnLine (M : RawIncidence) (line : M.Line) : Finset M.Atom := by
  classical
  exact (M.atomsOnLine line).filter fun atom => M.atomKind atom = .C

@[simp] theorem mem_collisionsOnLine (M : RawIncidence) (line : M.Line)
    (atom : M.Atom) :
    atom ∈ M.collisionsOnLine line ↔
      M.AtomOnLine atom line ∧ M.atomKind atom = .C := by
  classical
  simp [collisionsOnLine]

/-- **A line's collision bottom ports count its collisions.**

A collision has two bottom ports reaching two distinct lines, so exactly one of
them lies on any given line through it. -/
theorem card_collisionBottomPortsOnLine (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (line : M.Line) :
    (M.collisionBottomPortsOnLine line).card =
      (M.collisionsOnLine line).card := by
  classical
  refine Finset.card_bij (fun port _ => M.portAtom port) ?_ ?_ ?_
  · intro port hport
    obtain ⟨_, hkind, hline⟩ := (M.mem_collisionBottomPortsOnLine line port).mp hport
    exact (M.mem_collisionsOnLine line _).mpr ⟨⟨port, rfl, hline⟩, hkind⟩
  · intro first hfirst second hsecond heq
    obtain ⟨hfirstSide, _, hfirstLine⟩ :=
      (M.mem_collisionBottomPortsOnLine line first).mp hfirst
    obtain ⟨hsecondSide, _, hsecondLine⟩ :=
      (M.mem_collisionBottomPortsOnLine line second).mp hsecond
    have hpair := M.bottomPortPair hbottom (M.portAtom first)
    have hfirstMem : first ∈ M.bottomPortsAt (M.portAtom first) :=
      (M.mem_bottomPortsAt _ first).mpr ⟨rfl, hfirstSide⟩
    have hsecondMem : second ∈ M.bottomPortsAt (M.portAtom first) :=
      (M.mem_bottomPortsAt _ second).mpr ⟨heq.symm, hsecondSide⟩
    rw [hpair.exact_ports, Finset.mem_insert, Finset.mem_singleton] at hfirstMem
    rw [hpair.exact_ports, Finset.mem_insert, Finset.mem_singleton] at hsecondMem
    have hne := BottomPortPair.lineOfPortEdge_ne hpath hpair
    rcases hfirstMem with hf | hf <;> rcases hsecondMem with hs | hs
    · rw [hf, hs]
    · exact absurd (by rw [← hf, ← hs]; exact hfirstLine.trans hsecondLine.symm)
        hne
    · exact absurd (by rw [← hs, ← hf]; exact hsecondLine.trans hfirstLine.symm)
        hne
    · rw [hf, hs]
  · intro atom hatom
    obtain ⟨honLine, hkind⟩ := (M.mem_collisionsOnLine line atom).mp hatom
    have hmem : line ∈ M.linesAtAtom atom := (M.mem_linesAtAtom atom line).mpr honLine
    rw [M.linesAtAtom_eq_bottomLinesAtAtom hpath htop hbottom atom] at hmem
    obtain ⟨port, hport, hline⟩ := Finset.mem_image.mp hmem
    obtain ⟨hportAtom, hportSide⟩ := (M.mem_bottomPortsAt atom port).mp hport
    refine ⟨port, ?_, hportAtom⟩
    exact (M.mem_collisionBottomPortsOnLine line port).mpr
      ⟨hportSide, by rw [hportAtom]; exact hkind, hline⟩


/-- **A line has at least as many ov-segments as collisions.**

The count in its intended terms, immediate from the port count and the
bijection. -/
theorem card_collisionsOnLine_le (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (line : M.Line) :
    (M.collisionsOnLine line).card ≤ (M.ovSegmentsOfLine line).card := by
  rw [← M.card_collisionBottomPortsOnLine hpath htop hbottom line]
  exact M.card_collisionBottomPortsOnLine_le hpath line


/-- A nonempty top end has no `O`-serial successor: it is on no atom's bottom
side. -/
theorem not_oSerialNext_of_topEnd (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {edge : M.Edge} (hend : M.IsTopEnd edge)
    (hnonempty : M.edgeForm edge ≠ .emptyEnd) (other : M.Edge) :
    ¬ M.OSerialNext edge other := by
  rintro ⟨overlap, _, hserial⟩
  exact hpath.not_edgeAtAtomOnSide_bottom_of_topEnd hend hnonempty overlap
    hserial.1

/-- **A line has one more ov-segment than collisions, at least.**

The segment of the line's top end carries no collision below it, so it is
outside the image of the collision ports, and the image already has one segment
per collision. -/
theorem card_collisionsOnLine_add_one_le (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (line : M.Line) :
    (M.collisionsOnLine line).card + 1 ≤ (M.ovSegmentsOfLine line).card := by
  classical
  rw [← M.card_collisionBottomPortsOnLine hpath htop hbottom line]
  by_cases hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · have hcollisions : M.collisionBottomPortsOnLine line = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun port hport => ?_
      obtain ⟨hside, hkind, hline⟩ :=
        (M.mem_collisionBottomPortsOnLine line port).mp hport
      have hatom : M.portAtom port ∈ M.atomsOnLine line :=
        (M.mem_atomsOnLine line _).mpr ⟨port, rfl, hline⟩
      rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line hempty] at hatom
      simp at hatom
    rw [hcollisions, Finset.card_empty, Nat.zero_add]
    refine Finset.card_pos.mpr ⟨M.maximalOvSegmentOf
      (hpath.lineEnds.bottomEndOf line).1, ?_⟩
    show M.maximalOvSegmentOf (hpath.lineEnds.bottomEndOf line).1 ∈
      (M.edgesOfLine line).image M.maximalOvSegmentOf
    exact Finset.mem_image.mpr ⟨_, (M.mem_edgesOfLine line _).mpr
      (hpath.lineEnds.lineOfEdge_bottomEndOf line), rfl⟩
  · obtain ⟨htopNonempty, _⟩ :=
      hpath.exists_traversal_of_bottom_not_emptyEnd line hempty
    set topSegment := M.maximalOvSegmentOf (hpath.lineEnds.topEndOf line).1
      with htopSegment
    have hmemTop : topSegment ∈ M.ovSegmentsOfLine line := by
      show topSegment ∈ (M.edgesOfLine line).image M.maximalOvSegmentOf
      exact Finset.mem_image.mpr ⟨_, (M.mem_edgesOfLine line _).mpr
        (hpath.lineEnds.lineOfEdge_topEndOf line), rfl⟩
    have hnotMem : topSegment ∉
        (M.collisionBottomPortsOnLine line).image
          fun port => M.maximalOvSegmentOf (M.portEdge port) := by
      intro hmem
      obtain ⟨port, hport, heq⟩ := Finset.mem_image.mp hmem
      obtain ⟨hside, hkind, _⟩ :=
        (M.mem_collisionBottomPortsOnLine line port).mp hport
      have hclass : M.SameMaximalOvSegment (M.portEdge port)
          (hpath.lineEnds.topEndOf line).1 :=
        (M.maximalOvSegmentEdges_eq_iff _ _).mp (congrArg Subtype.val heq)
      have hedge : M.portEdge port = (hpath.lineEnds.topEndOf line).1 :=
        M.eq_of_sameMaximalOvSegment_of_no_next hpath
          (M.not_oSerialNext_of_collision_bottomPort hpath hside hkind)
          (M.not_oSerialNext_of_topEnd hpath (hpath.lineEnds.topEndOf line).2
            htopNonempty) hclass
      refine hpath.not_edgeAtAtomOnSide_bottom_of_topEnd
        (hpath.lineEnds.topEndOf line).2 htopNonempty (M.portAtom port) ?_
      rw [← hedge]
      exact ⟨port, (M.mem_portsAtAtomOnSide _ _ port).mpr ⟨rfl, hside⟩, rfl⟩
    have hsub : (M.collisionBottomPortsOnLine line).image
        (fun port => M.maximalOvSegmentOf (M.portEdge port)) ⊆
        M.ovSegmentsOfLine line := by
      intro segment hsegment
      obtain ⟨port, hport, rfl⟩ := Finset.mem_image.mp hsegment
      exact M.mapsTo_maximalOvSegmentOf_portEdge line hport
    have hcard : ((M.collisionBottomPortsOnLine line).image
        fun port => M.maximalOvSegmentOf (M.portEdge port)).card =
        (M.collisionBottomPortsOnLine line).card :=
      Finset.card_image_of_injOn (M.injOn_maximalOvSegmentOf_portEdge hpath line)
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨topSegment, hmemTop, hnotMem⟩)
    omega


/-! ## The mirror statements, at the bottom of a segment -/

/-- **A chain member with no predecessor is the first one.** -/
theorem eq_head_of_isChain_of_no_previous {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α) (hne : l ≠ []), l.IsChain R → ∀ a ∈ l,
      (∀ b : α, ¬ R b a) → a = l.head hne := by
  intro l
  induction l with
  | nil =>
      intro hne _ _ _ _
      exact absurd rfl hne
  | cons x rest ih =>
      intro hne hchain a ha hno
      cases rest with
      | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          simpa [List.head] using ha
      | cons y tail =>
          cases hchain with
          | cons_cons hxy hrest =>
              simp only [List.mem_cons] at ha
              rcases ha with rfl | ha
              · rfl
              · have hy : a = y :=
                  ih (by simp) hrest a (List.mem_cons.mpr ha) hno
                exact absurd hxy (by rw [← hy] at hxy ⊢; exact hno x)

/-- **The edge above a collision starts its ov-segment.** -/
theorem eq_firstEdge_of_cAtom_below (M : RawIncidence)
    (h : M.LinePathWellFormed) {atom : M.Atom} (hkind : M.atomKind atom = .C)
    {lower upper : M.Edge} (hserial : M.SerialAt atom lower upper)
    {segment : M.OvSegment} (hmem : upper ∈ segment.edges) :
    upper = segment.firstEdge :=
  eq_head_of_isChain_of_no_previous segment.edges segment.nonempty
    segment.chain upper hmem
    (fun other => M.not_oSerialNext_of_cAtom_below h hkind hserial other)

/-- **An ov-segment has one edge with no predecessor.** -/
theorem eq_of_sameMaximalOvSegment_of_no_previous (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {first second : M.Edge}
    (hfirst : ∀ other : M.Edge, ¬ M.OSerialNext other first)
    (hsecond : ∀ other : M.Edge, ¬ M.OSerialNext other second)
    (hsame : M.SameMaximalOvSegment first second) : first = second := by
  obtain ⟨segment, _, hmem, hedges⟩ :=
    OvSegment.LinePathWellFormed.exists_isMaximal_ovSegment_containing hpath
      first
  have hsecondMem : second ∈ segment.edges := by
    rw [← List.mem_toFinset, hedges, M.mem_maximalOvSegmentEdges]
    exact hsame
  have hfirstHead : first = segment.firstEdge :=
    eq_head_of_isChain_of_no_previous segment.edges segment.nonempty
      segment.chain first hmem hfirst
  have hsecondHead : second = segment.firstEdge :=
    eq_head_of_isChain_of_no_previous segment.edges segment.nonempty
      segment.chain second hsecondMem hsecond
  rw [hfirstHead, hsecondHead]


/-! ## The top-port mirror -/

/-- Every atom's two top ports reach two distinct lines. -/
theorem card_topLinesAtAtom (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) : (M.topLinesAtAtom atom).card = 2 := by
  classical
  have hsub := M.bottomLinesAtAtom_subset_topLinesAtAtom hpath atom
  have hbot := M.card_bottomLinesAtAtom hpath hbottom atom
  have htopcard : (M.topLinesAtAtom atom).card ≤ 2 := by
    unfold topLinesAtAtom
    exact le_trans Finset.card_image_le (le_of_eq (htop atom))
  have heq : M.bottomLinesAtAtom atom = M.topLinesAtAtom atom :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq]
  exact hbot

theorem linesAtAtom_eq_topLinesAtAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    M.linesAtAtom atom = M.topLinesAtAtom atom := by
  classical
  have hsub := M.bottomLinesAtAtom_subset_topLinesAtAtom hpath atom
  have hbot := M.card_bottomLinesAtAtom hpath hbottom atom
  have htopcard : (M.topLinesAtAtom atom).card ≤ 2 := by
    unfold topLinesAtAtom
    exact le_trans Finset.card_image_le (le_of_eq (htop atom))
  have heq : M.bottomLinesAtAtom atom = M.topLinesAtAtom atom :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [M.linesAtAtom_eq_bottomLinesAtAtom hpath htop hbottom atom, heq]

/-- The top ports of one atom reach distinct lines. -/
theorem injOn_lineOfPortEdge_topPortsAt (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    Set.InjOn (fun port => M.lineOfEdge (M.portEdge port))
      (M.topPortsAt atom) := by
  classical
  refine Finset.card_image_iff.mp ?_
  rw [show (M.topPortsAt atom).image
      (fun port => M.lineOfEdge (M.portEdge port)) = M.topLinesAtAtom atom from
    rfl, M.card_topLinesAtAtom hpath htop hbottom atom, htop atom]

/-- The top ports of collisions whose edge lies on a given line. -/
def collisionTopPortsOnLine (M : RawIncidence) (line : M.Line) :
    Finset M.Port := by
  classical
  exact M.portFinset.filter fun port =>
    M.portSide port = .top ∧ M.atomKind (M.portAtom port) = .C ∧
      M.lineOfEdge (M.portEdge port) = line

@[simp] theorem mem_collisionTopPortsOnLine (M : RawIncidence) (line : M.Line)
    (port : M.Port) :
    port ∈ M.collisionTopPortsOnLine line ↔
      M.portSide port = .top ∧ M.atomKind (M.portAtom port) = .C ∧
        M.lineOfEdge (M.portEdge port) = line := by
  classical
  simp [collisionTopPortsOnLine]

/-- The edge above a collision has no `O`-serial predecessor. -/
theorem not_oSerialNext_of_collision_topPort (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {port : M.Port}
    (hside : M.portSide port = .top)
    (hkind : M.atomKind (M.portAtom port) = .C) (other : M.Edge) :
    ¬ M.OSerialNext other (M.portEdge port) := by
  obtain ⟨lower, hserial⟩ := hpath.exists_serialAt_of_top_incidence
    (atom := M.portAtom port)
    ⟨port, (M.mem_portsAtAtomOnSide _ _ port).mpr ⟨rfl, hside⟩, rfl⟩
  exact M.not_oSerialNext_of_cAtom_below hpath hkind hserial other

theorem injOn_maximalOvSegmentOf_topPortEdge (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (line : M.Line) :
    Set.InjOn (fun port => M.maximalOvSegmentOf (M.portEdge port))
      (M.collisionTopPortsOnLine line) := by
  intro first hfirst second hsecond heq
  obtain ⟨hfirstSide, hfirstKind, _⟩ :=
    (M.mem_collisionTopPortsOnLine line first).mp (Finset.mem_coe.mp hfirst)
  obtain ⟨hsecondSide, hsecondKind, _⟩ :=
    (M.mem_collisionTopPortsOnLine line second).mp (Finset.mem_coe.mp hsecond)
  have hclass :
      M.SameMaximalOvSegment (M.portEdge first) (M.portEdge second) :=
    (M.maximalOvSegmentEdges_eq_iff _ _).mp (congrArg Subtype.val heq)
  have hedge : M.portEdge first = M.portEdge second :=
    M.eq_of_sameMaximalOvSegment_of_no_previous hpath
      (M.not_oSerialNext_of_collision_topPort hpath hfirstSide hfirstKind)
      (M.not_oSerialNext_of_collision_topPort hpath hsecondSide hsecondKind)
      hclass
  exact M.port_eq_of_portEdge_of_portSide hpath rfl hfirstSide hedge.symm
    hsecondSide

/-- **A line's collision top ports count its collisions.** -/
theorem card_collisionTopPortsOnLine (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (line : M.Line) :
    (M.collisionTopPortsOnLine line).card =
      (M.collisionsOnLine line).card := by
  classical
  refine Finset.card_bij (fun port _ => M.portAtom port) ?_ ?_ ?_
  · intro port hport
    obtain ⟨_, hkind, hline⟩ := (M.mem_collisionTopPortsOnLine line port).mp hport
    exact (M.mem_collisionsOnLine line _).mpr ⟨⟨port, rfl, hline⟩, hkind⟩
  · intro first hfirst second hsecond heq
    obtain ⟨hfirstSide, _, hfirstLine⟩ :=
      (M.mem_collisionTopPortsOnLine line first).mp hfirst
    obtain ⟨hsecondSide, _, hsecondLine⟩ :=
      (M.mem_collisionTopPortsOnLine line second).mp hsecond
    refine M.injOn_lineOfPortEdge_topPortsAt hpath htop hbottom
      (M.portAtom first) ?_ ?_ ?_
    · exact Finset.mem_coe.mpr ((M.mem_topPortsAt _ first).mpr ⟨rfl, hfirstSide⟩)
    · exact Finset.mem_coe.mpr
        ((M.mem_topPortsAt _ second).mpr ⟨heq.symm, hsecondSide⟩)
    · exact hfirstLine.trans hsecondLine.symm
  · intro atom hatom
    obtain ⟨honLine, hkind⟩ := (M.mem_collisionsOnLine line atom).mp hatom
    have hmem : line ∈ M.linesAtAtom atom :=
      (M.mem_linesAtAtom atom line).mpr honLine
    rw [M.linesAtAtom_eq_topLinesAtAtom hpath htop hbottom atom] at hmem
    obtain ⟨port, hport, hline⟩ := Finset.mem_image.mp hmem
    obtain ⟨hportAtom, hportSide⟩ := (M.mem_topPortsAt atom port).mp hport
    refine ⟨port, ?_, hportAtom⟩
    exact (M.mem_collisionTopPortsOnLine line port).mpr
      ⟨hportSide, by rw [hportAtom]; exact hkind, hline⟩


/-! ## The segment above a collision has its lower slot filled -/

/-- The edge above a collision is the first edge of the oriented representative
of its ov-segment. -/
theorem firstEdge_orientedCSkeletonEdge_of_collision_topPort (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {port : M.Port}
    (hside : M.portSide port = .top)
    (hkind : M.atomKind (M.portAtom port) = .C) :
    (M.orientedCSkeletonEdge hpath
        (M.maximalOvSegmentOf (M.portEdge port))).firstEdge =
      M.portEdge port := by
  classical
  obtain ⟨lower, hserial⟩ := hpath.exists_serialAt_of_top_incidence
    (atom := M.portAtom port)
    ⟨port, (M.mem_portsAtAtomOnSide _ _ port).mpr ⟨rfl, hside⟩, rfl⟩
  have hmem : M.portEdge port ∈
      (M.orientedCSkeletonEdge hpath
        (M.maximalOvSegmentOf (M.portEdge port))).edges := by
    rw [← List.mem_toFinset,
      M.orientedCSkeletonEdge_toFinset hpath
        (M.maximalOvSegmentOf (M.portEdge port))]
    exact M.mem_maximalOvSegmentOf (M.portEdge port)
  exact (M.eq_firstEdge_of_cAtom_below hpath hkind hserial hmem).symm

/-- **The ov-segment above a collision has a retained endpoint below it.**

The oriented representative's lower boundary is the top side of its first edge,
and that first edge is the edge above the collision. -/
theorem card_cAtomsAtEdgeSide_firstEdge_of_collision_topPort (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {port : M.Port}
    (hside : M.portSide port = .top)
    (hkind : M.atomKind (M.portAtom port) = .C) :
    (M.cAtomsAtEdgeSide (M.orientedCSkeletonEdge hpath
        (M.maximalOvSegmentOf (M.portEdge port))).firstEdge .top).card = 1 := by
  classical
  refine le_antisymm (M.card_cAtomsAtEdgeSide_le_one hpath _ _) ?_
  refine Finset.card_pos.mpr ⟨⟨M.portAtom port, hkind⟩, ?_⟩
  rw [M.mem_cAtomsAtEdgeSide,
    M.firstEdge_orientedCSkeletonEdge_of_collision_topPort hpath hside hkind]
  exact ⟨port, (M.mem_portsAtAtomOnSide _ _ port).mpr ⟨rfl, hside⟩, rfl⟩

/-- **The ov-segment above a collision fills at least one endpoint slot.**

It is a bond exactly when the other slot is filled too. -/
theorem one_le_cSkeletonEndpointSlotNumber_of_collision_topPort
    (M : RawIncidence) (hpath : M.LinePathWellFormed) {port : M.Port}
    (hside : M.portSide port = .top)
    (hkind : M.atomKind (M.portAtom port) = .C) :
    1 ≤ M.cSkeletonEndpointSlotNumber hpath
      (M.maximalOvSegmentOf (M.portEdge port)) := by
  have hcard :=
    M.card_cAtomsAtEdgeSide_firstEdge_of_collision_topPort hpath hside hkind
  have hslot : M.cSkeletonEndpointSlotNumber hpath
        (M.maximalOvSegmentOf (M.portEdge port)) =
      (M.cAtomsAtEdgeSide (M.orientedCSkeletonEdge hpath
          (M.maximalOvSegmentOf (M.portEdge port))).firstEdge .top).card +
        (M.cAtomsAtEdgeSide (M.orientedCSkeletonEdge hpath
          (M.maximalOvSegmentOf (M.portEdge port))).lastEdge .bottom).card :=
    rfl
  omega


/-! ## The only edge with nothing above it is the top end -/

/-- **An edge of a traversal with no atom above it is the traversal's top
edge.** -/
theorem LineTraversal.eq_top_of_no_atom_above {M : RawIncidence}
    {incoming top : M.Edge} {startAtom : M.Atom}
    (walk : M.LineTraversal incoming startAtom top) :
    ∀ edge ∈ walk.edges,
      (∀ atom : M.Atom, ¬ M.EdgeAtAtomOnSide atom .bottom edge) →
      edge = top := by
  induction walk with
  | @finish incoming top atom serial =>
      intro edge hedge hno
      simp only [LineTraversal.edges, List.mem_cons, List.not_mem_nil,
        or_false] at hedge
      rcases hedge with rfl | rfl
      · exact absurd serial.1 (hno atom)
      · rfl
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro edge hedge hno
      simp only [LineTraversal.edges, List.mem_cons] at hedge
      rcases hedge with rfl | hedge
      · exact absurd serial.1 (hno child)
      · exact ih edge hedge hno

/-- **A chain reaches its last element from every member.** -/
theorem transGen_getLast_of_isChain {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α) (hne : l ≠ []), l.IsChain R → ∀ a ∈ l,
      a = l.getLast hne ∨ Relation.TransGen R a (l.getLast hne) := by
  intro l
  induction l with
  | nil =>
      intro hne _ _ _
      exact absurd rfl hne
  | cons x rest ih =>
      intro hne hchain a ha
      cases rest with
      | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          exact Or.inl (by simpa [List.getLast] using ha)
      | cons y tail =>
          cases hchain with
          | cons_cons hxy hrest =>
              rw [List.getLast_cons (by simp)]
              simp only [List.mem_cons] at ha
              rcases ha with rfl | ha
              · rcases ih (by simp) hrest y (by simp) with hy | hy
                · exact Or.inr (hy ▸ Relation.TransGen.single hxy)
                · exact Or.inr (Relation.TransGen.head hxy hy)
              · exact ih (by simp) hrest a (List.mem_cons.mpr ha)


/-- **The last edge of a maximal ov-segment has no `O`-serial successor.**

A successor would lie in the segment by maximality, and the chain reaches its
last edge from there, closing an `O`-serial cycle. -/
theorem not_oSerialNext_lastEdge (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {segment : M.OvSegment}
    (hmax : segment.IsMaximal) (other : M.Edge) :
    ¬ M.OSerialNext segment.lastEdge other := by
  intro hnext
  have hmem : other ∈ segment.edges :=
    hmax.mem_of_oSerialNext_of_mem hpath segment.lastEdge_mem hnext
  rcases transGen_getLast_of_isChain segment.edges segment.nonempty
    segment.chain other hmem with heq | htrans
  · rw [heq] at hnext
    exact OvSegment.LinePathWellFormed.oSerialNext_transGen_irrefl hpath _
      (Relation.TransGen.single hnext)
  · exact OvSegment.LinePathWellFormed.oSerialNext_transGen_irrefl hpath _
      (Relation.TransGen.head hnext htrans)


/-- **A maximal segment whose last edge carries no collision above it ends the
line.**

An overlap above the last edge would give an `O`-serial successor, which
maximality forbids, so nothing at all sits above it, and the only such edge of a
line is its top end. -/
theorem lastEdge_eq_topEnd_of_no_cAtom_above (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {line : M.Line}
    (hnonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd)
    {segment : M.OvSegment} (hmax : segment.IsMaximal)
    (hline : M.lineOfEdge segment.lastEdge = line)
    (hno : ∀ atom : M.CAtom,
      ¬ M.EdgeAtAtomOnSide atom.1 .bottom segment.lastEdge) :
    segment.lastEdge = (hpath.lineEnds.topEndOf line).1 := by
  classical
  obtain ⟨_, startAtom, walk, _, _, hfinset⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd line hnonempty
  have hmem : segment.lastEdge ∈ walk.edges := by
    rw [← List.mem_toFinset, hfinset, M.mem_edgesOfLine]
    exact hline
  refine walk.eq_top_of_no_atom_above segment.lastEdge hmem ?_
  intro atom hatom
  cases hkind : M.atomKind atom with
  | C => exact hno ⟨atom, hkind⟩ hatom
  | O =>
      obtain ⟨port, hportAtom, hportSide, hportEdge⟩ :=
        (M.edgeAtAtomOnSide_iff atom .bottom segment.lastEdge).mp hatom
      obtain ⟨upper, hserial⟩ := hpath.exists_serialAt_portEdge
        ((M.mem_bottomPortsAt atom port).mpr ⟨hportAtom, hportSide⟩)
      rw [hportEdge] at hserial
      exact M.not_oSerialNext_lastEdge hpath hmax upper ⟨atom, hkind, hserial⟩


/-! ## At most one collision of a line has a non-bond segment above it -/

/-- A collision whose segment above is not a bond has that segment reaching the
line's top end. -/
theorem sameMaximalOvSegment_topEnd_of_collisionTopPort_of_not_bond
    (M : RawIncidence) (hpath : M.LinePathWellFormed) {line : M.Line}
    (hnonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd)
    {port : M.Port} (hport : port ∈ M.collisionTopPortsOnLine line)
    (hnot : M.cSkeletonEdgeForm hpath
      (M.maximalOvSegmentOf (M.portEdge port)) ≠ .bond) :
    M.SameMaximalOvSegment (M.portEdge port)
      (hpath.lineEnds.topEndOf line).1 := by
  classical
  obtain ⟨hside, hkind, hlinePort⟩ :=
    (M.mem_collisionTopPortsOnLine line port).mp hport
  have hlastMem : (M.orientedCSkeletonEdge hpath
      (M.maximalOvSegmentOf (M.portEdge port))).lastEdge ∈
      (M.maximalOvSegmentOf (M.portEdge port)).1 := by
    rw [← M.orientedCSkeletonEdge_toFinset hpath
      (M.maximalOvSegmentOf (M.portEdge port)), List.mem_toFinset]
    exact OvSegment.lastEdge_mem _
  have hsameLast : M.SameMaximalOvSegment (M.portEdge port)
      (M.orientedCSkeletonEdge hpath
        (M.maximalOvSegmentOf (M.portEdge port))).lastEdge :=
    (M.mem_maximalOvSegmentEdges _ _).mp hlastMem
  have hline : M.lineOfEdge (M.orientedCSkeletonEdge hpath
      (M.maximalOvSegmentOf (M.portEdge port))).lastEdge = line := by
    rw [← M.lineOfEdge_eq_of_sameMaximalOvSegment hsameLast]
    exact hlinePort
  have hlower :=
    M.card_cAtomsAtEdgeSide_firstEdge_of_collision_topPort hpath hside hkind
  have hslot : M.cSkeletonEndpointSlotNumber hpath
        (M.maximalOvSegmentOf (M.portEdge port)) =
      (M.cAtomsAtEdgeSide (M.orientedCSkeletonEdge hpath
          (M.maximalOvSegmentOf (M.portEdge port))).firstEdge .top).card +
        (M.cAtomsAtEdgeSide (M.orientedCSkeletonEdge hpath
          (M.maximalOvSegmentOf (M.portEdge port))).lastEdge .bottom).card :=
    rfl
  have hnotTwo : M.cSkeletonEndpointSlotNumber hpath
      (M.maximalOvSegmentOf (M.portEdge port)) ≠ 2 := by
    intro htwo
    exact hnot ((M.cSkeletonEdgeForm_eq_bond_iff hpath _).mpr htwo)
  have hupperLe := M.card_cAtomsAtEdgeSide_le_one hpath
    (M.orientedCSkeletonEdge hpath
      (M.maximalOvSegmentOf (M.portEdge port))).lastEdge .bottom
  have hupper : (M.cAtomsAtEdgeSide (M.orientedCSkeletonEdge hpath
      (M.maximalOvSegmentOf (M.portEdge port))).lastEdge .bottom).card = 0 := by
    omega
  have hno : ∀ atom : M.CAtom, ¬ M.EdgeAtAtomOnSide atom.1 .bottom
      (M.orientedCSkeletonEdge hpath
        (M.maximalOvSegmentOf (M.portEdge port))).lastEdge := by
    intro atom hatom
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hupper
    exact hupper atom ((M.mem_cAtomsAtEdgeSide _ _ atom).mpr hatom)
  have hlast := M.lastEdge_eq_topEnd_of_no_cAtom_above hpath hnonempty
    (M.orientedCSkeletonEdge_isMaximal hpath
      (M.maximalOvSegmentOf (M.portEdge port))) hline hno
  rw [hlast] at hsameLast
  exact hsameLast

/-- **At most one collision of a line has a non-bond segment above it.** -/
theorem eq_of_collisionTopPorts_of_not_bond (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {line : M.Line}
    (hnonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd)
    {first second : M.Port}
    (hfirst : first ∈ M.collisionTopPortsOnLine line)
    (hsecond : second ∈ M.collisionTopPortsOnLine line)
    (hfirstNot : M.cSkeletonEdgeForm hpath
      (M.maximalOvSegmentOf (M.portEdge first)) ≠ .bond)
    (hsecondNot : M.cSkeletonEdgeForm hpath
      (M.maximalOvSegmentOf (M.portEdge second)) ≠ .bond) :
    first = second := by
  obtain ⟨hfirstSide, hfirstKind, _⟩ :=
    (M.mem_collisionTopPortsOnLine line first).mp hfirst
  obtain ⟨hsecondSide, hsecondKind, _⟩ :=
    (M.mem_collisionTopPortsOnLine line second).mp hsecond
  have hsame : M.SameMaximalOvSegment (M.portEdge first) (M.portEdge second) :=
    M.sameMaximalOvSegment_trans
      (M.sameMaximalOvSegment_topEnd_of_collisionTopPort_of_not_bond hpath
        hnonempty hfirst hfirstNot)
      (M.sameMaximalOvSegment_symm
        (M.sameMaximalOvSegment_topEnd_of_collisionTopPort_of_not_bond hpath
          hnonempty hsecond hsecondNot))
  have hedge : M.portEdge first = M.portEdge second :=
    M.eq_of_sameMaximalOvSegment_of_no_previous hpath
      (M.not_oSerialNext_of_collision_topPort hpath hfirstSide hfirstKind)
      (M.not_oSerialNext_of_collision_topPort hpath hsecondSide hsecondKind)
      hsame
  exact M.port_eq_of_portEdge_of_portSide hpath rfl hfirstSide hedge.symm
    hsecondSide


/-- The `C`-skeleton bonds carried by a line. -/
noncomputable def bondsOnLine (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (line : M.Line) :
    Finset M.CSkeletonEdge := by
  classical
  exact (M.ovSegmentsOfLine line).filter fun segment =>
    M.cSkeletonEdgeForm hpath segment = .bond

/-- **A line carries at most one more collision than bonds.**

Each collision has the ov-segment above it, those segments are distinct, and all
but at most one of them is a bond. -/
theorem card_collisionsOnLine_le_card_bondsOnLine_add_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (line : M.Line) :
    (M.collisionsOnLine line).card ≤ (M.bondsOnLine hpath line).card + 1 := by
  classical
  by_cases hempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · have hzero : M.collisionsOnLine line = ∅ := by
      unfold collisionsOnLine
      rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line hempty]
      exact Finset.filter_empty _
    rw [hzero, Finset.card_empty]
    omega
  · rw [← M.card_collisionTopPortsOnLine hpath htop hbottom line]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := M.collisionTopPortsOnLine line)
      (p := fun port : M.Port => M.cSkeletonEdgeForm hpath
        (M.maximalOvSegmentOf (M.portEdge port)) = .bond)
    have hbond : ((M.collisionTopPortsOnLine line).filter
        fun port : M.Port => M.cSkeletonEdgeForm hpath
          (M.maximalOvSegmentOf (M.portEdge port)) = .bond).card ≤
        (M.bondsOnLine hpath line).card := by
      refine Finset.card_le_card_of_injOn
        (fun port => M.maximalOvSegmentOf (M.portEdge port)) ?_ ?_
      · intro port hport
        obtain ⟨hmem, hform⟩ :=
          Finset.mem_filter.mp (Finset.mem_coe.mp hport)
        obtain ⟨_, _, hline⟩ :=
          (M.mem_collisionTopPortsOnLine line port).mp hmem
        refine Finset.mem_coe.mpr ?_
        show M.maximalOvSegmentOf (M.portEdge port) ∈
          (M.ovSegmentsOfLine line).filter fun segment =>
            M.cSkeletonEdgeForm hpath segment = .bond
        refine Finset.mem_filter.mpr ⟨?_, hform⟩
        show M.maximalOvSegmentOf (M.portEdge port) ∈
          (M.edgesOfLine line).image M.maximalOvSegmentOf
        exact Finset.mem_image.mpr
          ⟨M.portEdge port, (M.mem_edgesOfLine line _).mpr hline, rfl⟩
      · intro a ha b hb heq
        refine M.injOn_maximalOvSegmentOf_topPortEdge hpath line ?_ ?_ heq
        · exact Finset.mem_coe.mpr
            (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
        · exact Finset.mem_coe.mpr
            (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
    have hnotbond : ((M.collisionTopPortsOnLine line).filter
        fun port : M.Port => ¬ (M.cSkeletonEdgeForm hpath
          (M.maximalOvSegmentOf (M.portEdge port)) = .bond)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a ha b hb
      obtain ⟨haMem, haNot⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbMem, hbNot⟩ := Finset.mem_filter.mp hb
      exact M.eq_of_collisionTopPorts_of_not_bond hpath hempty haMem hbMem
        haNot hbNot
    omega


/-! ## Summing the per-line inequality -/

/-- The collisions incident to a line in the collision-only graph are exactly
the collisions on that line. -/
theorem card_incidentEdges_eq_card_collisionsOnLine (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (line : M.Line) :
    ((M.cCollisionLineGraph hbottom).incidentEdges line).card =
      (M.collisionsOnLine line).card := by
  classical
  have hpair : ∀ atom : M.Atom, line ∈ M.lineEndpoints hbottom atom ↔
      M.AtomOnLine atom line := by
    intro atom
    rw [← M.mem_linesAtAtom atom line,
      M.linesAtAtom_eq_bottomLinesAtAtom hpath htop hbottom atom,
      M.bottomLinesAtAtom_eq_pair hbottom atom, Finset.mem_insert,
      Finset.mem_singleton]
    exact Sym2.mem_iff
  refine Finset.card_bij (fun atom _ => atom.1) ?_ ?_ ?_
  · intro atom hatom
    have hmem : line ∈ M.lineEndpoints hbottom atom.1 := by
      simpa [FiniteUndirectedMultigraph.incidentEdges, cCollisionLineGraph]
        using hatom
    exact (M.mem_collisionsOnLine line atom.1).mpr
      ⟨(hpair atom.1).mp hmem, atom.2⟩
  · intro first _ second _ heq
    exact Subtype.ext heq
  · intro atom hatom
    obtain ⟨honLine, hkind⟩ := (M.mem_collisionsOnLine line atom).mp hatom
    refine ⟨⟨atom, hkind⟩, ?_, rfl⟩
    simpa [FiniteUndirectedMultigraph.incidentEdges, cCollisionLineGraph]
      using (hpair atom).mpr honLine

/-- **Twice the collisions is at most the bonds plus the lines.**

Summing the per-line inequality, with the handshake count on the left. -/
theorem two_mul_card_cAtom_le_sum_card_bondsOnLine (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    2 * Fintype.card M.CAtom ≤
      (∑ line : M.Line, (M.bondsOnLine hpath line).card) +
        Fintype.card M.Line := by
  classical
  have hhandshake :=
    M.sum_card_incidentEdges_cCollisionLineGraph hpath hbottom
  have hrewrite : (∑ line : M.Line,
      ((M.cCollisionLineGraph hbottom).incidentEdges line).card) =
      ∑ line : M.Line, (M.collisionsOnLine line).card :=
    Finset.sum_congr rfl fun line _ =>
      M.card_incidentEdges_eq_card_collisionsOnLine hpath htop hbottom line
  have hle : (∑ line : M.Line, (M.collisionsOnLine line).card) ≤
      ∑ line : M.Line, ((M.bondsOnLine hpath line).card + 1) :=
    Finset.sum_le_sum fun line _ =>
      M.card_collisionsOnLine_le_card_bondsOnLine_add_one hpath htop hbottom
        line
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.mul_one] at hle
  omega


/-! ## Bonds are partitioned by their line -/

/-- The line an ov-segment lies on. -/
noncomputable def lineOfSegment (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (segment : M.CSkeletonEdge) : M.Line :=
  M.lineOfEdge (M.orientedCSkeletonEdge hpath segment).firstEdge

theorem firstEdge_mem_segment (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (segment : M.CSkeletonEdge) :
    (M.orientedCSkeletonEdge hpath segment).firstEdge ∈ segment.1 := by
  rw [← M.orientedCSkeletonEdge_toFinset hpath segment, List.mem_toFinset]
  exact OvSegment.firstEdge_mem _

/-- **A segment meets a line exactly when it lies on it.** -/
theorem mem_ovSegmentsOfLine_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (line : M.Line)
    (segment : M.CSkeletonEdge) :
    segment ∈ M.ovSegmentsOfLine line ↔
      M.lineOfSegment hpath segment = line := by
  classical
  constructor
  · intro hmem
    obtain ⟨edge, hedge, hseg⟩ := Finset.mem_image.mp hmem
    have hline : M.lineOfEdge edge = line := (M.mem_edgesOfLine line edge).mp hedge
    have hval : segment.1 = M.maximalOvSegmentEdges edge :=
      (congrArg Subtype.val hseg).symm
    have hfirst := M.firstEdge_mem_segment hpath segment
    rw [hval] at hfirst
    have hsame : M.SameMaximalOvSegment edge
        (M.orientedCSkeletonEdge hpath segment).firstEdge :=
      (M.mem_maximalOvSegmentEdges _ _).mp hfirst
    rw [lineOfSegment, ← M.lineOfEdge_eq_of_sameMaximalOvSegment hsame]
    exact hline
  · intro hline
    refine Finset.mem_image.mpr
      ⟨(M.orientedCSkeletonEdge hpath segment).firstEdge, ?_, ?_⟩
    · exact (M.mem_edgesOfLine line _).mpr hline
    · have hclass : M.maximalOvSegmentEdges
          (M.orientedCSkeletonEdge hpath segment).firstEdge = segment.1 :=
        M.eq_of_mem_maximalOvSegments_of_mem
          (M.maximalOvSegmentEdges_mem_maximalOvSegments _) segment.2
          (M.self_mem_maximalOvSegmentEdges _)
          (M.firstEdge_mem_segment hpath segment)
      exact Subtype.ext hclass

theorem ovSegmentsOfLine_eq_filter (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (line : M.Line) :
    M.ovSegmentsOfLine line =
      Finset.univ.filter fun segment : M.CSkeletonEdge =>
        M.lineOfSegment hpath segment = line := by
  classical
  ext segment
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact M.mem_ovSegmentsOfLine_iff hpath line segment

/-- **The bonds are partitioned by the line they lie on.** -/
theorem card_cSkeletonBond_eq_sum_card_bondsOnLine (M : RawIncidence)
    (hpath : M.LinePathWellFormed) :
    Fintype.card (M.CSkeletonBond hpath) =
      ∑ line : M.Line, (M.bondsOnLine hpath line).card := by
  classical
  rw [Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun segment : M.CSkeletonEdge => M.lineOfSegment hpath segment)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun line _ => ?_
  congr 1
  show (Finset.univ.filter fun segment : M.CSkeletonEdge =>
      M.cSkeletonEdgeForm hpath segment = .bond).filter
      (fun segment => M.lineOfSegment hpath segment = line) =
    M.bondsOnLine hpath line
  rw [Finset.filter_filter]
  show _ = (M.ovSegmentsOfLine line).filter fun segment =>
    M.cSkeletonEdgeForm hpath segment = .bond
  rw [M.ovSegmentsOfLine_eq_filter hpath line, Finset.filter_filter]
  exact Finset.filter_congr fun segment _ => by tauto


/-- **The counting inequality, in the intended terms.**

Twice the collisions is at most the `C`-skeleton bonds plus the lines. -/
theorem two_mul_card_cAtom_le_card_cSkeletonBond (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    2 * Fintype.card M.CAtom ≤
      Fintype.card (M.CSkeletonBond hpath) + Fintype.card M.Line := by
  rw [M.card_cSkeletonBond_eq_sum_card_bondsOnLine hpath]
  exact M.two_mul_card_cAtom_le_sum_card_bondsOnLine hpath htop hbottom


/-! ## The C-skeleton adjacency respects the deleted cluster -/

theorem lastEdge_mem_segment (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (segment : M.CSkeletonEdge) :
    (M.orientedCSkeletonEdge hpath segment).lastEdge ∈ segment.1 := by
  rw [← M.orientedCSkeletonEdge_toFinset hpath segment, List.mem_toFinset]
  exact OvSegment.lastEdge_mem _

/-- The two boundary edges of a segment lie in one deleted cluster. -/
theorem deletedClusterOfEdge_firstEdge_eq_lastEdge (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (segment : M.CSkeletonEdge) :
    M.deletedClusterOfEdge (M.orientedCSkeletonEdge hpath segment).firstEdge =
      M.deletedClusterOfEdge
        (M.orientedCSkeletonEdge hpath segment).lastEdge := by
  have hclass : M.maximalOvSegmentEdges
      (M.orientedCSkeletonEdge hpath segment).firstEdge = segment.1 :=
    M.eq_of_mem_maximalOvSegments_of_mem
      (M.maximalOvSegmentEdges_mem_maximalOvSegments _) segment.2
      (M.self_mem_maximalOvSegmentEdges _)
      (M.firstEdge_mem_segment hpath segment)
  have hlastMem : (M.orientedCSkeletonEdge hpath segment).lastEdge ∈
      M.maximalOvSegmentEdges
        (M.orientedCSkeletonEdge hpath segment).firstEdge := by
    rw [hclass]
    exact M.lastEdge_mem_segment hpath segment
  have hfirst : M.SameMaximalOvSegment
      (M.orientedCSkeletonEdge hpath segment).firstEdge
      (M.orientedCSkeletonEdge hpath segment).lastEdge :=
    (M.mem_maximalOvSegmentEdges _ _).mp hlastMem
  exact M.deletedClusterOfEdge_eq_of_lineOfEdge_eq hpath
    (M.lineOfEdge_eq_of_sameMaximalOvSegment hfirst)

/-- An edge at a boundary collision of a bond lies in the bond's cluster. -/
theorem deletedClusterOfEdge_eq_of_mem_cSkeletonEndpoints (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (segment : M.CSkeletonEdge) {atom : M.CAtom}
    (hatom : atom ∈ M.cSkeletonEndpoints hpath segment) {edge : M.Edge}
    {side : Side} (hedge : M.EdgeAtAtomOnSide atom.1 side edge) :
    M.deletedClusterOfEdge edge =
      M.deletedClusterOfEdge
        (M.orientedCSkeletonEdge hpath segment).firstEdge := by
  rw [M.mem_cSkeletonEndpoints] at hatom
  rcases hatom with hfirst | hlast
  · exact M.deletedClusterOfEdge_eq_of_cAtom atom.2 hedge hfirst
  · rw [M.deletedClusterOfEdge_eq_of_cAtom atom.2 hedge hlast]
    exact (M.deletedClusterOfEdge_firstEdge_eq_lastEdge hpath segment).symm

/-- **`C`-skeleton adjacency keeps the deleted cluster.**

Two collisions joined by a bond have all their edges in one cluster. -/
theorem deletedClusterOfEdge_eq_of_cSkeletonAdjacent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {first second : M.CAtom}
    (hadj : M.CSkeletonAdjacent hpath first second)
    {firstEdge secondEdge : M.Edge} {firstSide secondSide : Side}
    (hfirst : M.EdgeAtAtomOnSide first.1 firstSide firstEdge)
    (hsecond : M.EdgeAtAtomOnSide second.1 secondSide secondEdge) :
    M.deletedClusterOfEdge firstEdge = M.deletedClusterOfEdge secondEdge := by
  obtain ⟨_, bond, hfirstMem, hsecondMem⟩ := hadj
  rw [M.deletedClusterOfEdge_eq_of_mem_cSkeletonEndpoints hpath bond.1
      hfirstMem hfirst,
    M.deletedClusterOfEdge_eq_of_mem_cSkeletonEndpoints hpath bond.1
      hsecondMem hsecond]


/-! ## The cluster of a collision -/

/-- The deleted cluster of a collision, read off one of its bottom ports. -/
noncomputable def deletedClusterOfCAtom (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.CAtom) :
    M.DeletedCluster :=
  M.deletedClusterOfEdge
    (M.portEdge (M.bottomPortPair hbottom atom.1).first)

/-- **Any edge at a collision has the collision's cluster.** -/
theorem deletedClusterOfCAtom_eq (M : RawIncidence)
    (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.CAtom) {edge : M.Edge}
    {side : Side} (hedge : M.EdgeAtAtomOnSide atom.1 side edge) :
    M.deletedClusterOfEdge edge = M.deletedClusterOfCAtom hbottom atom := by
  have hbot : M.EdgeAtAtomOnSide atom.1 .bottom
      (M.portEdge (M.bottomPortPair hbottom atom.1).first) :=
    ⟨(M.bottomPortPair hbottom atom.1).first, BottomPortPair.first_mem _, rfl⟩
  exact M.deletedClusterOfEdge_eq_of_cAtom atom.2 hedge hbot

/-- **Collisions in one `C`-skeleton cluster lie in one deleted cluster.** -/
theorem deletedClusterOfCAtom_eq_of_sameCSkeletonCluster (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    {first second : M.CAtom}
    (hsame : M.SameCSkeletonCluster hpath first second) :
    M.deletedClusterOfCAtom hbottom first =
      M.deletedClusterOfCAtom hbottom second := by
  induction hsame with
  | rel a b hadj =>
      have hedgeA : M.EdgeAtAtomOnSide a.1 .bottom
          (M.portEdge (M.bottomPortPair hbottom a.1).first) :=
        ⟨(M.bottomPortPair hbottom a.1).first, BottomPortPair.first_mem _, rfl⟩
      have hedgeB : M.EdgeAtAtomOnSide b.1 .bottom
          (M.portEdge (M.bottomPortPair hbottom b.1).first) :=
        ⟨(M.bottomPortPair hbottom b.1).first, BottomPortPair.first_mem _, rfl⟩
      exact M.deletedClusterOfEdge_eq_of_cSkeletonAdjacent hpath hadj hedgeA
        hedgeB
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂


/-- **A collision on an edge is a boundary endpoint of that edge's segment.**

Above the collision the edge starts the segment; below it, the edge ends it. -/
theorem mem_cSkeletonEndpoints_of_edgeAtAtomOnSide (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {atom : M.CAtom} {edge : M.Edge}
    {side : Side} (hedge : M.EdgeAtAtomOnSide atom.1 side edge) :
    atom ∈ M.cSkeletonEndpoints hpath (M.maximalOvSegmentOf edge) := by
  classical
  have hmem : edge ∈
      (M.orientedCSkeletonEdge hpath (M.maximalOvSegmentOf edge)).edges := by
    rw [← List.mem_toFinset,
      M.orientedCSkeletonEdge_toFinset hpath (M.maximalOvSegmentOf edge)]
    exact M.mem_maximalOvSegmentOf edge
  rw [M.mem_cSkeletonEndpoints]
  cases side with
  | top =>
      obtain ⟨lower, hserial⟩ := hpath.exists_serialAt_of_top_incidence hedge
      have hfirst := M.eq_firstEdge_of_cAtom_below hpath atom.2 hserial hmem
      exact Or.inl (by rw [← hfirst]; exact hedge)
  | bottom =>
      obtain ⟨port, hportAtom, hportSide, hportEdge⟩ :=
        (M.edgeAtAtomOnSide_iff atom.1 .bottom edge).mp hedge
      obtain ⟨upper, hserial⟩ := hpath.exists_serialAt_portEdge
        ((M.mem_bottomPortsAt atom.1 port).mpr ⟨hportAtom, hportSide⟩)
      rw [hportEdge] at hserial
      have hlast := M.eq_lastEdge_of_cAtom_above hpath atom.2 hserial hmem
      exact Or.inr (by rw [← hlast]; exact hedge)

/-- **Two collisions on one edge lie in one `C`-skeleton cluster.** -/
theorem cSkeletonClusterOf_eq_of_edgeAtAtomOnSide (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {first second : M.CAtom} {edge : M.Edge}
    {firstSide secondSide : Side}
    (hfirst : M.EdgeAtAtomOnSide first.1 firstSide edge)
    (hsecond : M.EdgeAtAtomOnSide second.1 secondSide edge) :
    M.cSkeletonClusterOf hpath first = M.cSkeletonClusterOf hpath second :=
  M.cSkeletonClusterOf_eq_of_mem_endpoints hpath (M.maximalOvSegmentOf edge)
    (M.mem_cSkeletonEndpoints_of_edgeAtAtomOnSide hpath hfirst)
    (M.mem_cSkeletonEndpoints_of_edgeAtAtomOnSide hpath hsecond)


/-! ## Collisions of one deleted cluster form one C-skeleton cluster -/

/-- **The two-sided transfer along the deleted-cluster relation.**

Stated both ways because the transitivity step has to pass through an
intermediate edge, and an edge need not carry a collision. -/
theorem sameCSkeletonCluster_both_ways (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {first second : M.Edge}
    (hsame : M.SameDeletedCluster first second) :
    (∀ a : M.CAtom,
        a ∈ M.cSkeletonEndpoints hpath (M.maximalOvSegmentOf first) →
        ∃ b : M.CAtom,
          b ∈ M.cSkeletonEndpoints hpath (M.maximalOvSegmentOf second) ∧
            M.SameCSkeletonCluster hpath a b) ∧
      (∀ b : M.CAtom,
        b ∈ M.cSkeletonEndpoints hpath (M.maximalOvSegmentOf second) →
        ∃ a : M.CAtom,
          a ∈ M.cSkeletonEndpoints hpath (M.maximalOvSegmentOf first) ∧
            M.SameCSkeletonCluster hpath a b) := by
  induction hsame with
  | rel x y hadj =>
      rcases hadj with ⟨atom, sideX, sideY, hkind, hx, hy⟩ | hO
      · have hmemX : (⟨atom, hkind⟩ : M.CAtom) ∈
            M.cSkeletonEndpoints hpath (M.maximalOvSegmentOf x) :=
          M.mem_cSkeletonEndpoints_of_edgeAtAtomOnSide hpath hx
        have hmemY : (⟨atom, hkind⟩ : M.CAtom) ∈
            M.cSkeletonEndpoints hpath (M.maximalOvSegmentOf y) :=
          M.mem_cSkeletonEndpoints_of_edgeAtAtomOnSide hpath hy
        refine ⟨fun a ha => ⟨⟨atom, hkind⟩, hmemY, ?_⟩,
          fun b hb => ⟨⟨atom, hkind⟩, hmemX, ?_⟩⟩
        · rw [← cSkeletonClusterOf_eq_iff]
          exact cSkeletonClusterOf_eq_of_mem_endpoints hpath _ ha hmemX
        · rw [← cSkeletonClusterOf_eq_iff]
          exact cSkeletonClusterOf_eq_of_mem_endpoints hpath _ hmemY hb
      · have hseg : M.maximalOvSegmentOf x = M.maximalOvSegmentOf y :=
          Subtype.ext ((M.maximalOvSegmentEdges_eq_iff x y).mpr
            (M.sameMaximalOvSegment_of_oSerialAdjacent hO))
        refine ⟨fun a ha => ⟨a, ?_, Relation.EqvGen.refl a⟩,
          fun b hb => ⟨b, ?_, Relation.EqvGen.refl b⟩⟩
        · rw [← hseg]
          exact ha
        · rw [hseg]
          exact hb
  | refl x =>
      exact ⟨fun a ha => ⟨a, ha, Relation.EqvGen.refl a⟩,
        fun b hb => ⟨b, hb, Relation.EqvGen.refl b⟩⟩
  | symm x y _ ih =>
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · obtain ⟨c, hc, hsame⟩ := ih.2 a ha
        exact ⟨c, hc, Relation.EqvGen.symm _ _ hsame⟩
      · obtain ⟨c, hc, hsame⟩ := ih.1 b hb
        exact ⟨c, hc, Relation.EqvGen.symm _ _ hsame⟩
  | trans x y z _ _ ih₁ ih₂ =>
      refine ⟨fun a ha => ?_, fun c hc => ?_⟩
      · obtain ⟨b, hb, hab⟩ := ih₁.1 a ha
        obtain ⟨d, hd, hbd⟩ := ih₂.1 b hb
        exact ⟨d, hd, Relation.EqvGen.trans _ _ _ hab hbd⟩
      · obtain ⟨b, hb, hbc⟩ := ih₂.2 c hc
        obtain ⟨a, ha, hab⟩ := ih₁.2 b hb
        exact ⟨a, ha, Relation.EqvGen.trans _ _ _ hab hbc⟩


/-- **Collisions with the same deleted cluster lie in one `C`-skeleton
cluster.** -/
theorem sameCSkeletonCluster_of_deletedClusterOfCAtom_eq (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    {first second : M.CAtom}
    (heq : M.deletedClusterOfCAtom hbottom first =
      M.deletedClusterOfCAtom hbottom second) :
    M.SameCSkeletonCluster hpath first second := by
  classical
  have hfirstEdge : M.EdgeAtAtomOnSide first.1 .bottom
      (M.portEdge (M.bottomPortPair hbottom first.1).first) :=
    ⟨(M.bottomPortPair hbottom first.1).first, BottomPortPair.first_mem _, rfl⟩
  have hsecondEdge : M.EdgeAtAtomOnSide second.1 .bottom
      (M.portEdge (M.bottomPortPair hbottom second.1).first) :=
    ⟨(M.bottomPortPair hbottom second.1).first, BottomPortPair.first_mem _, rfl⟩
  have hcluster : M.SameDeletedCluster
      (M.portEdge (M.bottomPortPair hbottom first.1).first)
      (M.portEdge (M.bottomPortPair hbottom second.1).first) := by
    rw [← M.deletedClusterOfEdge_eq_iff]
    exact heq
  obtain ⟨middle, hmiddle, hsame⟩ :=
    (M.sameCSkeletonCluster_both_ways hpath hcluster).1 first
      (M.mem_cSkeletonEndpoints_of_edgeAtAtomOnSide hpath hfirstEdge)
  refine Relation.EqvGen.trans _ _ _ hsame ?_
  show SameCSkeletonCluster hpath middle second
  rw [← cSkeletonClusterOf_eq_iff]
  exact cSkeletonClusterOf_eq_of_mem_endpoints hpath _ hmiddle
    (M.mem_cSkeletonEndpoints_of_edgeAtAtomOnSide hpath hsecondEdge)

/-- **The clusters of the `C`-skeleton are the deleted clusters, on
collisions.** -/
theorem cSkeletonClusterOf_eq_iff_deletedClusterOfCAtom_eq (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    (first second : M.CAtom) :
    M.cSkeletonClusterOf hpath first = M.cSkeletonClusterOf hpath second ↔
      M.deletedClusterOfCAtom hbottom first =
        M.deletedClusterOfCAtom hbottom second := by
  constructor
  · intro heq
    exact M.deletedClusterOfCAtom_eq_of_sameCSkeletonCluster hpath hbottom
      ((cSkeletonClusterOf_eq_iff hpath first second).mp heq)
  · intro heq
    exact (cSkeletonClusterOf_eq_iff hpath first second).mpr
      (M.sameCSkeletonCluster_of_deletedClusterOfCAtom_eq hpath hbottom heq)


/-! ## The collision-free lines, and the sharpened count -/

/-- The lines carrying no collision. -/
noncomputable def collisionFreeLines (M : RawIncidence) : Finset M.Line := by
  classical
  exact Finset.univ.filter fun line => M.collisionsOnLine line = ∅

/-- **The sharpened counting inequality.**

Every line contributes one unit of slack, and a collision-free line uses none of
it, so the slack can be recorded explicitly.  This is what the circuit-rank
comparison needs, because a collision-free line is a cluster of the line graph
with no counterpart among the collisions. -/
theorem two_mul_card_cAtom_add_card_collisionFreeLines_le (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    2 * Fintype.card M.CAtom + M.collisionFreeLines.card ≤
      Fintype.card (M.CSkeletonBond hpath) + Fintype.card M.Line := by
  classical
  have hhand : (∑ line : M.Line, (M.collisionsOnLine line).card) =
      2 * Fintype.card M.CAtom := by
    rw [← M.sum_card_incidentEdges_cCollisionLineGraph hpath hbottom]
    exact (Finset.sum_congr rfl fun line _ =>
      M.card_incidentEdges_eq_card_collisionsOnLine hpath htop hbottom line).symm
  have hfree : (∑ line : M.Line,
      if M.collisionsOnLine line = ∅ then 1 else 0) =
      M.collisionFreeLines.card := by
    rw [Finset.sum_boole]
    rfl
  have hle : (∑ line : M.Line,
      ((M.collisionsOnLine line).card +
        if M.collisionsOnLine line = ∅ then 1 else 0)) ≤
      ∑ line : M.Line, ((M.bondsOnLine hpath line).card + 1) := by
    refine Finset.sum_le_sum fun line _ => ?_
    by_cases hz : M.collisionsOnLine line = ∅
    · rw [hz, Finset.card_empty]
      simp
    · rw [ite_eq_right hz]
      have hbound :=
        M.card_collisionsOnLine_le_card_bondsOnLine_add_one hpath htop hbottom
          line
      omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.mul_one, hhand, hfree] at hle
  rw [M.card_cSkeletonBond_eq_sum_card_bondsOnLine hpath]
  omega


/-! ## Collisions of one cluster choose lines in one component -/

theorem lineOfEdge_lastEdge_eq_lineOfSegment (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (segment : M.CSkeletonEdge) :
    M.lineOfEdge (M.orientedCSkeletonEdge hpath segment).lastEdge =
      M.lineOfSegment hpath segment := by
  have hclass : M.maximalOvSegmentEdges
      (M.orientedCSkeletonEdge hpath segment).firstEdge = segment.1 :=
    M.eq_of_mem_maximalOvSegments_of_mem
      (M.maximalOvSegmentEdges_mem_maximalOvSegments _) segment.2
      (M.self_mem_maximalOvSegmentEdges _)
      (M.firstEdge_mem_segment hpath segment)
  have hlastMem : (M.orientedCSkeletonEdge hpath segment).lastEdge ∈
      M.maximalOvSegmentEdges
        (M.orientedCSkeletonEdge hpath segment).firstEdge := by
    rw [hclass]
    exact M.lastEdge_mem_segment hpath segment
  exact (M.lineOfEdge_eq_of_sameMaximalOvSegment
    ((M.mem_maximalOvSegmentEdges _ _).mp hlastMem)).symm

/-- A boundary collision of a segment lies on the segment's line. -/
theorem mem_linesAtAtom_lineOfSegment (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (segment : M.CSkeletonEdge)
    {atom : M.CAtom}
    (hatom : atom ∈ M.cSkeletonEndpoints hpath segment) :
    M.lineOfSegment hpath segment ∈ M.linesAtAtom atom.1 := by
  rw [M.mem_cSkeletonEndpoints] at hatom
  rcases hatom with hfirst | hlast
  · obtain ⟨port, hportAtom, _, hportEdge⟩ :=
      (M.edgeAtAtomOnSide_iff atom.1 .top _).mp hfirst
    exact (M.mem_linesAtAtom atom.1 _).mpr
      ⟨port, hportAtom, by rw [hportEdge]; rfl⟩
  · obtain ⟨port, hportAtom, _, hportEdge⟩ :=
      (M.edgeAtAtomOnSide_iff atom.1 .bottom _).mp hlast
    exact (M.mem_linesAtAtom atom.1 _).mpr
      ⟨port, hportAtom, by
        rw [hportEdge]
        exact M.lineOfEdge_lastEdge_eq_lineOfSegment hpath segment⟩

/-- **Collisions in one `C`-skeleton cluster choose lines in one component.** -/
theorem componentOf_lineOfAtom_congr_cCollision (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {first second : M.CAtom}
    (hsame : M.SameCSkeletonCluster hpath first second) :
    (M.cCollisionLineGraph hbottom).componentOf
        (M.lineOfAtom hbottom first.1) =
      (M.cCollisionLineGraph hbottom).componentOf
        (M.lineOfAtom hbottom second.1) := by
  induction hsame with
  | rel a b hadj =>
      obtain ⟨_, bond, ha, hb⟩ := hadj
      have hstep : ∀ c : M.CAtom,
          c ∈ M.cSkeletonEndpoints hpath bond.1 →
          (M.cCollisionLineGraph hbottom).componentOf
              (M.lineOfAtom hbottom c.1) =
            (M.cCollisionLineGraph hbottom).componentOf
              (M.lineOfSegment hpath bond.1) := by
        intro c hc
        refine ((M.cCollisionLineGraph hbottom).componentOf_eq_iff _ _).mpr ?_
        exact M.sameComponent_cCollision_of_mem_linesAtAtom hpath htop hbottom c
          (M.lineOfAtom_mem_linesAtAtom hbottom c.1)
          (M.mem_linesAtAtom_lineOfSegment hpath bond.1 hc)
      rw [hstep a ha, hstep b hb]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂


noncomputable instance cSkeletonClusterFintype (M : RawIncidence)
    (hpath : M.LinePathWellFormed) : Fintype (M.CSkeletonCluster hpath) :=
  Fintype.ofFinite _

/-- **Every line component comes from a cluster or from a collision-free
line.** -/
theorem surjective_cCollisionComponentSource (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    Function.Surjective
      (fun x : M.CSkeletonCluster hpath ⊕
          {line : M.Line // line ∈ M.collisionFreeLines} =>
        match x with
        | .inl cluster => (M.cCollisionLineGraph hbottom).componentOf
            (M.lineOfAtom hbottom (Quotient.out cluster).1)
        | .inr line => (M.cCollisionLineGraph hbottom).componentOf line.1) := by
  classical
  intro component
  have hLC : (M.cCollisionLineGraph hbottom).componentOf
      (Quotient.out component) = component := Quotient.out_eq component
  by_cases hfree : M.collisionsOnLine (Quotient.out component) = ∅
  · refine ⟨.inr ⟨Quotient.out component, ?_⟩, hLC⟩
    show Quotient.out component ∈ M.collisionFreeLines
    simp [collisionFreeLines, hfree]
  · obtain ⟨atom, hatom⟩ := Finset.nonempty_iff_ne_empty.mpr hfree
    obtain ⟨honLine, hkind⟩ := (M.mem_collisionsOnLine _ atom).mp hatom
    refine ⟨.inl (cSkeletonClusterOf hpath ⟨atom, hkind⟩), ?_⟩
    have hsame : M.SameCSkeletonCluster hpath
        (Quotient.out (cSkeletonClusterOf hpath ⟨atom, hkind⟩))
        ⟨atom, hkind⟩ :=
      (cSkeletonClusterOf_eq_iff hpath _ _).mp (Quotient.out_eq _)
    have hline : (M.cCollisionLineGraph hbottom).componentOf
          (M.lineOfAtom hbottom atom) =
        (M.cCollisionLineGraph hbottom).componentOf (Quotient.out component) :=
      ((M.cCollisionLineGraph hbottom).componentOf_eq_iff _ _).mpr
        (M.sameComponent_cCollision_of_mem_linesAtAtom hpath htop hbottom
          ⟨atom, hkind⟩ (M.lineOfAtom_mem_linesAtAtom hbottom atom)
          ((M.mem_linesAtAtom atom _).mpr honLine))
    show (M.cCollisionLineGraph hbottom).componentOf
      (M.lineOfAtom hbottom
        (Quotient.out (cSkeletonClusterOf hpath ⟨atom, hkind⟩)).1) = component
    rw [M.componentOf_lineOfAtom_congr_cCollision hpath htop hbottom hsame,
      hline, hLC]

/-- **The line components are at most the clusters plus the collision-free
lines.** -/
theorem card_cCollisionComponent_le (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    Fintype.card (M.cCollisionLineGraph hbottom).Component ≤
      Fintype.card (M.CSkeletonCluster hpath) + M.collisionFreeLines.card := by
  classical
  have hle := Fintype.card_le_of_surjective _
    (M.surjective_cCollisionComponentSource hpath htop hbottom)
  rwa [Fintype.card_sum, Fintype.card_coe] at hle


/-! ## The C-skeleton bond multigraph -/

/-- **The bond multigraph of the `C`-skeleton.**

Vertices are the collisions, edges are the `C`-skeleton bonds, and a bond joins
the two collisions in its endpoint slots. -/
noncomputable def cSkeletonBondMultigraph (M : RawIncidence)
    (hpath : M.LinePathWellFormed) :
    FiniteUndirectedMultigraph M.CAtom (M.CSkeletonBond hpath) where
  endpoints := fun bond => Sym2.mk (M.cSkeletonBondLowerCAtom hpath bond)
    (M.cSkeletonBondUpperCAtom hpath bond)

theorem mem_cSkeletonEndpoints_lowerCAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) :
    M.cSkeletonBondLowerCAtom hpath bond ∈
      M.cSkeletonEndpoints hpath bond.1 := by
  rw [M.mem_cSkeletonEndpoints]
  exact Or.inl ((M.mem_cAtomsAtEdgeSide _ _ _).mp
    (M.cSkeletonBondLowerCAtom_mem hpath bond))

theorem mem_cSkeletonEndpoints_upperCAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) :
    M.cSkeletonBondUpperCAtom hpath bond ∈
      M.cSkeletonEndpoints hpath bond.1 := by
  rw [M.mem_cSkeletonEndpoints]
  exact Or.inr ((M.mem_cAtomsAtEdgeSide _ _ _).mp
    (M.cSkeletonBondUpperCAtom_mem hpath bond))

/-- **Adjacency in the bond multigraph keeps the cluster.** -/
theorem cSkeletonClusterOf_eq_of_adjacent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {a b : M.CAtom}
    (hadj : (M.cSkeletonBondMultigraph hpath).Adjacent a b) :
    cSkeletonClusterOf hpath a = cSkeletonClusterOf hpath b := by
  obtain ⟨bond, hconnects⟩ := hadj
  have hpair := Sym2.eq_iff.mp
    (show Sym2.mk (M.cSkeletonBondLowerCAtom hpath bond)
        (M.cSkeletonBondUpperCAtom hpath bond) = Sym2.mk a b from hconnects)
  have hlower := M.mem_cSkeletonEndpoints_lowerCAtom hpath bond
  have hupper := M.mem_cSkeletonEndpoints_upperCAtom hpath bond
  rcases hpair with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [← h₁, ← h₂]
    exact cSkeletonClusterOf_eq_of_mem_endpoints hpath _ hlower hupper
  · rw [← h₁, ← h₂]
    exact cSkeletonClusterOf_eq_of_mem_endpoints hpath _ hupper hlower

/-- **The `C`-skeleton adjacency is adjacency in the bond multigraph.** -/
theorem adjacent_of_cSkeletonAdjacent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {a b : M.CAtom}
    (hadj : M.CSkeletonAdjacent hpath a b) :
    (M.cSkeletonBondMultigraph hpath).Adjacent a b := by
  obtain ⟨hne, bond, ha, hb⟩ := hadj
  rw [M.mem_cSkeletonEndpoints] at ha hb
  refine ⟨bond, ?_⟩
  show Sym2.mk (M.cSkeletonBondLowerCAtom hpath bond)
    (M.cSkeletonBondUpperCAtom hpath bond) = Sym2.mk a b
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (((M.eq_cSkeletonBondLowerCAtom_of_mem hpath bond a
      ((M.mem_cAtomsAtEdgeSide _ _ a).mpr ha)).trans
      (M.eq_cSkeletonBondLowerCAtom_of_mem hpath bond b
        ((M.mem_cAtomsAtEdgeSide _ _ b).mpr hb)).symm)) hne
  · rw [← M.eq_cSkeletonBondLowerCAtom_of_mem hpath bond a
      ((M.mem_cAtomsAtEdgeSide _ _ a).mpr ha),
      ← M.eq_cSkeletonBondUpperCAtom_of_mem hpath bond b
      ((M.mem_cAtomsAtEdgeSide _ _ b).mpr hb)]
  · rw [← M.eq_cSkeletonBondUpperCAtom_of_mem hpath bond a
      ((M.mem_cAtomsAtEdgeSide _ _ a).mpr ha),
      ← M.eq_cSkeletonBondLowerCAtom_of_mem hpath bond b
      ((M.mem_cAtomsAtEdgeSide _ _ b).mpr hb)]
    exact Sym2.eq_swap
  · exact absurd (((M.eq_cSkeletonBondUpperCAtom_of_mem hpath bond a
      ((M.mem_cAtomsAtEdgeSide _ _ a).mpr ha)).trans
      (M.eq_cSkeletonBondUpperCAtom_of_mem hpath bond b
        ((M.mem_cAtomsAtEdgeSide _ _ b).mpr hb)).symm)) hne


/-- **The bond multigraph's components are the `C`-skeleton clusters.** -/
theorem cSkeletonBondMultigraph_componentOf_eq_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (a b : M.CAtom) :
    (M.cSkeletonBondMultigraph hpath).componentOf a =
        (M.cSkeletonBondMultigraph hpath).componentOf b ↔
      cSkeletonClusterOf hpath a = cSkeletonClusterOf hpath b := by
  rw [(M.cSkeletonBondMultigraph hpath).componentOf_eq_iff,
    cSkeletonClusterOf_eq_iff]
  constructor
  · intro hsame
    induction hsame with
    | rel x y hadj =>
        rw [← cSkeletonClusterOf_eq_iff]
        exact M.cSkeletonClusterOf_eq_of_adjacent hpath hadj
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro hsame
    induction hsame with
    | rel x y hadj =>
        exact Relation.EqvGen.rel _ _ (M.adjacent_of_cSkeletonAdjacent hpath hadj)
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **The bond multigraph has exactly as many components as there are
clusters.** -/
theorem card_cSkeletonBondMultigraph_component (M : RawIncidence)
    (hpath : M.LinePathWellFormed) :
    Fintype.card (M.cSkeletonBondMultigraph hpath).Component =
      Fintype.card (M.CSkeletonCluster hpath) := by
  classical
  refine le_antisymm ?_ ?_
  · refine Fintype.card_le_of_surjective
      (fun cluster => (M.cSkeletonBondMultigraph hpath).componentOf
        (Quotient.out cluster)) ?_
    intro component
    refine ⟨cSkeletonClusterOf hpath (Quotient.out component), ?_⟩
    show (M.cSkeletonBondMultigraph hpath).componentOf (Quotient.out
      (cSkeletonClusterOf hpath (Quotient.out component))) = component
    rw [(M.cSkeletonBondMultigraph_componentOf_eq_iff hpath _ _).mpr
      (Quotient.out_eq _)]
    exact Quotient.out_eq component
  · refine Fintype.card_le_of_surjective
      (fun component => cSkeletonClusterOf hpath (Quotient.out component)) ?_
    intro cluster
    refine ⟨(M.cSkeletonBondMultigraph hpath).componentOf
      (Quotient.out cluster), ?_⟩
    show cSkeletonClusterOf hpath (Quotient.out
      ((M.cSkeletonBondMultigraph hpath).componentOf
        (Quotient.out cluster))) = cluster
    have hout : (M.cSkeletonBondMultigraph hpath).componentOf
        (Quotient.out ((M.cSkeletonBondMultigraph hpath).componentOf
          (Quotient.out cluster))) =
        (M.cSkeletonBondMultigraph hpath).componentOf (Quotient.out cluster) :=
      Quotient.out_eq _
    rw [(M.cSkeletonBondMultigraph_componentOf_eq_iff hpath _ _).mp hout]
    exact Quotient.out_eq cluster


/-- **The rank comparison.**

The circuit rank of the collision-only line graph is at most that of the
`C`-skeleton bond multigraph.

The two ingredients are the sharpened counting inequality and the bound on the
line graph's component count; the collision-free lines appear on opposite sides
of the two and cancel. -/
theorem circuitRank_cCollision_le_cSkeletonBond (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    (M.cCollisionLineGraph hbottom).circuitRank ≤
      (M.cSkeletonBondMultigraph hpath).circuitRank := by
  classical
  have hcount : (2 * Fintype.card M.CAtom + M.collisionFreeLines.card : ℤ) ≤
      (Fintype.card (M.CSkeletonBond hpath) : ℤ) +
        (Fintype.card M.Line : ℤ) := by
    exact_mod_cast
      M.two_mul_card_cAtom_add_card_collisionFreeLines_le hpath htop hbottom
  have hcomp : (Fintype.card (M.cCollisionLineGraph hbottom).Component : ℤ) ≤
      (Fintype.card (M.CSkeletonCluster hpath) : ℤ) +
        (M.collisionFreeLines.card : ℤ) := by
    exact_mod_cast M.card_cCollisionComponent_le hpath htop hbottom
  simp only [FiniteUndirectedMultigraph.circuitRank,
    M.card_cSkeletonBondMultigraph_component hpath]
  omega


/-- **The collisions, bounded by the lines and the per-cluster ranks.**

The line graph's identity expresses the collisions as lines minus components
plus its own rank; the comparison replaces that rank by the bond graph's; and
the additivity of circuit rank over components splits the latter into one term
per cluster, since the bond graph's components are the clusters.

This is the shape a per-cluster recollision bound plugs into: bound each
summand and the collisions are bounded by the lines. -/
theorem card_cAtom_le_sum_circuitRank_cSkeletonBondComponent (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) :
    (Fintype.card M.CAtom : ℤ) ≤ (Fintype.card M.Line : ℤ) +
      ∑ component : (M.cSkeletonBondMultigraph hpath).Component,
        ((M.cSkeletonBondMultigraph hpath).componentSubgraph
          component).circuitRank := by
  classical
  have hcompare := M.circuitRank_cCollision_le_cSkeletonBond hpath htop hbottom
  have hsplit :=
    (M.cSkeletonBondMultigraph hpath).sum_circuitRank_componentSubgraph
  have hnonneg : (0 : ℤ) ≤
      (Fintype.card (M.cCollisionLineGraph hbottom).Component : ℤ) := by
    positivity
  simp only [FiniteUndirectedMultigraph.circuitRank] at hcompare
  rw [hsplit]
  simp only [FiniteUndirectedMultigraph.circuitRank]
  omega


/-- **There are no more clusters than lines.**

A cluster is sent to a line through one of its collisions; two clusters sharing
such a line have their collisions on one line, hence in one deleted cluster,
hence in one cluster. -/
theorem card_cSkeletonCluster_le_card_line (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts) :
    Fintype.card (M.CSkeletonCluster hpath) ≤ Fintype.card M.Line := by
  classical
  refine Fintype.card_le_of_injective
    (fun cluster => M.lineOfAtom hbottom (Quotient.out cluster).1) ?_
  intro first second heq
  have hcluster : M.deletedClusterOfCAtom hbottom (Quotient.out first) =
      M.deletedClusterOfCAtom hbottom (Quotient.out second) :=
    M.deletedClusterOfEdge_eq_of_lineOfEdge_eq hpath heq
  have hsame := M.sameCSkeletonCluster_of_deletedClusterOfCAtom_eq hpath hbottom
    hcluster
  calc first = cSkeletonClusterOf hpath (Quotient.out first) :=
        (Quotient.out_eq first).symm
    _ = cSkeletonClusterOf hpath (Quotient.out second) :=
        (cSkeletonClusterOf_eq_iff hpath _ _).mpr hsame
    _ = second := Quotient.out_eq second


/-- **The collision bound from a uniform per-cluster rank bound.**

Each cluster contributes at most `gamma`, the clusters number at most the
lines, and the line graph's identity supplies the remaining `lines`.

The hypothesis is the per-cluster circuit rank of the global `C`-skeleton bond
multigraph.  It is Definition 3.13's shape but not the development's recollision
number, which lives on a per-layer, per-cluster multigraph in the hard-sphere
layer; the two are not identified here. -/
theorem card_cAtom_le_of_componentSubgraph_circuitRank_le (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (gamma : ℤ) (hgamma₀ : 0 ≤ gamma)
    (hgamma : ∀ component : (M.cSkeletonBondMultigraph hpath).Component,
      ((M.cSkeletonBondMultigraph hpath).componentSubgraph
        component).circuitRank ≤ gamma) :
    (Fintype.card M.CAtom : ℤ) ≤ (Fintype.card M.Line : ℤ) * (1 + gamma) := by
  classical
  have hsum :=
    M.card_cAtom_le_sum_circuitRank_cSkeletonBondComponent hpath htop hbottom
  have hbound : (∑ component : (M.cSkeletonBondMultigraph hpath).Component,
        ((M.cSkeletonBondMultigraph hpath).componentSubgraph
          component).circuitRank) ≤
      (Fintype.card (M.cSkeletonBondMultigraph hpath).Component : ℤ) * gamma := by
    calc (∑ component : (M.cSkeletonBondMultigraph hpath).Component,
          ((M.cSkeletonBondMultigraph hpath).componentSubgraph
            component).circuitRank)
        ≤ ∑ _component : (M.cSkeletonBondMultigraph hpath).Component, gamma :=
          Finset.sum_le_sum fun component _ => hgamma component
      _ = (Fintype.card (M.cSkeletonBondMultigraph hpath).Component : ℤ) *
            gamma := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcl : (Fintype.card (M.cSkeletonBondMultigraph hpath).Component : ℤ) ≤
      (Fintype.card M.Line : ℤ) := by
    rw [M.card_cSkeletonBondMultigraph_component hpath]
    exact_mod_cast M.card_cSkeletonCluster_le_card_line hpath hbottom
  calc (Fintype.card M.CAtom : ℤ)
      ≤ (Fintype.card M.Line : ℤ) +
        ∑ component : (M.cSkeletonBondMultigraph hpath).Component,
          ((M.cSkeletonBondMultigraph hpath).componentSubgraph
            component).circuitRank := hsum
    _ ≤ (Fintype.card M.Line : ℤ) +
        (Fintype.card (M.cSkeletonBondMultigraph hpath).Component : ℤ) *
          gamma := by linarith
    _ ≤ (Fintype.card M.Line : ℤ) + (Fintype.card M.Line : ℤ) * gamma := by
        have hmul := mul_le_mul_of_nonneg_right hcl hgamma₀
        linarith
    _ = (Fintype.card M.Line : ℤ) * (1 + gamma) := by ring


/-- **A bond's component is the component of its lower boundary collision.**

The bond joins its two boundary collisions, so whichever endpoint is chosen to
name the bond's component gives the same answer. -/
theorem edgeComponent_cSkeletonBondMultigraph (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (bond : M.CSkeletonBond hpath) :
    (M.cSkeletonBondMultigraph hpath).edgeComponent bond =
      (M.cSkeletonBondMultigraph hpath).componentOf
        (M.cSkeletonBondLowerCAtom hpath bond) := by
  classical
  have hadj : (M.cSkeletonBondMultigraph hpath).componentOf
      (M.cSkeletonBondLowerCAtom hpath bond) =
      (M.cSkeletonBondMultigraph hpath).componentOf
        (M.cSkeletonBondUpperCAtom hpath bond) :=
    ((M.cSkeletonBondMultigraph hpath).componentOf_eq_iff _ _).mpr
      (Relation.EqvGen.rel _ _ ⟨bond, rfl⟩)
  have hmem := (M.cSkeletonBondMultigraph hpath).edgeVertex_mem bond
  have hend : (M.cSkeletonBondMultigraph hpath).endpoints bond =
      Sym2.mk (M.cSkeletonBondLowerCAtom hpath bond)
        (M.cSkeletonBondUpperCAtom hpath bond) := rfl
  rw [hend, Sym2.mem_iff] at hmem
  show (M.cSkeletonBondMultigraph hpath).componentOf
      ((M.cSkeletonBondMultigraph hpath).edgeVertex bond) = _
  rcases hmem with hlow | hup
  · rw [hlow]
  · rw [hup, ← hadj]

/-- **A bond's lower boundary collision has the bond's own deleted cluster.**

The lower boundary collision sits on the `.top` side of the bond's first
oriented edge, and every edge at a collision carries that collision's
cluster. -/
theorem deletedClusterOfCAtom_cSkeletonBondLowerCAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    (bond : M.CSkeletonBond hpath) :
    M.deletedClusterOfCAtom hbottom (M.cSkeletonBondLowerCAtom hpath bond) =
      M.deletedClusterOfEdge
        (M.orientedCSkeletonEdge hpath bond.1).firstEdge :=
  (M.deletedClusterOfCAtom_eq hbottom _
    ((M.mem_cAtomsAtEdgeSide _ _ _).mp
      (M.cSkeletonBondLowerCAtom_mem hpath bond))).symm

/-- **A bond's upper boundary collision has the bond's own deleted cluster.**

The upper boundary collision sits on the `.bottom` side of the bond's last
oriented edge. -/
theorem deletedClusterOfCAtom_cSkeletonBondUpperCAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hbottom : M.AtomsHaveTwoBottomPorts)
    (bond : M.CSkeletonBond hpath) :
    M.deletedClusterOfCAtom hbottom (M.cSkeletonBondUpperCAtom hpath bond) =
      M.deletedClusterOfEdge
        (M.orientedCSkeletonEdge hpath bond.1).lastEdge :=
  (M.deletedClusterOfCAtom_eq hbottom _
    ((M.mem_cAtomsAtEdgeSide _ _ _).mp
      (M.cSkeletonBondUpperCAtom_mem hpath bond))).symm

end RawIncidence

end Boltzmann.Molecule
