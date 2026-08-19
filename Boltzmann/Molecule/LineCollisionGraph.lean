import Boltzmann.Molecule.DeletedClusterGraph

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

The circuit rank appearing here is that of *this* graph.  The development's
recollision number is the circuit rank of the bond multigraph, and no comparison
between the two is available, so this does not yet bound collisions by
`Lambda + Gamma`. -/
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

Both halves are structural facts about the incidence data, and both are
hypotheses here rather than theorems: the development has neither, and inventing
either would be assuming the shape of the answer. -/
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

This is the raw-edge form of the second half behind `BondLineCount`.  What
`BondLineCount` needs is the `C`-skeleton form, where the bonds join consecutive
*retained* collisions after the `O`-atoms are deleted; passing between the two
needs the deletion argument and is not done here. -/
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
def atomsOnLine (M : RawIncidence) (line : M.Line) : Finset M.Atom := by
  classical
  exact Finset.univ.filter fun atom => line ∈ M.linesAtAtom atom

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

end RawIncidence

end Boltzmann.Molecule
