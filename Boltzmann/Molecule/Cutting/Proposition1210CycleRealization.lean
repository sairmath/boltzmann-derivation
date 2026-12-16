module

public import Boltzmann.Molecule.Cutting.Proposition1210
public import Boltzmann.Molecule.Cutting.MultigraphCycle
public import Boltzmann.Molecule.DeletedClusterGraphComponents

/-!
# The cycle `theta` of Proposition 12.10, obtained from cyclicity

Locked source: arXiv:2408.07818v3, printed page 139, the proof of Proposition
12.10, verbatim:

> "First we prove the following claim: if `A` is a component of `MD` that
> contains a cycle, and no atom in `A` belongs to a `{33A}` molecule, then at
> least one atom in `A` must be deg 2 when it is cut.  To prove this claim,
> choose a cycle `theta` within `A`, we may think of `theta` as formed by
> ov-segments, and consider the endpoints of these ov-segments.  Let `n` be the
> one among these endpoints that is cut after all the other endpoints, then `n`
> is ov-adjacent to other endpoints which are cut before `n`, which creates two
> fixed ends at `n`, so `n` must be deg 2 when it is cut."

and printed page 29, Definition 3.13 and Remark 3.14, verbatim:

> "Given a subset `A ⊆ M`, we define its recollision number by
> `rho(A) = #bond(A) − |A| + #comp(A)` ...  We say a set `A` is recollisional
> (or equivalently cyclic) if `rho(A) > 0`."

> "It equals the circuit rank which is the number of (independent) cycles in
> `A`."

`Boltzmann.Molecule.Cutting.Proposition1210` states the printed claim for a
cycle `theta` SUPPLIED as the data `RawIncidence.p1210OvCycle`.  This file
CONSTRUCTS that data from "`A` ... contains a cycle" in the paper's own sense,
`RawIncidence.IsCyclic`, that is `rho(A) > 0` of Definition 3.13, which is also
the predicate `#cyc.comp(MD)` counts in `cyclicComponentNumber`.  Nothing in
`Proposition1210.lean` is changed, weakened or replaced; `p1210OvCycle` keeps
all of its fields and every declaration there keeps its own proof.

## The three certificates used, and nothing else

`M.LinePathWellFormed` (Definition 3.1(2)), `M.ParentAcyclic` (Definition
3.1(5b), printed page 26) and the bond orientation `M.BondOrientationWellFormed`
of `IsCyclic` itself.  All three are already fields or parameters of
`p1210Hypotheses`, so `p1210_exists_thirtyThreeA_of_cyclicComponent` below needs
no hypothesis beyond that record and the cyclicity of the component.

## What is proved here

* `p1210OvCycle.one_lt_card_endpoints` records that the structure is not
  degenerate: any inhabitant of it has at least two endpoints.  It is stated
  here so that the construction below cannot be read as filling `p1210OvCycle`
  with a trivial family.
* `p1210_exists_breakFixes_port` is the printed "which creates two fixed ends at
  `n`" at one end: at ANY incidence of an edge at an atom there is a port of that
  atom, on the SAME maximal ov-segment, which satisfies `p1210BreakFixes`.  At a
  bottom port, and at any port of a C-atom, it is that port itself.  At a top
  port of an O-atom it is the serial partner below, which
  `LinePathWellFormed.exists_serialAt_of_top_incidence` supplies and which
  `sameMaximalOvSegment_of_oSerialNext` puts on the same maximal ov-segment.
  That detour is necessary and not cosmetic: Definition 8.3(2b) gives an
  interior atom of a broken segment a simple pair, and `portForm` puts its fixed
  end on the bottom port, so the top port of an O-atom is exactly where breaking
  the segment does NOT fix the end.  This is the field of `p1210OvCycle` whose
  docstring records that "nothing here proves that the endpoints of a cycle
  `theta` are of either kind"; for the cycle built below both
  `firstPort_breakFixes` and `secondPort_breakFixes` are proved, not assumed.
* `p1210TwoOvLinks` and `p1210_nonempty_ovCycle_of_twoOvLinks` are the builder:
  a nonempty set of atoms of `comp`, at each of which two distinct ports fix
  their ends and carry on their segments a further atom of the set, IS a
  `p1210OvCycle` for `comp`.  Its clauses are exactly the fields of the
  structure, one atom at a time.
* `p1210BondWalk` is a cycle of the bond multigraph presented as a periodic walk
  indexed by all of `ℕ`, so that every clause holds at every index and no
  wrap-around case is left.  `p1210_exists_bondCycle_noWrap` is what makes this
  possible: a cycle of SHORTEST length does not retraverse its last bond first,
  since deleting the two offending steps would leave a shorter cycle; the two
  short cases are excluded outright, a one-step cycle being a bond from an atom
  to itself and a two-step one an immediate retraversal.
  `p1210_nonempty_bondWalk` reads the indices modulo the length.
* `p1210BondWalk.Turn i` is the printed passage "we may think of `theta` as
  formed by ov-segments": the walk turns at `i` when the next bond lies on a
  different maximal ov-segment, so `atom (i + 1)` is an atom at which that
  decomposition of `theta` into ov-segments has an endpoint.  Turning atoms need
  not be C-atoms: at an O-atom the walk may cross from one of its two particle
  lines to the other, and the port recorded on each of the two segments is then
  a bottom port there -- the bond's own port when that bond is at the bottom of
  the atom, and its serial partner below when it is at the top.
* `p1210BondWalk.atom_ne_atom_of_run` is the geometry of a run of bonds inside
  one maximal ov-segment.  Two bonds of one maximal ov-segment at one atom lie
  on one particle line, hence are the serial pair there
  (`p1210_bottom_top_of_two_edges`, from `serialAt_edges_eq_of_same_atom_line`),
  hence lie on opposite sides of that atom (`p1210_not_same_side`), so the run
  enters each atom from one side and leaves from the other: it is a parent
  chain, and Definition 3.1(5b) forbids it to return to its first atom.
* `p1210BondWalk.exists_turn` is the same argument once round the period: a walk
  that never turned would be a parent chain from an atom back to itself.
  `exists_forward_turn` and `exists_backward_turn` then locate the next and the
  previous turn of the walk, with the whole stretch between two turns inside one
  maximal ov-segment and with the two turning atoms distinct.
* `p1210_nonempty_ovCycle_of_bondWalk` assembles these: the endpoints are the
  turning atoms of one period of the walk, the two ports at a turning atom are
  the fixing ports on the arriving and the departing segment, the two
  neighbours are the atoms of the previous and the next turn, and the two ports
  are distinct precisely because the two segments differ, which is what turning
  means.
* `p1210_nonempty_ovCycle_of_isCyclic` and `p1210OvCycleOfIsCyclic` compose that
  with `mgcIsCyclic_iff_nonempty_bondCycle`; `p1210OvCycleOfCyclicComponent`
  states it for a bond component of `MD` under `p1210Hypotheses`, which is the
  printed "if `A` is a component of `MD` that contains a cycle".
* `p1210_exists_thirtyThreeA_of_cyclicComponent` is
  `p1210_exists_thirtyThreeA_of_ovCycle_on` of `Proposition1210.lean` with its
  `theta` argument replaced by cyclicity of the component.  Its conclusion is
  copied from that theorem unchanged, forest antecedent included.

## What is reused rather than re-derived

* `Boltzmann.Molecule.Cutting.MultigraphCycle`: `mgcBondCycle`,
  `mgcIsCyclic_iff_nonempty_bondCycle` (`rho(A) > 0` iff the induced bond
  multigraph carries a closed walk with no immediate retraversal) and
  `mgcBondBetween_iff`.  The entire circuit-rank half of the argument is that
  file's, not this one's.
* `Boltzmann.Molecule.Clusters`: `serialAt_edges_eq_of_same_atom_line`, the
  uniqueness of the serial pair at a fixed atom and particle line.
* `Boltzmann.Molecule.DeletedClusterGraphComponents`:
  `LinePathWellFormed.exists_serialAt_of_top_incidence` and
  `exists_serialAt_of_incidence`.
* `Boltzmann.Molecule.OvSegment` and `Boltzmann.Molecule.Cutting.Cut`: the
  maximal-ov-segment equivalence and `segmentAtoms`.
* `Boltzmann.Molecule.Cutting.Lemma127Cycle` is NOT used.  Its
  `cyc127_cycleAtBond` extracts from `rho(A) > 0` ONE atom `n` of `A` carrying
  two distinct bond identities with child atom `n`, whose parent atoms lie
  outside the descendant set of `n` in `A` and in one component of that outside
  set.  That is the local configuration Lemma 12.7 needs; it says nothing about
  any other atom, so it cannot supply the two ov-links AT EVERY ENDPOINT that
  `p1210OvCycle` asks for, and it is not the input here.

## What is not proved here

* `p1210OvCycle` still does not record that the walk it presents closes up, and
  no field is added.  The endpoints produced here DO come from a closed walk of
  the bond multigraph, and the neighbours are the turning atoms adjacent to each
  endpoint along it, but the structure cannot express that and nothing here
  makes it express it.
* Nothing about the counting `#{33A} >= #cyc.comp(MD)/4`: the fibre bound and
  `p1210_conclusion` are untouched, and no clause of (12.13) is proved here.
* The gaps of `Proposition1210.lean` are unchanged.  In particular
  `p1210_exists_thirtyThreeA_of_cyclicComponent` still delivers its `{33A}`
  molecule only under the printed forest sentence `p1210ForestTopIn` at the
  state reached, exactly as `p1210_exists_thirtyThreeA_of_ovCycle_on` does.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}


/-- **The structure has content.**  Every `p1210OvCycle` has at least two
endpoints: its first endpoint has a neighbour, which is again an endpoint and is
a different atom.  So the construction below is not satisfied by a degenerate
one-atom family. -/
theorem p1210OvCycle.one_lt_card_endpoints {M : RawIncidence}
    {comp : Finset M.Atom} (theta : M.p1210OvCycle comp) :
    1 < theta.endpoints.card := by
  obtain ⟨n, hn⟩ := theta.endpoints_nonempty
  exact Finset.one_lt_card.mpr ⟨n, hn, theta.firstNeighbour n,
    theta.firstNeighbour_mem n hn, (theta.firstNeighbour_ne n hn).symm⟩

/-! ## Fixed ends at the endpoints of an ov-segment -/

/-- **"which creates two fixed ends at `n`", one end at a time.**  Given any
incidence of an edge at an atom, there is a port AT THAT ATOM which lies on the
same maximal ov-segment and at which breaking that segment creates a fixed end.

At a bottom port and at a C-atom this is the port itself.  At a top port of an
O-atom it is the serial partner below: `LinePathWellFormed` gives a bottom edge
serial to the given top edge there, the serial passage through an O-atom stays
inside one maximal ov-segment, and a bottom port always fixes. -/
theorem p1210_exists_breakFixes_port (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {n : M.Atom} {side : Side} {e : M.Edge}
    (hinc : M.EdgeAtAtomOnSide n side e) :
    ∃ q : M.Port, M.portAtom q = n ∧ M.p1210BreakFixes q ∧
      M.SameMaximalOvSegment (M.portEdge q) e := by
  classical
  cases side with
  | bottom =>
      obtain ⟨q, hq, hqside, hqedge⟩ :=
        (M.edgeAtAtomOnSide_iff n .bottom e).mp hinc
      exact ⟨q, hq, Or.inr hqside, hqedge ▸ M.sameMaximalOvSegment_refl _⟩
  | top =>
      by_cases hC : M.atomKind n = .C
      · obtain ⟨q, hq, _, hqedge⟩ :=
          (M.edgeAtAtomOnSide_iff n .top e).mp hinc
        exact ⟨q, hq, Or.inl (by rw [hq]; exact hC),
          hqedge ▸ M.sameMaximalOvSegment_refl _⟩
      · have hO : M.atomKind n = .O := by
          cases h : M.atomKind n with
          | C => exact absurd h hC
          | O => rfl
        obtain ⟨lower, hserial⟩ := hpath.exists_serialAt_of_top_incidence hinc
        obtain ⟨q, hq, hqside, hqedge⟩ :=
          (M.edgeAtAtomOnSide_iff n .bottom lower).mp hserial.1
        refine ⟨q, hq, Or.inr hqside, ?_⟩
        rw [hqedge]
        exact M.sameMaximalOvSegment_of_oSerialNext ⟨n, hO, hserial⟩



/-! ## Two bonds of one maximal ov-segment at one atom -/

/-- **The serial pair exhausts one particle line at one atom.**  Of two distinct
edges of one particle line incident at an atom, one is incident at the bottom of
it and the other at the top: the proof shows they are the bottom and the top
edge of the unique serial pair there.  This is
`serialAt_edges_eq_of_same_atom_line` of
`Boltzmann.Molecule.Clusters` (the serial pair at a fixed atom and line is
unique) together with `LinePathWellFormed.exists_serialAt_of_incidence` (every
incidence belongs to a serial pair). -/
theorem p1210_bottom_top_of_two_edges (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {a : M.Atom} {e f : M.Edge} (hef : e ≠ f)
    (hline : M.lineOfEdge e = M.lineOfEdge f) {s t : Side}
    (he : M.EdgeAtAtomOnSide a s e) (hf : M.EdgeAtAtomOnSide a t f) :
    (M.EdgeAtAtomOnSide a .bottom e ∧ M.EdgeAtAtomOnSide a .top f) ∨
      (M.EdgeAtAtomOnSide a .bottom f ∧ M.EdgeAtAtomOnSide a .top e) := by
  obtain ⟨l₁, u₁, hs₁, hmem₁⟩ := hpath.exists_serialAt_of_incidence he
  obtain ⟨l₂, u₂, hs₂, hmem₂⟩ := hpath.exists_serialAt_of_incidence hf
  have hl₁ : M.lineOfEdge l₁ = M.lineOfEdge e := by
    rcases hmem₁ with hEq | hEq
    · rw [hEq]
    · rw [hEq, hs₁.2.2]
  have hl₂ : M.lineOfEdge l₂ = M.lineOfEdge e := by
    rcases hmem₂ with hEq | hEq
    · rw [← hEq, hline]
    · rw [hs₂.2.2, ← hEq, hline]
  obtain ⟨hll, huu⟩ :=
    M.serialAt_edges_eq_of_same_atom_line hpath hl₁ hl₂ hs₁ hs₂
  rcases hmem₁ with hEq₁ | hEq₁ <;> rcases hmem₂ with hEq₂ | hEq₂
  · exact absurd (hEq₁.trans (hll.trans hEq₂.symm)) hef
  · exact Or.inl ⟨hEq₁ ▸ hs₁.1, hEq₂ ▸ huu ▸ hs₁.2.1⟩
  · exact Or.inr ⟨hEq₂ ▸ hll ▸ hs₁.1, hEq₁ ▸ hs₁.2.1⟩
  · exact absurd (hEq₁.trans (huu.trans hEq₂.symm)) hef

/-- **Two bonds of one maximal ov-segment at one atom lie on opposite sides of
it.**  They lie on one particle line, so they are the serial pair there; if
both were on the same side, the serial pair would put one of them on both
sides of the atom, making it a bond from the atom to itself, which Definition
3.1(5b) forbids. -/
theorem p1210_not_same_side (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) {a : M.Atom} {e f : M.Edge} (hef : e ≠ f)
    (hseg : M.SameMaximalOvSegment e f) (hebond : M.edgeForm e = .bond)
    (hfbond : M.edgeForm f = .bond) {s : Side}
    (he : M.EdgeAtAtomOnSide a s e) (hf : M.EdgeAtAtomOnSide a s f) : False := by
  have hloop : ∀ g : M.Edge, M.edgeForm g = .bond →
      M.EdgeAtAtomOnSide a .bottom g → M.EdgeAtAtomOnSide a .top g → False := by
    intro g hg hbot htop
    exact hacyclic.parent_ne (parent := a) (child := a) ⟨g, hg, hbot, htop⟩ rfl
  have hline : M.lineOfEdge e = M.lineOfEdge f :=
    M.lineOfEdge_eq_of_sameMaximalOvSegment hseg
  rcases M.p1210_bottom_top_of_two_edges hpath hef hline he hf with
    ⟨hbe, htf⟩ | ⟨hbf, hte⟩
  · cases s with
    | bottom => exact hloop f hfbond hf htf
    | top => exact hloop e hebond hbe he
  · cases s with
    | bottom => exact hloop e hebond he hte
    | top => exact hloop f hfbond hbf hf


/-! ## Periodic bond walks -/

/-- A bond walk of `A` indexed by all of `ℕ` and periodic: the same closed walk
run round and round.  Every clause holds at EVERY index, so no wrap-around case
survives in the arguments below; `p1210_nonempty_bondWalk` builds one from a
cycle of the bond multigraph of shortest length. -/
structure p1210BondWalk (M : RawIncidence) (A : Finset M.Atom) where
  /-- The atom visited at each index. -/
  atom : ℕ → M.Atom
  /-- The bond traversed between consecutive indices. -/
  bond : ℕ → M.BondEdge
  /-- The length of the closed walk that is being repeated. -/
  period : ℕ
  /-- A closed walk has at least one step. -/
  period_pos : 0 < period
  /-- The walk stays in the selected atom set. -/
  atom_mem : ∀ i, atom i ∈ A
  /-- Each bond joins the two atoms it runs between. -/
  step : ∀ i, M.BondBetween (bond i).1 (atom i) (atom (i + 1))
  /-- No bond is traversed twice in a row. -/
  noBacktrack : ∀ i, bond i ≠ bond (i + 1)
  /-- The atoms repeat with the period. -/
  atom_period : ∀ i, atom (i + period) = atom i
  /-- The bonds repeat with the period. -/
  bond_period : ∀ i, bond (i + period) = bond i

namespace p1210BondWalk

variable {A : Finset M.Atom}

/-- The underlying edges of two consecutive bonds are distinct. -/
theorem edge_ne (W : M.p1210BondWalk A) (i : ℕ) :
    (W.bond i).1 ≠ (W.bond (i + 1)).1 := fun hEq =>
  W.noBacktrack i (Subtype.ext hEq)

/-- **The walk cannot turn round inside one maximal ov-segment, descending
case.**  If the bond at `i` runs from the parent `atom i` down to the child
`atom (i+1)`, and the next bond lies on the same maximal ov-segment, then it
too runs downwards. -/
theorem parentVia_succ_of_sameSegment (W : M.p1210BondWalk A)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) {i : ℕ}
    (hseg : M.SameMaximalOvSegment (W.bond i).1 (W.bond (i + 1)).1)
    (hdesc : M.ParentVia (W.bond i).1 (W.atom i) (W.atom (i + 1))) :
    M.ParentVia (W.bond (i + 1)).1 (W.atom (i + 1)) (W.atom (i + 1 + 1)) := by
  rcases W.step (i + 1) with h | h
  · exact h
  · exact absurd h (fun h' => M.p1210_not_same_side hpath hacyclic
      (W.edge_ne i) hseg (W.bond i).2 (W.bond (i + 1)).2 hdesc.2.2 h'.2.2)

/-- **The walk cannot turn round inside one maximal ov-segment, ascending
case.** -/
theorem parentVia_succ_of_sameSegment' (W : M.p1210BondWalk A)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) {i : ℕ}
    (hseg : M.SameMaximalOvSegment (W.bond i).1 (W.bond (i + 1)).1)
    (hasc : M.ParentVia (W.bond i).1 (W.atom (i + 1)) (W.atom i)) :
    M.ParentVia (W.bond (i + 1)).1 (W.atom (i + 1 + 1)) (W.atom (i + 1)) := by
  rcases W.step (i + 1) with h | h
  · exact absurd h (fun h' => M.p1210_not_same_side hpath hacyclic
      (W.edge_ne i) hseg (W.bond i).2 (W.bond (i + 1)).2 hasc.2.1 h'.2.1)
  · exact h

/-- **A run of bonds inside one maximal ov-segment is a parent chain, so it
never returns to its first atom.**  Definition 3.1(5b) forbids a parent cycle,
and the two lemmas above make the whole run descend, or the whole run ascend,
from its first step. -/
theorem atom_ne_atom_of_run (W : M.p1210BondWalk A)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) {i k : ℕ}
    (hseg : ∀ j, i ≤ j → j < i + k →
      M.SameMaximalOvSegment (W.bond j).1 (W.bond (j + 1)).1) :
    W.atom i ≠ W.atom (i + k + 1) := by
  rcases W.step i with hstart | hstart
  · have hrun : ∀ m, m ≤ k →
        M.ParentVia (W.bond (i + m)).1 (W.atom (i + m)) (W.atom (i + m + 1)) := by
      intro m
      induction m with
      | zero => intro _; exact hstart
      | succ n ih =>
          intro hn
          exact W.parentVia_succ_of_sameSegment hpath hacyclic
            (hseg (i + n) (Nat.le_add_right i n) (by omega)) (ih (by omega))
    have hchain : ∀ m, m ≤ k →
        Relation.TransGen M.Parent (W.atom i) (W.atom (i + m + 1)) := by
      intro m
      induction m with
      | zero => intro _; exact Relation.TransGen.single ⟨_, hrun 0 (by omega)⟩
      | succ n ih =>
          intro hn
          exact (ih (by omega)).tail ⟨_, hrun (n + 1) hn⟩
    intro hEq
    exact hacyclic (W.atom i) (hEq ▸ hchain k le_rfl)
  · have hrun : ∀ m, m ≤ k →
        M.ParentVia (W.bond (i + m)).1 (W.atom (i + m + 1)) (W.atom (i + m)) := by
      intro m
      induction m with
      | zero => intro _; exact hstart
      | succ n ih =>
          intro hn
          exact W.parentVia_succ_of_sameSegment' hpath hacyclic
            (hseg (i + n) (Nat.le_add_right i n) (by omega)) (ih (by omega))
    have hchain : ∀ m, m ≤ k →
        Relation.TransGen M.Parent (W.atom (i + m + 1)) (W.atom i) := by
      intro m
      induction m with
      | zero => intro _; exact Relation.TransGen.single ⟨_, hrun 0 (by omega)⟩
      | succ n ih =>
          intro hn
          exact Relation.TransGen.head ⟨_, hrun (n + 1) hn⟩ (ih (by omega))
    intro hEq
    exact hacyclic (W.atom i) (hEq ▸ hchain k le_rfl)

end p1210BondWalk


/-! ## From a cycle of the bond multigraph to a periodic walk -/

/-- Definition 3.1(5b) forbids a bond from an atom to itself. -/
theorem p1210_not_bondBetween_self (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    {e : M.Edge} {a : M.Atom} (h : M.BondBetween e a a) : False := by
  rcases h with h | h <;> exact hacyclic.parent_ne ⟨e, h⟩ rfl

/-- A cycle of the bond multigraph has at least two steps: a single step would
be a bond from an atom to itself. -/
theorem p1210_two_le_length (M : RawIncidence) (hacyclic : M.ParentAcyclic)
    {A : Finset M.Atom} (c : M.mgcBondCycle A) : 2 ≤ c.length := by
  rcases Nat.lt_or_ge c.length 2 with hlt | hge
  · exfalso
    have hone : c.length = 1 := by have := c.length_pos; omega
    have hstep := c.step 0 (by omega)
    rw [show (0 + 1) = c.length by omega, c.closed] at hstep
    exact M.p1210_not_bondBetween_self hacyclic hstep
  · exact hge

/-- **Some cycle of the bond multigraph does not retraverse its last bond
first.**  A shortest one does not: if it did, the atom one step before its end
would be the atom one step after its start, so deleting its first and its last
step would leave a shorter cycle.  Lengths one and two are excluded outright,
the first by Definition 3.1(5b) and the second by non-retraversal. -/
theorem p1210_exists_bondCycle_noWrap (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hacyclic : M.ParentAcyclic)
    {A : Finset M.Atom} (h : Nonempty (M.mgcBondCycle A)) :
    ∃ c : M.mgcBondCycle A, c.bond (c.length - 1) ≠ c.bond 0 := by
  classical
  have hex : ∃ n, ∃ c : M.mgcBondCycle A, c.length = n :=
    ⟨h.some.length, h.some, rfl⟩
  obtain ⟨c, hcn⟩ := Nat.find_spec hex
  have hmin : ∀ c' : M.mgcBondCycle A, c.length ≤ c'.length := by
    intro c'
    rw [hcn]
    exact Nat.find_le ⟨c', rfl⟩
  have h2 := M.p1210_two_le_length hacyclic c
  refine ⟨c, ?_⟩
  intro hEq
  have hstepL := c.step (c.length - 1) (by omega)
  rw [show c.length - 1 + 1 = c.length by omega, c.closed] at hstepL
  have hstep0 := c.step 0 (by omega)
  rw [← hEq] at hstep0
  have hb1 := (mgcBondBetween_iff hbond (c.bond (c.length - 1))
    (c.atom (c.length - 1)) (c.atom 0)).mp hstepL
  have hb2 := (mgcBondBetween_iff hbond (c.bond (c.length - 1))
    (c.atom 0) (c.atom (0 + 1))).mp hstep0
  have hatom : c.atom (c.length - 1) = c.atom (0 + 1) := by
    rcases hb1 with ⟨hp1, hc1⟩ | ⟨hp1, hc1⟩ <;>
      rcases hb2 with ⟨hp2, hc2⟩ | ⟨hp2, hc2⟩
    · exact hp1.symm.trans (hp2.trans (hc1.symm.trans hc2))
    · exact hp1.symm.trans hp2
    · exact hc1.symm.trans hc2
    · exact hc1.symm.trans (hc2.trans (hp1.symm.trans hp2))
  rcases Nat.lt_or_ge c.length 3 with hlt3 | hge3
  · have hlen : c.length = 2 := by omega
    refine c.noBacktrack 0 (by omega) ?_
    rw [hlen] at hEq
    exact hEq.symm
  · have hcontra : c.length ≤ c.length - 2 := hmin
      { length := c.length - 2
        length_pos := by omega
        atom := fun k => c.atom (k + 1)
        bond := fun k => c.bond (k + 1)
        atom_mem := fun k => c.atom_mem _
        closed := by
          rw [show c.length - 2 + 1 = c.length - 1 by omega]
          exact hatom
        step := fun k hk => c.step (k + 1) (by omega)
        noBacktrack := fun k hk => c.noBacktrack (k + 1) (by omega) }
    omega

/-- **The periodic walk of a shortest cycle.**  Reading the indices modulo the
length turns a cycle of the bond multigraph with no wrap-around retraversal
into a `p1210BondWalk`: the walk data now satisfy their clauses at every index
of `ℕ`. -/
theorem p1210_nonempty_bondWalk (M : RawIncidence)
    (hbond : M.BondOrientationWellFormed) (hacyclic : M.ParentAcyclic)
    {A : Finset M.Atom} (h : Nonempty (M.mgcBondCycle A)) :
    Nonempty (M.p1210BondWalk A) := by
  classical
  obtain ⟨c, hwrap⟩ := M.p1210_exists_bondCycle_noWrap hbond hacyclic h
  have hpos : 0 < c.length := c.length_pos
  have hmodlt : ∀ i : ℕ, i % c.length < c.length := fun i =>
    Nat.mod_lt _ hpos
  have hmodstep : ∀ i : ℕ, c.atom ((i + 1) % c.length) =
      c.atom (i % c.length + 1) := by
    intro i
    rw [← Nat.mod_add_mod]
    rcases Nat.lt_or_ge (i % c.length + 1) c.length with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
    · have hEq : i % c.length + 1 = c.length := by
        have := hmodlt i
        omega
      rw [hEq, Nat.mod_self]
      exact c.closed.symm
  exact ⟨{ atom := fun i => c.atom (i % c.length)
           bond := fun i => c.bond (i % c.length)
           period := c.length
           period_pos := hpos
           atom_mem := fun i => c.atom_mem _
           step := by
             intro i
             rw [hmodstep i]
             exact c.step _ (hmodlt i)
           noBacktrack := by
             intro i
             rw [← Nat.mod_add_mod]
             rcases Nat.lt_or_ge (i % c.length + 1) c.length with hlt | hge
             · rw [Nat.mod_eq_of_lt hlt]
               exact c.noBacktrack _ hlt
             · have hEq : i % c.length + 1 = c.length := by
                 have := hmodlt i
                 omega
               rw [hEq, Nat.mod_self, show i % c.length = c.length - 1 by omega]
               exact hwrap
           atom_period := by
             intro i
             simp only [Nat.add_mod_right]
           bond_period := by
             intro i
             simp only [Nat.add_mod_right] }⟩


/-! ## Where the walk turns from one maximal ov-segment to the next -/

namespace p1210BondWalk

variable {A : Finset M.Atom}

/-- The walk TURNS at index `i` when the bond it traverses next lies on a
different maximal ov-segment.  The atom at which it turns is `atom (i + 1)`;
reading the cycle as formed by ov-segments, these are the atoms at which those
ov-segments end. -/
def Turn (W : M.p1210BondWalk A) (i : ℕ) : Prop :=
  ¬ M.SameMaximalOvSegment (W.bond i).1 (W.bond (i + 1)).1

/-- The atoms repeat with any multiple of the period. -/
theorem atom_add_mul_period (W : M.p1210BondWalk A) (i k : ℕ) :
    W.atom (i + W.period * k) = W.atom i := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, W.atom_period, ih]

/-- The bonds repeat with any multiple of the period. -/
theorem bond_add_mul_period (W : M.p1210BondWalk A) (i k : ℕ) :
    W.bond (i + W.period * k) = W.bond i := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, W.bond_period, ih]

/-- Turning repeats with any multiple of the period. -/
theorem turn_add_mul_period (W : M.p1210BondWalk A) (i k : ℕ) :
    W.Turn (i + W.period * k) ↔ W.Turn i := by
  unfold Turn
  rw [bond_add_mul_period,
    show i + W.period * k + 1 = i + 1 + W.period * k by omega,
    bond_add_mul_period]

/-- Turning depends only on the index modulo the period. -/
theorem turn_mod (W : M.p1210BondWalk A) (i : ℕ) :
    W.Turn (i % W.period) ↔ W.Turn i := by
  conv_rhs => rw [show i = i % W.period + W.period * (i / W.period) from
    (Nat.mod_add_div i W.period).symm]
  exact (W.turn_add_mul_period _ _).symm

/-- The atom visited depends only on the index modulo the period. -/
theorem atom_mod (W : M.p1210BondWalk A) (i : ℕ) :
    W.atom (i % W.period) = W.atom i := by
  conv_rhs => rw [show i = i % W.period + W.period * (i / W.period) from
    (Nat.mod_add_div i W.period).symm]
  exact (W.atom_add_mul_period _ _).symm

/-- **The walk must turn somewhere.**  A walk that never left one maximal
ov-segment would be a parent chain from its first atom to the atom one period
later, which is the same atom. -/
theorem exists_turn (W : M.p1210BondWalk A) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) : ∃ i, W.Turn i := by
  by_contra hno
  have hseg : ∀ j, M.SameMaximalOvSegment (W.bond j).1 (W.bond (j + 1)).1 := by
    intro j
    by_contra hj
    exact hno ⟨j, hj⟩
  have hne := W.atom_ne_atom_of_run hpath hacyclic (i := 0)
    (k := W.period - 1) (fun j _ _ => hseg j)
  refine hne ?_
  have hp := W.period_pos
  rw [show 0 + (W.period - 1) + 1 = 0 + W.period by omega, W.atom_period]

/-- A turn happens at some index below the period. -/
theorem exists_turn_lt_period (W : M.p1210BondWalk A)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) :
    ∃ i, i < W.period ∧ W.Turn i := by
  obtain ⟨i, hi⟩ := W.exists_turn hpath hacyclic
  exact ⟨i % W.period, Nat.mod_lt _ W.period_pos, (W.turn_mod i).mpr hi⟩


/-- Turn indices are unbounded. -/
theorem exists_turn_ge (W : M.p1210BondWalk A) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (m : ℕ) : ∃ j, m ≤ j ∧ W.Turn j := by
  obtain ⟨i, hlt, hi⟩ := W.exists_turn_lt_period hpath hacyclic
  refine ⟨i + W.period * m, ?_, (W.turn_add_mul_period i m).mpr hi⟩
  have hle : m ≤ W.period * m := Nat.le_mul_of_pos_left m W.period_pos
  omega

/-- **The stretch of the walk after an index.**  From any index `i` the walk
runs on inside one maximal ov-segment, the segment of the bond at `i + 1`, until
its next turn at some `j > i`; the atom `atom (j + 1)` at which it turns there is
a different atom from `atom (i + 1)`, because that stretch is a parent chain. -/
theorem exists_forward_turn (W : M.p1210BondWalk A)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) (i : ℕ) :
    ∃ j, i < j ∧ W.Turn j ∧
      M.SameMaximalOvSegment (W.bond (i + 1)).1 (W.bond j).1 ∧
      W.atom (j + 1) ≠ W.atom (i + 1) := by
  classical
  have hex : ∃ k, W.Turn (i + 1 + k) := by
    obtain ⟨j, hj, hturn⟩ := W.exists_turn_ge hpath hacyclic (i + 1)
    exact ⟨j - (i + 1), by rwa [show i + 1 + (j - (i + 1)) = j by omega]⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ d, d < Nat.find hex → ¬ W.Turn (i + 1 + d) := fun d hd =>
    Nat.find_min hex hd
  have hsame : ∀ d, d ≤ Nat.find hex →
      M.SameMaximalOvSegment (W.bond (i + 1)).1 (W.bond (i + 1 + d)).1 := by
    intro d
    induction d with
    | zero => intro _; exact M.sameMaximalOvSegment_refl _
    | succ n ih =>
        intro hn
        refine (ih (by omega)).trans ?_
        by_contra hcon
        exact hmin n (by omega) hcon
  refine ⟨i + 1 + Nat.find hex, by omega, hspec, hsame _ le_rfl, ?_⟩
  have hrun := W.atom_ne_atom_of_run hpath hacyclic (i := i + 1)
    (k := Nat.find hex) ?_
  · intro hEq
    exact hrun hEq.symm
  · intro m hm hlt
    by_contra hcon
    exact hmin (m - (i + 1)) (by omega)
      (by rwa [show i + 1 + (m - (i + 1)) = m by omega])

/-- **The stretch of the walk before an index.**  Below any index at least as
large as the period the walk has turned; from its last turn before `i`, at some
`p`, it has run inside one maximal ov-segment, the segment of the bond at `i`,
and the atom `atom (p + 1)` at which it turned is different from
`atom (i + 1)`. -/
theorem exists_backward_turn (W : M.p1210BondWalk A)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) {i : ℕ}
    (hi : W.period ≤ i) :
    ∃ p, p < i ∧ W.Turn p ∧
      M.SameMaximalOvSegment (W.bond i).1 (W.bond (p + 1)).1 ∧
      W.atom (p + 1) ≠ W.atom (i + 1) := by
  classical
  obtain ⟨i₀, hi₀lt, hi₀⟩ := W.exists_turn_lt_period hpath hacyclic
  have hex : ∃ k, W.Turn (i - 1 - k) := by
    refine ⟨i - 1 - i₀, ?_⟩
    rwa [show i - 1 - (i - 1 - i₀) = i₀ by omega]
  have hspec := Nat.find_spec hex
  have hmin : ∀ d, d < Nat.find hex → ¬ W.Turn (i - 1 - d) := fun d hd =>
    Nat.find_min hex hd
  have hle : Nat.find hex ≤ i - 1 := by
    by_contra hcon
    have h0 : W.Turn (i - 1 - (i - 1)) := by
      rw [show i - 1 - (i - 1) = 0 by omega,
        show (0 : ℕ) = i - 1 - Nat.find hex by omega]
      exact hspec
    have hfind := Nat.find_le (h := hex) h0
    omega
  refine ⟨i - 1 - Nat.find hex, by omega, hspec, ?_, ?_⟩
  · have hsame : ∀ d, d ≤ Nat.find hex →
        M.SameMaximalOvSegment (W.bond (i - d)).1 (W.bond i).1 := by
      intro d
      induction d with
      | zero => intro _; exact M.sameMaximalOvSegment_refl _
      | succ n ih =>
          intro hn
          refine M.sameMaximalOvSegment_trans ?_ (ih (by omega))
          by_contra hcon
          refine hmin n (by omega) ?_
          have hEq₁ : i - 1 - n = i - (n + 1) := by omega
          have hEq₂ : i - (n + 1) + 1 = i - n := by omega
          simp only [Turn, hEq₁, hEq₂]
          exact hcon
    refine M.sameMaximalOvSegment_symm ?_
    have := hsame (Nat.find hex) le_rfl
    rwa [show i - 1 - Nat.find hex + 1 = i - Nat.find hex by omega]
  · have hrun := W.atom_ne_atom_of_run hpath hacyclic
      (i := i - 1 - Nat.find hex + 1) (k := i - (i - 1 - Nat.find hex + 1)) ?_
    · rwa [show i - 1 - Nat.find hex + 1 + (i - (i - 1 - Nat.find hex + 1)) + 1
        = i + 1 by omega] at hrun
    · intro m hm hlt
      by_contra hcon
      refine hmin (i - 1 - m) (by omega) ?_
      rwa [show i - 1 - (i - 1 - m) = m by omega]

end p1210BondWalk


/-- A bond is incident at each of the two atoms it joins. -/
theorem p1210_exists_side_of_bondBetween (M : RawIncidence) {e : M.Edge}
    {a b : M.Atom} (h : M.BondBetween e a b) :
    (∃ s : Side, M.EdgeAtAtomOnSide a s e) ∧
      (∃ s : Side, M.EdgeAtAtomOnSide b s e) := by
  rcases h with h | h
  · exact ⟨⟨.bottom, h.2.1⟩, ⟨.top, h.2.2⟩⟩
  · exact ⟨⟨.top, h.2.2⟩, ⟨.bottom, h.2.1⟩⟩

/-- The atom at one end of a bond lies on the maximal ov-segment of any port
that carries that bond's segment. -/
theorem p1210_mem_segmentAtoms_of_bondBetween (M : RawIncidence) {e : M.Edge}
    {a b : M.Atom} {q : M.Port} (h : M.BondBetween e a b)
    (hseg : M.SameMaximalOvSegment (M.portEdge q) e) :
    a ∈ M.segmentAtoms (M.portEdge q) := by
  obtain ⟨⟨s, hs⟩, -⟩ := M.p1210_exists_side_of_bondBetween h
  obtain ⟨r, hratom, -, hredge⟩ := (M.edgeAtAtomOnSide_iff a s e).mp hs
  have := M.portAtom_mem_segmentAtoms_of_sameMaximalOvSegment
    (e := M.portEdge q) (p := r) (by rw [hredge]; exact hseg)
  rwa [hratom] at this

/-! ## Building the printed cycle from a family of two ov-links -/

/-- Two ov-segments at one atom, in the shape `p1210OvCycle` asks for them at
each endpoint: two distinct ports at `n`, each fixing its end when its maximal
ov-segment is broken, and each carrying on that segment a further atom of `E`
different from `n`. -/
def p1210TwoOvLinks (M : RawIncidence) (E : Finset M.Atom) (n : M.Atom) :
    Prop :=
  ∃ p₁ p₂ : M.Port, ∃ m₁ m₂ : M.Atom,
    M.portAtom p₁ = n ∧ M.portAtom p₂ = n ∧ p₁ ≠ p₂ ∧
      M.p1210BreakFixes p₁ ∧ M.p1210BreakFixes p₂ ∧
        m₁ ∈ E ∧ m₂ ∈ E ∧ m₁ ≠ n ∧ m₂ ≠ n ∧
          m₁ ∈ M.segmentAtoms (M.portEdge p₁) ∧
            m₂ ∈ M.segmentAtoms (M.portEdge p₂)

/-- **The builder.**  A nonempty set of atoms of `comp`, at each of which two
ov-links inside that set are available, is a `p1210OvCycle` for `comp`.  The
ports and the neighbours are read off the links by choice; nothing else is
needed, because the fields of `p1210OvCycle` are exactly the clauses of
`p1210TwoOvLinks` quantified over the endpoint set. -/
theorem p1210_nonempty_ovCycle_of_twoOvLinks (M : RawIncidence)
    {comp E : Finset M.Atom} (hne : E.Nonempty) (hsub : E ⊆ comp)
    (hlinks : ∀ n ∈ E, M.p1210TwoOvLinks E n) :
    Nonempty (M.p1210OvCycle comp) := by
  classical
  obtain ⟨n₀, hn₀⟩ := hne
  obtain ⟨p₀, -, -, -, -⟩ := hlinks n₀ hn₀
  have key : ∀ n : M.Atom, ∃ p₁ p₂ : M.Port, ∃ m₁ m₂ : M.Atom,
      n ∈ E → (M.portAtom p₁ = n ∧ M.portAtom p₂ = n ∧ p₁ ≠ p₂ ∧
        M.p1210BreakFixes p₁ ∧ M.p1210BreakFixes p₂ ∧
          m₁ ∈ E ∧ m₂ ∈ E ∧ m₁ ≠ n ∧ m₂ ≠ n ∧
            m₁ ∈ M.segmentAtoms (M.portEdge p₁) ∧
              m₂ ∈ M.segmentAtoms (M.portEdge p₂)) := by
    intro n
    by_cases hn : n ∈ E
    · obtain ⟨p₁, p₂, m₁, m₂, h⟩ := hlinks n hn
      exact ⟨p₁, p₂, m₁, m₂, fun _ => h⟩
    · exact ⟨p₀, p₀, n, n, fun h => absurd h hn⟩
  choose fp sp fn sn hspec using key
  exact ⟨{ endpoints := E
           endpoints_nonempty := ⟨n₀, hn₀⟩
           endpoints_subset := hsub
           firstPort := fp
           secondPort := sp
           firstNeighbour := fn
           secondNeighbour := sn
           firstPort_atom := fun n hn => (hspec n hn).1
           secondPort_atom := fun n hn => (hspec n hn).2.1
           port_ne := fun n hn => (hspec n hn).2.2.1
           firstPort_breakFixes := fun n hn => (hspec n hn).2.2.2.1
           secondPort_breakFixes := fun n hn => (hspec n hn).2.2.2.2.1
           firstNeighbour_mem := fun n hn => (hspec n hn).2.2.2.2.2.1
           secondNeighbour_mem := fun n hn => (hspec n hn).2.2.2.2.2.2.1
           firstNeighbour_ne := fun n hn => (hspec n hn).2.2.2.2.2.2.2.1
           secondNeighbour_ne := fun n hn => (hspec n hn).2.2.2.2.2.2.2.2.1
           firstNeighbour_mem_segment := fun n hn =>
             (hspec n hn).2.2.2.2.2.2.2.2.2.1
           secondNeighbour_mem_segment := fun n hn =>
             (hspec n hn).2.2.2.2.2.2.2.2.2.2 }⟩


/-! ## The printed cycle from a periodic bond walk -/

/-- **"we may think of `theta` as formed by ov-segments, and consider the
endpoints of these ov-segments".**  The endpoints are the atoms at which the
walk turns from one maximal ov-segment to the next, and at such an atom the two
ov-links the printed proof uses are available: the segment the walk arrives on
and the segment it leaves on, each of them carrying the atom of the neighbouring
turn. -/
theorem p1210_nonempty_ovCycle_of_bondWalk (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {A comp : Finset M.Atom} (hsub : A ⊆ comp) (W : M.p1210BondWalk A) :
    Nonempty (M.p1210OvCycle comp) := by
  classical
  have hmemE : ∀ x : M.Atom,
      x ∈ (((Finset.Ico W.period (2 * W.period)).filter
          (fun i => W.Turn i)).image (fun i => W.atom (i + 1))) ↔
        ∃ i, W.period ≤ i ∧ i < 2 * W.period ∧ W.Turn i ∧
          W.atom (i + 1) = x := by
    intro x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨i, ⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨i, h1, h2, h3, h4⟩
    · rintro ⟨i, h1, h2, h3, h4⟩
      exact ⟨i, ⟨⟨h1, h2⟩, h3⟩, h4⟩
  have htoE : ∀ j, W.Turn j →
      W.atom (j + 1) ∈ (((Finset.Ico W.period (2 * W.period)).filter
        (fun i => W.Turn i)).image (fun i => W.atom (i + 1))) := by
    intro j hj
    have hmod := Nat.mod_lt j W.period_pos
    refine (hmemE _).mpr ⟨j % W.period + W.period, by omega, by omega, ?_, ?_⟩
    · have h1 : W.Turn (j % W.period) := (W.turn_mod j).mpr hj
      have h2 := W.turn_add_mul_period (j % W.period) 1
      rw [Nat.mul_one] at h2
      exact h2.mpr h1
    · have h2 := W.atom_add_mul_period (j % W.period + 1) 1
      rw [Nat.mul_one] at h2
      rw [show j % W.period + W.period + 1 = j % W.period + 1 + W.period by
        omega, h2]
      conv_rhs => rw [show j + 1 =
        j % W.period + 1 + W.period * (j / W.period) by
          have := Nat.mod_add_div j W.period
          omega]
      exact (W.atom_add_mul_period _ _).symm
  refine M.p1210_nonempty_ovCycle_of_twoOvLinks
    (E := ((Finset.Ico W.period (2 * W.period)).filter
      (fun i => W.Turn i)).image (fun i => W.atom (i + 1))) ?_ ?_ ?_
  · obtain ⟨i₀, -, h₀⟩ := W.exists_turn_lt_period hpath hacyclic
    exact ⟨W.atom (i₀ + 1), htoE i₀ h₀⟩
  · intro x hx
    obtain ⟨i, -, -, -, hEq⟩ := (hmemE x).mp hx
    rw [← hEq]
    exact hsub (W.atom_mem _)
  · intro n hn
    obtain ⟨i, hi1, -, hturn, hatom⟩ := (hmemE n).mp hn
    subst hatom
    obtain ⟨s₁, hs₁⟩ := (M.p1210_exists_side_of_bondBetween (W.step i)).2
    obtain ⟨q₁, hq₁atom, hq₁fix, hq₁seg⟩ :=
      M.p1210_exists_breakFixes_port hpath hs₁
    obtain ⟨s₂, hs₂⟩ :=
      (M.p1210_exists_side_of_bondBetween (W.step (i + 1))).1
    obtain ⟨q₂, hq₂atom, hq₂fix, hq₂seg⟩ :=
      M.p1210_exists_breakFixes_port hpath hs₂
    obtain ⟨j, -, hjturn, hjseg, hjne⟩ := W.exists_forward_turn hpath hacyclic i
    obtain ⟨pp, -, hppturn, hppseg, hppne⟩ :=
      W.exists_backward_turn hpath hacyclic hi1
    refine ⟨q₁, q₂, W.atom (pp + 1), W.atom (j + 1), hq₁atom, hq₂atom, ?_,
      hq₁fix, hq₂fix, htoE pp hppturn, htoE j hjturn, hppne, hjne, ?_, ?_⟩
    · intro hEq
      refine hturn ?_
      rw [hEq] at hq₁seg
      exact (M.sameMaximalOvSegment_symm hq₁seg).trans hq₂seg
    · exact M.p1210_mem_segmentAtoms_of_bondBetween (W.step (pp + 1))
        (hq₁seg.trans hppseg)
    · exact M.p1210_mem_segmentAtoms_of_bondBetween
        (bondBetween_symm (W.step j)) (hq₂seg.trans hjseg)


/-! ## The cycle of Proposition 12.10 from Definition 3.13 -/

/-- **The printed cycle from cyclicity.**  A selected atom set of positive
recollision number carries a `p1210OvCycle`.  The certificates are the particle
lines (`LinePathWellFormed`), Definition 3.1(5b) (`ParentAcyclic`) and the bond
orientation; no further input is used. -/
theorem p1210_nonempty_ovCycle_of_isCyclic (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom}
    (hcyc : M.IsCyclic hbond A) : Nonempty (M.p1210OvCycle A) :=
  M.p1210_nonempty_ovCycle_of_bondWalk hpath hacyclic (Finset.Subset.refl A)
    (M.p1210_nonempty_bondWalk hbond hacyclic
      ((mgcIsCyclic_iff_nonempty_bondCycle hbond A).mp hcyc)).some

/-- **"choose a cycle `theta` within `A`"**, printed page 139, as a choice from
cyclicity rather than as supplied data. -/
noncomputable def p1210OvCycleOfIsCyclic (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hbond : M.BondOrientationWellFormed) {A : Finset M.Atom}
    (hcyc : M.IsCyclic hbond A) : M.p1210OvCycle A :=
  (M.p1210_nonempty_ovCycle_of_isCyclic hpath hacyclic hbond hcyc).some

/-- **"if `A` is a component of `MD` that contains a cycle"**, printed page 139:
a bond component of `MD` whose recollision number is positive carries the cycle
`theta` that the proof of Proposition 12.10 chooses in it. -/
noncomputable def p1210OvCycleOfCyclicComponent {M : RawIncidence}
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (c : M.BondComponent down)
    (hcyc : M.IsCyclic hbond (M.componentOfClass down c)) :
    M.p1210OvCycle (M.componentOfClass down c) :=
  M.p1210OvCycleOfIsCyclic h.linePath h.acyclic hbond hcyc

/-- **Proposition 12.10's claim with the cycle no longer supplied.**  This is
`p1210_exists_thirtyThreeA_of_ovCycle_on` with its `theta` replaced by the
printed hypothesis on the component, "a component of `MD` that contains a
cycle", read as Definition 3.13: `rho` of the component is positive. -/
theorem p1210_exists_thirtyThreeA_of_cyclicComponent {M : RawIncidence}
    {hbond : M.BondOrientationWellFormed} {up down : Finset M.Atom}
    (h : M.p1210Hypotheses hbond up down) (c : M.BondComponent down)
    (hcyc : M.IsCyclic hbond (M.componentOfClass down c)) (R : M.p1210Run)
    (hfin : R.finalState.remaining = ∅)
    (hno33A : R.NoThirtyThreeA (M.componentOfClass down c)) :
    ∃ j, j < R.length ∧ (M.p1210ForestTopIn up (R.state j) →
      ∃ p ∈ R.piece j, p ∈ up ∧
        M.PieceIsThirtyThreeA (R.state j).remaining (R.piece j)) :=
  p1210_exists_thirtyThreeA_of_ovCycle_on h c
    (p1210OvCycleOfCyclicComponent h c hcyc) R hfin hno33A

end RawIncidence

end Boltzmann.Molecule
