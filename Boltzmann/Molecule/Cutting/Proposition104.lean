module

public import Boltzmann.Molecule.Cutting.CutSingle

/-!
# Proposition 10.4(2): the same-particle-line case

Locked source: arXiv:2408.07818v3 (Deng-Hani-Ma).

Printed page 96 states the property that `RawIncidence.NoTwoOvSegments` names:

> "Proposition 10.4.  Let `M ∈ F_{Λℓ}` as in Definition 3.20 (1) and `r(M) = H`.
> Then we have the following: ... (2) No two atoms can be connected by two
> different ov-segments."

with footnote 11 on the same printed page 96:

> "This property is specific to `R^d`, and needs to be appropriately modified
> for `T^d`."

Printed page 97 gives the whole proof of clause (2):

> "For (2): this follows from the correspondence between molecules and physical
> trajectories in Definition 3.8, and the fact that two (physical) particles in
> `R^d` cannot collide/overlap and immediately collide/overlap again without
> other any other collision in between."

So the printed argument is a statement about trajectories, not about molecules:
it reads the two ov-segments through the bijection of Definition 3.8 (printed
page 28) between maximal ov-segments of `M` and **maximal linear pieces** of an
admissible trajectory, and then uses a geometric fact about two particles that
travel on straight lines in `R^d`.  The footnote records that the property needs
modification in `T^d`.  Definition 3.1 is the same in both geometries, so - this
is this repository's reading, not a claim of the printed text - the property
cannot follow from the combinatorial requirements of Definition 3.1 alone.

## What this module does and does not prove

The correspondence the printed proof invokes IS formalized in this
repository: `Boltzmann/Molecule/TopologicalReduction.lean` carries Definition
3.8 over genuine `R^d` trajectories, and its `segmentPieceEquiv` is exactly
the bijection between maximal ov-segments and maximal linear pieces of the
trajectory that printed page 97 appeals to.  Two things are nevertheless
missing, and together they are why clause (2) cannot be had here.  The first
is the geometric fact itself -- that two particles in `R^d` cannot collide or
overlap twice in a row -- which is nowhere formalized.  The second is a
bridge: every consumer of `NoTwoOvSegments` takes a bare `RawIncidence` with
no reduction certificate attached, and no file imports both
`TopologicalReduction` and a consumer.  What *is* available without either is
the half of the statement that is combinatorial.  Two atoms `a ≠ b` that lie on two maximal
ov-segments `σ`, `τ` split into two cases.

* `σ` and `τ` lie on the **same** particle line.  Then no geometry is needed:
  Definition 3.1(4) makes the maximal ov-segments of one particle line a
  partition of a path, so two distinct ones meet in at most one atom, which is
  a C-atom.  This is `sameMaximalOvSegment_of_two_common_atoms_of_same_line`
  below, proved from `LinePathWellFormed` and `ParentAcyclic` alone.
* `σ` and `τ` lie on **different** particle lines.  Then `a` and `b` are two
  interactions of the same pair of particles with no collision of either in
  between, which is precisely the configuration printed page 97 excludes by the
  `R^d` geometry.  No combinatorial certificate in this repository excludes it:
  the molecule with two C-atoms `a`, `b`, two particle lines each running
  bottom end - `b` - bond - `a` - top end, is parent-acyclic, has a path
  traversal for each of its two lines, has four edges at each atom, and has no
  fixed end at all, so it satisfies `LinePathWellFormed`, `ParentAcyclic` and
  `IsRegular`, while its two bonds are two distinct maximal ov-segments both of
  whose atom sets are `{a, b}`.  (Its single cluster has recollision number
  `1`, which Definition 3.20(1a), printed page 31, bounds by the parameter `Γ`
  and not by `0`.)  So the unrestricted `NoTwoOvSegments` is **not** proved
  here, and no hypothesis equivalent to it is introduced.

The last section records what the same-line case already buys for Definition
8.3: a single-atom cut newly fixes at most one port per particle line at any
surviving atom (`port_eq_of_mem_newlyFixedPortsAt_erase_of_same_line`), hence
at most two ports in total (`card_newlyFixedPortsAt_erase_le_two`).  The
missing cross-line case buys the improvement of that `2` to the `1` of
`RawIncidence.card_newlyFixedPortsAt_erase_le_one`, but it buys more than
that: `Prop124Run.lean`, inside `prop124Run_not_sameMaximalOvSegment`, applies
`h104` directly to two edges with no same-line relation available, so the
same-line theorem below cannot replace it there.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## From which side a maximal ov-segment meets an atom -/

/-- The maximal ov-segment of `e` carries an edge hanging below the atom `x`.

Definition 3.1(4), printed page 26, makes a maximal ov-segment a path inside one
particle line; this records that `x` is one of its atoms approached from below.
The bottom/top language is the local side of Definition 3.1(1b), printed page
25. -/
def SegmentBelowAt (M : RawIncidence) (e : M.Edge) (x : M.Atom) : Prop :=
  ∃ u : M.Edge, M.EdgeAtAtomOnSide x .bottom u ∧ M.SameMaximalOvSegment e u

/-- The maximal ov-segment of `e` carries an edge standing above the atom `x`.
The companion of `RawIncidence.SegmentBelowAt`. -/
def SegmentAboveAt (M : RawIncidence) (e : M.Edge) (x : M.Atom) : Prop :=
  ∃ v : M.Edge, M.EdgeAtAtomOnSide x .top v ∧ M.SameMaximalOvSegment e v

/-- An atom of a maximal ov-segment meets it from below or from above.  This is
the case split behind the phrase "the highest and lowest atoms of `σ`" in
Definition 8.3(2), printed page 68. -/
theorem segmentBelowAt_or_segmentAboveAt (M : RawIncidence) {e : M.Edge}
    {x : M.Atom} (h : x ∈ M.segmentAtoms e) :
    M.SegmentBelowAt e x ∨ M.SegmentAboveAt e x := by
  obtain ⟨p, hp, hseg⟩ := (M.mem_segmentAtoms e x).mp h
  cases hside : M.portSide p with
  | bottom =>
      exact Or.inl ⟨M.portEdge p,
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hp, hside, rfl⟩, hseg⟩
  | top =>
      exact Or.inr ⟨M.portEdge p,
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hp, hside, rfl⟩, hseg⟩

/-! ## A C-atom terminates every maximal ov-segment it carries -/

/-- No serial ascent leaves an edge that hangs below a C-atom: passing an atom
without ending the ov-segment requires an O-atom, by Definition 3.1(4), printed
page 26. -/
theorem eq_of_reflTransGen_oSerialNext_of_bottom_cAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {x : M.Atom} (hC : M.atomKind x = .C)
    {u w : M.Edge} (hu : M.EdgeAtAtomOnSide x .bottom u)
    (hchain : Relation.ReflTransGen M.OSerialNext u w) : u = w := by
  rcases Relation.ReflTransGen.cases_head hchain with hEq | ⟨_, hstep, _⟩
  · exact hEq
  · obtain ⟨o, hO, hserial⟩ := hstep
    have hox : o = x := hpath.eq_atom_of_edgeAtAtomOnSide hserial.1 hu
    rw [hox, hC] at hO
    exact AtomKind.noConfusion hO

/-- No serial ascent arrives at an edge that stands above a C-atom.  The mirror
image of `RawIncidence.eq_of_reflTransGen_oSerialNext_of_bottom_cAtom`. -/
theorem eq_of_reflTransGen_oSerialNext_of_top_cAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {x : M.Atom} (hC : M.atomKind x = .C)
    {v w : M.Edge} (hv : M.EdgeAtAtomOnSide x .top v)
    (hchain : Relation.ReflTransGen M.OSerialNext w v) : w = v := by
  rcases Relation.ReflTransGen.cases_tail hchain with hEq | ⟨_, _, hstep⟩
  · exact hEq.symm
  · obtain ⟨o, hO, hserial⟩ := hstep
    have hox : o = x := hpath.eq_atom_of_edgeAtAtomOnSide hserial.2.1 hv
    rw [hox, hC] at hO
    exact AtomKind.noConfusion hO

/-- One maximal ov-segment has a single C-atom above it: two C-atoms that each
carry an edge of the segment below them coincide.  This is the uniqueness of the
atom `n+` of Definition 8.3(2), printed page 68, when `n+` is a C-atom. -/
theorem eq_of_segmentBelowAt_cAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} {x y : M.Atom}
    (hCx : M.atomKind x = .C) (hCy : M.atomKind y = .C)
    (hx : M.SegmentBelowAt e x) (hy : M.SegmentBelowAt e y) : x = y := by
  obtain ⟨u, hu, heu⟩ := hx
  obtain ⟨u', hu', heu'⟩ := hy
  have hsame : M.SameMaximalOvSegment u u' :=
    (M.sameMaximalOvSegment_symm heu).trans heu'
  have huu' : u = u' := by
    rcases M.reflTransGen_oSerialNext_total hpath hsame with h | h
    · exact M.eq_of_reflTransGen_oSerialNext_of_bottom_cAtom hpath hCx hu h
    · exact (M.eq_of_reflTransGen_oSerialNext_of_bottom_cAtom hpath hCy hu' h).symm
  refine hpath.eq_atom_of_edgeAtAtomOnSide hu ?_
  rw [huu']
  exact hu'

/-- One maximal ov-segment has a single C-atom below it: two C-atoms that each
carry an edge of the segment above them coincide.  This is the uniqueness of the
atom `n−` of Definition 8.3(2), printed page 68, when `n−` is a C-atom. -/
theorem eq_of_segmentAboveAt_cAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} {x y : M.Atom}
    (hCx : M.atomKind x = .C) (hCy : M.atomKind y = .C)
    (hx : M.SegmentAboveAt e x) (hy : M.SegmentAboveAt e y) : x = y := by
  obtain ⟨v, hv, hev⟩ := hx
  obtain ⟨v', hv', hev'⟩ := hy
  have hsame : M.SameMaximalOvSegment v v' :=
    (M.sameMaximalOvSegment_symm hev).trans hev'
  have hvv' : v = v' := by
    rcases M.reflTransGen_oSerialNext_total hpath hsame with h | h
    · exact M.eq_of_reflTransGen_oSerialNext_of_top_cAtom hpath hCy hv' h
    · exact (M.eq_of_reflTransGen_oSerialNext_of_top_cAtom hpath hCx hv h).symm
  refine hpath.eq_atom_of_edgeAtAtomOnSide hv ?_
  rw [hvv']
  exact hv'

/-! ## Two distinct segments of one line meet an atom from opposite sides -/

/-- A shared atom of two distinct maximal ov-segments of one particle line is a
C-atom, and the two segments approach it from opposite local sides.

Both conclusions rest on an atom carrying one serial passage per particle
line, and on a serial passage through an O-atom not ending an ov-segment.
Printed Definition 3.1(2), page 26, supplies less than that: it says the
particle lines are a collection of paths, that each edge belongs to a unique
one, and it defines "serial".  Uniqueness of the passage is derived in this
repository from the `LinePathWellFormed` certificate, through the nodup
traversal of a certified line (`SegmentLinear.lean`). -/
theorem cAtom_and_opposite_sides_of_mem_segmentAtoms (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) {e f : M.Edge}
    (hline : M.lineOfEdge e = M.lineOfEdge f)
    (hef : ¬ M.SameMaximalOvSegment e f) {x : M.Atom}
    (hxe : x ∈ M.segmentAtoms e) (hxf : x ∈ M.segmentAtoms f) :
    M.atomKind x = .C ∧
      ((M.SegmentBelowAt e x ∧ M.SegmentAboveAt f x) ∨
        (M.SegmentAboveAt e x ∧ M.SegmentBelowAt f x)) := by
  obtain ⟨p, hp, hpe⟩ := (M.mem_segmentAtoms e x).mp hxe
  obtain ⟨q, hq, hqf⟩ := (M.mem_segmentAtoms f x).mp hxf
  have hlinepq : M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q) := by
    rw [← M.lineOfEdge_eq_of_sameMaximalOvSegment hpe,
      ← M.lineOfEdge_eq_of_sameMaximalOvSegment hqf]
    exact hline
  have hsides : M.portSide p ≠ M.portSide q := by
    intro hside
    have hpq : p = q :=
      M.port_eq_of_same_atom_side_line hpath hacyclic (hp.trans hq.symm) hside
        hlinepq
    have hedge : M.portEdge p = M.portEdge q := by rw [hpq]
    refine hef (hpe.trans ?_)
    rw [hedge]
    exact M.sameMaximalOvSegment_symm hqf
  cases hsp : M.portSide p with
  | bottom =>
      have hsq : M.portSide q = .top := by
        cases hsq' : M.portSide q with
        | bottom => exact absurd (hsp.trans hsq'.symm) hsides
        | top => rfl
      have hlow : M.EdgeAtAtomOnSide x .bottom (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hp, hsp, rfl⟩
      have hhigh : M.EdgeAtAtomOnSide x .top (M.portEdge q) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hq, hsq, rfl⟩
      refine ⟨?_, Or.inl ⟨⟨_, hlow, hpe⟩, ⟨_, hhigh, hqf⟩⟩⟩
      cases hk : M.atomKind x with
      | C => rfl
      | O =>
          exfalso
          have hstep : M.OSerialNext (M.portEdge p) (M.portEdge q) :=
            ⟨x, hk, hlow, hhigh, hlinepq⟩
          exact hef (hpe.trans
            ((M.sameMaximalOvSegment_of_oSerialNext hstep).trans
              (M.sameMaximalOvSegment_symm hqf)))
  | top =>
      have hsq : M.portSide q = .bottom := by
        cases hsq' : M.portSide q with
        | bottom => rfl
        | top => exact absurd (hsp.trans hsq'.symm) hsides
      have hhigh : M.EdgeAtAtomOnSide x .top (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hp, hsp, rfl⟩
      have hlow : M.EdgeAtAtomOnSide x .bottom (M.portEdge q) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hq, hsq, rfl⟩
      refine ⟨?_, Or.inr ⟨⟨_, hhigh, hpe⟩, ⟨_, hlow, hqf⟩⟩⟩
      cases hk : M.atomKind x with
      | C => rfl
      | O =>
          exfalso
          have hstep : M.OSerialNext (M.portEdge q) (M.portEdge p) :=
            ⟨x, hk, hlow, hhigh, hlinepq.symm⟩
          exact hef (hpe.trans
            ((M.sameMaximalOvSegment_symm
              (M.sameMaximalOvSegment_of_oSerialNext hstep)).trans
                (M.sameMaximalOvSegment_symm hqf)))

/-! ## Two segments of one line cannot cross between two C-atoms -/

/-- Two maximal ov-segments of one particle line cannot pass each other between
two C-atoms.  Such a configuration would make the bottom-to-top edge order of
the line return to its starting edge, which `LinePathWellFormed` forbids. -/
theorem not_crossing_between_cAtoms (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e f : M.Edge} {a b : M.Atom}
    (hline : M.lineOfEdge e = M.lineOfEdge f)
    (hCa : M.atomKind a = .C) (hCb : M.atomKind b = .C)
    (hea : M.SegmentBelowAt e a) (hfa : M.SegmentAboveAt f a)
    (heb : M.SegmentAboveAt e b) (hfb : M.SegmentBelowAt f b) : False := by
  obtain ⟨u, hu, heu⟩ := hea
  obtain ⟨u', hu', hfu'⟩ := hfa
  obtain ⟨v, hv, hev⟩ := heb
  obtain ⟨v', hv', hfv'⟩ := hfb
  have hlineu : M.lineOfEdge u = M.lineOfEdge u' := by
    rw [← M.lineOfEdge_eq_of_sameMaximalOvSegment heu,
      ← M.lineOfEdge_eq_of_sameMaximalOvSegment hfu']
    exact hline
  have hstepa : M.EdgePrecedes u u' :=
    Relation.TransGen.single ⟨a, hu, hu', hlineu⟩
  have hlinev : M.lineOfEdge v' = M.lineOfEdge v := by
    rw [← M.lineOfEdge_eq_of_sameMaximalOvSegment hfv',
      ← M.lineOfEdge_eq_of_sameMaximalOvSegment hev]
    exact hline.symm
  have hstepb : M.EdgePrecedes v' v :=
    Relation.TransGen.single ⟨b, hv', hv, hlinev⟩
  have hvu : Relation.ReflTransGen M.OSerialNext v u := by
    rcases M.reflTransGen_oSerialNext_total hpath
        ((M.sameMaximalOvSegment_symm heu).trans hev) with h | h
    · have huv := M.eq_of_reflTransGen_oSerialNext_of_bottom_cAtom hpath hCa hu h
      rw [huv]
    · exact h
  have hu'v' : Relation.ReflTransGen M.OSerialNext u' v' := by
    rcases M.reflTransGen_oSerialNext_total hpath
        ((M.sameMaximalOvSegment_symm hfu').trans hfv') with h | h
    · exact h
    · have hv'u' :=
        M.eq_of_reflTransGen_oSerialNext_of_bottom_cAtom hpath hCb hv' h
      rw [hv'u']
  have hmiddle : u' = v' ∨ M.EdgePrecedes u' v' := by
    by_cases h : u' = v'
    · exact Or.inl h
    · exact Or.inr (M.edgePrecedes_of_reflTransGen_oSerialNext hu'v' h)
  have hback : v = u ∨ M.EdgePrecedes v u := by
    by_cases h : v = u
    · exact Or.inl h
    · exact Or.inr (M.edgePrecedes_of_reflTransGen_oSerialNext hvu h)
  have hcycle : M.EdgePrecedes u v := by
    rcases hmiddle with hEq | hlt
    · rw [hEq] at hstepa
      exact hstepa.trans hstepb
    · exact (hstepa.trans hlt).trans hstepb
  rcases hback with hEq | hlt
  · rw [hEq] at hcycle
    exact hpath.edgePrecedes_irrefl u hcycle
  · exact hpath.edgePrecedes_asymm hcycle hlt

/-! ## Proposition 10.4(2) on one particle line -/

/-- **Proposition 10.4(2), same-particle-line case.**  Printed page 96:

> "(2) No two atoms can be connected by two different ov-segments."

proved here for the case where the two maximal ov-segments belong to the same
particle line.  In that case no geometry is needed: the maximal ov-segments of a
certified particle line are the blocks that its C-atoms cut it into, so two
distinct ones share at most one atom.

The restriction to one particle line is this repository's own division of the
statement, not the paper's; printed page 97 proves the unrestricted statement
from the trajectory correspondence of Definition 3.8 instead.  See the module
docstring for what the cross-line case would need. -/
theorem sameMaximalOvSegment_of_two_common_atoms_of_same_line (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {a b : M.Atom} (hab : a ≠ b) {e f : M.Edge}
    (hline : M.lineOfEdge e = M.lineOfEdge f)
    (hae : a ∈ M.segmentAtoms e) (hbe : b ∈ M.segmentAtoms e)
    (haf : a ∈ M.segmentAtoms f) (hbf : b ∈ M.segmentAtoms f) :
    M.SameMaximalOvSegment e f := by
  by_contra hef
  obtain ⟨hCa, ha⟩ :=
    M.cAtom_and_opposite_sides_of_mem_segmentAtoms hpath hacyclic hline hef hae
      haf
  obtain ⟨hCb, hb⟩ :=
    M.cAtom_and_opposite_sides_of_mem_segmentAtoms hpath hacyclic hline hef hbe
      hbf
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hab (M.eq_of_segmentBelowAt_cAtom hpath hCa hCb ha.1 hb.1)
  · exact M.not_crossing_between_cAtoms hpath hline hCa hCb ha.1 ha.2 hb.1 hb.2
  · exact M.not_crossing_between_cAtoms hpath hline.symm hCa hCb ha.2 ha.1 hb.2
      hb.1
  · exact hab (M.eq_of_segmentAboveAt_cAtom hpath hCa hCb ha.1 hb.1)

/-! ## What the same-line case already gives a single cut -/

/-- Every port at an atom has the particle-line owner of some bottom port at
that atom.  Printed Definition 3.1(2), page 26, defines "serial"; the
EXISTENCE of the serial partner below a top edge is derived in this
repository, from `LinePathWellFormed` through
`CutRegular.exists_serialAt_lower`, and is not stated by the printed
clause. -/
theorem exists_bottomPort_lineOfEdge_eq (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {n : M.Atom} {p : M.Port}
    (hp : M.portAtom p = n) :
    ∃ r ∈ M.bottomPortsAt n,
      M.lineOfEdge (M.portEdge r) = M.lineOfEdge (M.portEdge p) := by
  cases hsp : M.portSide p with
  | bottom => exact ⟨p, (M.mem_bottomPortsAt n p).mpr ⟨hp, hsp⟩, rfl⟩
  | top =>
      have htop : M.EdgeAtAtomOnSide n .top (M.portEdge p) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hp, hsp, rfl⟩
      obtain ⟨lower, hser⟩ := M.exists_serialAt_lower hpath htop
      obtain ⟨r, hratom, hrside, hredge⟩ :=
        (M.edgeAtAtomOnSide_iff _ _ _).mp hser.1
      refine ⟨r, (M.mem_bottomPortsAt n r).mpr ⟨hratom, hrside⟩, ?_⟩
      rw [hredge]
      exact hser.2.2

/-- **The same-line case of Proposition 10.4(2) in action.**  Cutting one atom
as free newly fixes at most one port of each particle line at any other atom.

This is the part of the step "cutting `p` only generates one fixed end at `m`,
see Proposition 10.4 (2)" (printed page 128) that needs no geometric input. -/
theorem port_eq_of_mem_newlyFixedPortsAt_erase_of_same_line (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {S : Finset M.Atom} {b n : M.Atom} (hbn : n ≠ b) {p q : M.Port}
    (hp : p ∈ M.newlyFixedPortsAt S (S.erase b) n)
    (hq : q ∈ M.newlyFixedPortsAt S (S.erase b) n)
    (hline : M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q)) :
    p = q := by
  classical
  obtain ⟨_, hTp, hbp⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hp
  obtain ⟨_, hTq, hbq⟩ := M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase hq
  rw [mem_newlyFixedPortsAt] at hp hq
  obtain ⟨hpatom, _, hpfix⟩ := hp
  obtain ⟨hqatom, _, hqfix⟩ := hq
  have hnp : n ∈ M.segmentAtoms (M.portEdge p) :=
    hpatom ▸ M.portAtom_mem_segmentAtoms p
  have hnq : n ∈ M.segmentAtoms (M.portEdge q) :=
    hqatom ▸ M.portAtom_mem_segmentAtoms q
  have hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
    M.sameMaximalOvSegment_of_two_common_atoms_of_same_line hpath hacyclic hbn
      hline hnp hbp hnq hbq
  have hatom : M.portAtom p = M.portAtom q := hpatom.trans hqatom.symm
  have hside : M.portSide p = M.portSide q := by
    cases hkind : M.atomKind (M.portAtom p) with
    | C =>
        by_contra hne
        cases hsp : M.portSide p with
        | bottom =>
            have hsq : M.portSide q = .top := by
              cases hsq' : M.portSide q with
              | bottom => exact absurd (hsp.trans hsq'.symm) hne
              | top => rfl
            exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic hatom
              hkind hsp hsq hsame
        | top =>
            have hsq : M.portSide q = .bottom := by
              cases hsq' : M.portSide q with
              | bottom => rfl
              | top => exact absurd (hsp.trans hsq'.symm) hne
            exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic
              hatom.symm (hatom ▸ hkind) hsq hsp
              (M.sameMaximalOvSegment_symm hsame)
    | O =>
        have hbot : ∀ r : M.Port, M.portAtom r = M.portAtom p →
            ¬ M.SegmentIntact (S.erase b) (M.portEdge r) →
            M.portForm (S.erase b) r = .nonemptyEnd .fixed →
            M.portSide r = .bottom := by
          intro r hratom hrT hrfix
          cases hsr : M.portSide r with
          | bottom => rfl
          | top =>
              exfalso
              rw [M.portForm_of_broken_oAtom_top hrT (hratom ▸ hkind) hsr]
                at hrfix
              exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj hrfix)
        rw [hbot p rfl hTp hpfix, hbot q hatom.symm hTq hqfix]
  exact M.port_eq_of_same_atom_side_line hpath hacyclic hatom hside hline

/-- **What is left without the cross-line case of Proposition 10.4(2).**
Cutting one atom as free creates at most *two* new fixed ends at any other atom,
one for each of its two particle lines.

Proposition 10.4(2) is exactly what improves this bound to the `1` of
`RawIncidence.card_newlyFixedPortsAt_erase_le_one`, and the improvement is the
cross-line case, which printed page 97 proves from the trajectory
correspondence of Definition 3.8 and not from the molecule axioms. -/
theorem card_newlyFixedPortsAt_erase_le_two (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {b n : M.Atom}
    (hbn : n ≠ b) :
    (M.newlyFixedPortsAt S (S.erase b) n).card ≤ 2 := by
  classical
  have hinj : Set.InjOn (fun p : M.Port => M.lineOfEdge (M.portEdge p))
      (M.newlyFixedPortsAt S (S.erase b) n) := by
    intro p hp q hq hpq
    exact M.port_eq_of_mem_newlyFixedPortsAt_erase_of_same_line hpath hacyclic
      hbn (Finset.mem_coe.mp hp) (Finset.mem_coe.mp hq) hpq
  have hsub : ((M.newlyFixedPortsAt S (S.erase b) n).image
        fun p => M.lineOfEdge (M.portEdge p)) ⊆
      (M.bottomPortsAt n).image fun p => M.lineOfEdge (M.portEdge p) := by
    intro l hl
    obtain ⟨p, hp, hlp⟩ := Finset.mem_image.mp hl
    have hatom : M.portAtom p = n :=
      ((M.mem_newlyFixedPortsAt S (S.erase b) n p).mp hp).1
    obtain ⟨r, hr, hrl⟩ := M.exists_bottomPort_lineOfEdge_eq hpath hatom
    exact Finset.mem_image.mpr ⟨r, hr, hrl.trans hlp⟩
  calc (M.newlyFixedPortsAt S (S.erase b) n).card
      = ((M.newlyFixedPortsAt S (S.erase b) n).image
          fun p => M.lineOfEdge (M.portEdge p)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((M.bottomPortsAt n).image
          fun p => M.lineOfEdge (M.portEdge p)).card := Finset.card_le_card hsub
    _ ≤ (M.bottomPortsAt n).card := Finset.card_image_le
    _ = 2 := hbottom n

end RawIncidence

end Boltzmann.Molecule
